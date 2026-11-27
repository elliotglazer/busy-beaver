from pathlib import Path
import re,json,hashlib,time
start=time.perf_counter();ROOT=Path.cwd();OUT=Path(__file__).resolve().parent
p=ROOT/'lanes/champion-lean-build/project/Q218/Table.lean';s=p.read_text().split('def machine : TMN := fun q read =>',1)[1].split('/-- The 218 listed working labels',1)[0]
stack={};records=[]
for line in s.splitlines():
 text=line.strip();indent=len(line)-len(line.lstrip())
 m=re.fullmatch(r'if q ([<=]) (\d+) then',text)
 if m:
  stack={k:v for k,v in stack.items()if k<indent};stack[indent]=(m[1],int(m[2]),True)
 elif text=='else':
  stack={k:v for k,v in stack.items()if k<=indent};assert indent in stack
  op,n,_=stack[indent];stack[indent]=(op,n,False)
 elif text.startswith('if read then some'):
  eq=[n for op,n,truth in stack.values()if op=='='and truth];assert len(eq)==1
  q=eq[0];conditions=list(stack.values())
  assert all(((q<k)if op=='<'else(q==k))==truth for op,k,truth in conditions)
  records.append([q,conditions])
 elif text not in ('','else none','none'):raise AssertionError(text)
assert len(records)==218 and len({q for q,_ in records})==218
assert s.count('some (')==436
prog=(ROOT/'lanes/champion-lean-build/project/Q218/Program.lean').read_text()
assert 'def sites : Array Site := (flatten trie).toArray' in prog
# Each row-producing branch contains q=label; every ancestor allows that label.
# Hence every listed q reaches its row, and no unlisted q can return a row.
record={'status':'PASS_LITERAL_TABLE_LOOKUP_GUARDS','table_source_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'row_labels':218,'row_constructor_occurrences':436,'all_ancestor_guards_allow_label':True,'all_returned_rows_guarded_by_exact_label':True,'program_sites_literal_flatten':True,'records':records,'seconds':time.perf_counter()-start,'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
(OUT/'literal-lookup-guards.json').write_text(json.dumps(record,separators=(',',':'))+'\n')
print(json.dumps({k:v for k,v in record.items()if k!='records'}))
