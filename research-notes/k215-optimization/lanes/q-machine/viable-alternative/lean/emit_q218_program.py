"""Small exact source-DAG module; no runtime-check batch generation."""
from pathlib import Path
import json,hashlib,re,datetime
H=Path(__file__).resolve().parent
LANE=H.parent
SOURCE=LANE/'q-full218/source.sites.json'
PIN='70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(SOURCE)==PIN
rows=json.loads(SOURCE.read_text());tree={}
for path,op,arg in rows:
 cur=tree
 for bit in path:
  assert bit in '01'and 'leaf'not in cur
  cur=cur.setdefault(bit,{})
 assert cur=={};cur['leaf']=(op,arg)
nodes=[];memo={};leaves=set()
def intern(t):
 if 'leaf'in t:
  assert len(t)==1;leaf=('leaf',*t['leaf']);leaves.add(leaf);return leaf
 assert set(t)=={'0','1'}
 pair=intern(t['0']),intern(t['1'])
 if pair not in memo:memo[pair]=len(nodes);nodes.append(pair)
 return ('node',memo[pair])
root=intern(tree)
assert len(rows)==4702 and len(nodes)==176 and len(leaves)==23 and root==('node',175)
ops={'CI':'inc','CD':'dec','CB':'breakTo','CC':'continueTo','CH':'halt'}
def render(x):
 if x[0]=='node':return f'node{x[1]}'
 _,op,arg=x
 return f'(.leaf (.{ops[op]}'+(''if arg is None else f' {arg}')+'))'
header='''module
public import M6.TreeSite
public import Q218.SourceSite28

/-!
Exact Q218 source as 176 shared internal nodes and 23 distinct leaf opcodes.
The tree expands to the pinned 4702-entry source.sites.json:
70cfd2c7fb18e49ac47d0e2ce9b578f4d3ef69943a8bad1efd72d167cea5ddfd.

The generic M6 tree lookup and resolver theorems connect the shared tree to
its complete source array. Only the already checked site28 is connected to
literal execution here. This module does not assert global runtime coverage.
-/

@[expose] public section
namespace Q218.Program
open M6.Source M6.Source.PathTrie

'''
lines=[f'def node{i} : Tree := .node {render(a)} {render(b)}'for i,(a,b)in enumerate(nodes)]
footer='''

/-- The exact source tree, sharing repeated subtrees definitionally. -/
def trie : Tree := node175

/-- Complete source-array semantics; no site is removed by DAG sharing. -/
def sites : Array Site := (flatten trie).toArray

theorem flatten_exact : flatten trie = sites.toList := by simp [sites]

theorem trie_count : size trie = 4702 := by decide +kernel

theorem sites_count : sites.size = 4702 := by
  simpa only [sites, List.size_toArray, length_flatten] using trie_count

/-- Exact path of a valid source ordinal; invalid ordinals have no default path. -/
def path (i : Fin 4702) : Path :=
  (sites[i.val]'(by simpa only [sites_count] using i.isLt)).path

/-- The fast tree-based lookup is exactly source-array lookup. -/
theorem nth_site (i : Nat) : nthSite trie i = sites[i]? := by
  simpa only [sites, List.getElem?_toArray] using nthSite_eq trie i

/-- Valid-index path lookup is characterized by the fast Option-valued lookup. -/
theorem path_lookup (i : Fin 4702) :
    (nthSite trie i.val).map (fun s => s.path) = some (path i) := by
  rw [nth_site, Array.getElem?_eq_getElem
    (by simpa only [sites_count] using i.isLt)]
  rfl

/-- The fast resolver has the same meaning as the complete source array. -/
theorem resolve_tree (i : Nat) :
    resolveAt sites i = (nthSite trie i).bind (M6.FastResolve.resolveTree trie) := by
  rw [nth_site]
  unfold resolveAt
  rw [show M6.FastResolve.resolveTree trie = resolve sites from
    funext (M6.FastResolve.resolveTree_eq trie sites flatten_exact)]
  rfl

theorem nth_site28 :
    nthSite trie 28 = some ⟨Q218.SourceSite28.sourcePath, .inc 8⟩ := by
  decide +kernel

theorem nth_site29 :
    nthSite trie 29 = some ⟨Q218.SourceSite28.targetPath, .inc 6⟩ := by
  decide +kernel

theorem path28 : path 28 = Q218.SourceSite28.sourcePath := by
  apply Option.some.inj
  calc
    some (path 28) = (nthSite trie 28).map (fun s => s.path) := (path_lookup 28).symm
    _ = some Q218.SourceSite28.sourcePath := by rw [nth_site28]; rfl

theorem path29 : path 29 = Q218.SourceSite28.targetPath := by
  apply Option.some.inj
  calc
    some (path 29) = (nthSite trie 29).map (fun s => s.path) := (path_lookup 29).symm
    _ = some Q218.SourceSite28.targetPath := by rw [nth_site29]; rfl

/-- Source-array resolution, including the exact successor ordinal. -/
theorem resolved28 : resolveAt sites 28 = some (.inc 8 (some 29)) := by
  rw [resolve_tree]
  decide +kernel

/-- The accepted local effect is the actual step of the complete source. -/
theorem source_step28 (vs : List Nat) (hv : 10 <= vs.length) :
    step sites ⟨.at 28, readFile vs⟩ =
      ⟨.at 29, readFile (M6.Runtime.incr 1 vs ++ [1])⟩ := by
  rw [step_of_resolved resolved28]
  exact Q218.SourceSite28.source_effect vs hv

/-- The matching literal run uses paths looked up in the complete source. -/
theorem literal_step28 (n : Nat) (vs : List Nat) (hv : 10 <= vs.length) :
    M6.Zip.Reach1 Q218.Table.machine
      (M6.Runtime.conc n vs (Q218.RuntimeContracts.rootFrame (path 28)))
      (M6.Runtime.conc n (M6.Runtime.incr 1 vs ++ [1])
        (Q218.RuntimeContracts.rootFrame (path 29))) := by
  rw [path28, path29]
  exact Q218.SourceSite28.literal_reach n vs hv

end Q218.Program
'''
# Independent parse of every emitted definition, then flatten and compare all rows.
parsed=[];pat=r'node\d+|\(\.leaf \(\.(?:inc|dec|breakTo|continueTo) \d+\)\)|\(\.leaf \(\.halt\)\)'
rev={v:k for k,v in ops.items()}
def parse_atom(s):
 if s.startswith('node'):
  i=int(s[4:]);assert i<len(parsed);return ('node',i)
 m=re.fullmatch(r'\(\.leaf \(\.(\w+)(?: (\d+))?\)\)',s);assert m
 return ('leaf',rev[m[1]],None if m[2]is None else int(m[2]))
for i,line in enumerate(lines):
 prefix=f'def node{i} : Tree := .node ';assert line.startswith(prefix)
 rhs=line[len(prefix):];args=re.findall(pat,rhs);assert len(args)==2 and ' '.join(args)==rhs
 parsed.append(tuple(map(parse_atom,args)))
def flatten_emitted(x,p=''):
 if x[0]=='leaf':return [[p,x[1],x[2]]]
 a,b=parsed[x[1]];return flatten_emitted(a,p+'0')+flatten_emitted(b,p+'1')
assert flatten_emitted(root)==rows
out=H/'Q218/Program.lean';out.write_text(header+'\n'.join(lines)+footer,encoding='utf-8')
audit=H/'Q218/ProgramAudit.lean';audit.write_text('''module
public import Q218.Program
#print axioms Q218.Program.sites_count
#print axioms Q218.Program.nth_site
#print axioms Q218.Program.path_lookup
#print axioms Q218.Program.resolve_tree
#print axioms Q218.Program.resolved28
#print axioms Q218.Program.source_step28
#print axioms Q218.Program.literal_step28
#check Q218.Program.source_step28
#check Q218.Program.literal_step28
''',encoding='utf-8')
r={'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'AUTHORED_NOT_COMPILED','supersedes_helper_sha256':'2d70bf51a70007b169657843711e5ce0af5f33b00f890b987929650e788236c0','valid_path_carrier':'Fin 4702, no default invalid-index path','source_sha256':PIN,'source_sites':len(rows),'unique_internal_nodes':len(nodes),'distinct_leaf_opcodes':len(leaves),'max_path_length':max(len(x[0])for x in rows),'all_emitted_definitions_reparsed_and_flattened_equal_source':True,'module_sha256':sha(out),'audit_sha256':sha(audit),'generator_sha256':sha(Path(__file__)),'accepted_source_site28_module_sha256':sha(H/'Q218/SourceSite28.lean'),'imports':['M6.TreeSite','Q218.SourceSite28'],'scope':'Exact shared source tree and complete source-array lookup/resolution API; integrate only accepted source site28; no global coverage.'}
p=H/'Q218/Program.handoff.json';p.write_text(json.dumps(r,indent=2)+'\n',encoding='utf-8')
print(json.dumps(r,indent=2));print('handoff_sha256',sha(p))
