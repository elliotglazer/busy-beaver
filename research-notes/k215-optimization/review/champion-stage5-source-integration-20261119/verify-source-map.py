"""Read-only validation of the prospective accepted source map.
This checks identity, source imports and quarantine. It does not elaborate Lean.
"""
import pathlib,json,hashlib,re,time
ROOT=pathlib.Path(__file__).resolve().parents[2]
MAP='review/champion-stage5-source-integration-20261119/prospective-source-map.json'
ACCEPT='review/champion-source-components-stage5-accepted-20261119.json'
def data(path):
 return (ROOT/path).read_bytes()
def verify(row):
 raw=data(row['path'])
 assert hashlib.sha256(raw).hexdigest()==row['sha256'],('changed bytes',row['path'])
 if 'bytes' in row: assert len(raw)==row['bytes'],('changed length',row['path'])
 return raw
def code_only(text):
 out=[];i=0;depth=0;quoted=False
 while i<len(text):
  if depth:
   if text.startswith('/-',i):depth+=1;i+=2
   elif text.startswith('-/',i):depth-=1;i+=2
   else:
    if text[i]=='\n':out.append('\n')
    i+=1
  elif quoted:
   if text[i]=='\\':i+=2
   elif text[i]=='"':quoted=False;out.append(' ');i+=1
   else:
    if text[i]=='\n':out.append('\n')
    i+=1
  elif text.startswith('/-',i):depth=1;i+=2;out.append(' ')
  elif text.startswith('--',i):
   j=text.find('\n',i);i=len(text) if j<0 else j
  elif text[i]=='"':quoted=True;out.append(' ');i+=1
  else:out.append(text[i]);i+=1
 assert not depth and not quoted,'unterminated comment/string'
 return ''.join(out)
def forbidden(code):
 return re.findall(r'\b(?:sorry|admit)\b',code)+re.findall(
  r'(?m)^\s*(?:(?:public|private|protected|noncomputable)\s+)*(?:axiom|unsafe)\b',code)
def main():
 start=time.process_time()
 accepted=json.loads(data(ACCEPT))
 verify(accepted['prospective_source_map'])
 record=json.loads(data(MAP))
 modules={row['module']:row for row in record['modules']}
 assert len(modules)==len(record['modules'])==record['module_count']
 manifest=json.loads(data('targets/champions-manifest.json'))
 quarantine={a[k] for a in manifest['anchors'] for k in ('module','provider_module')}
 # Regression controls for the two observed scanner mistakes and rejection behavior.
 assert not forbidden(code_only('module\ninductive D where\n | axiom : D\n'))
 assert forbidden(code_only('module\naxiom hidden : False\n'))
 assert forbidden(code_only('module\ntheorem bad : False := by sorry\n'))
 assert re.match(r'\s*module\b',code_only(b'\xef\xbb\xbfmodule\n'.decode('utf-8-sig')))
 assert not forbidden(code_only('/- outer /- axiom sorry -/ admit -/\nmodule\n'))
 edges=[];external=set()
 for name,row in modules.items():
  code=code_only(verify(row).decode('utf-8-sig'))
  assert re.match(r'\s*module\b',code),('missing module header',name)
  assert not forbidden(code),('forbidden declaration or hole',name)
  imports=[]
  for line in code.splitlines():
   m=re.match(r'\s*(?:public\s+|private\s+|meta\s+)?import\s+(.+?)\s*$',line)
   if m:imports.extend(m.group(1).split())
  assert imports==row['imports'],('changed import list',name)
  for dep in imports:
   assert dep not in quarantine,('quarantined import',name,dep)
   if dep.startswith('Champion.'):
    assert dep in modules,('unresolved import',name,dep)
    edges.append([name,dep])
   else:external.add(dep)
 order=record['dependency_order']
 assert len(order)==len(set(order)) and set(order)==set(modules)
 rank={name:i for i,name in enumerate(order)}
 assert all(rank[dep]<rank[name] for name,dep in edges),'order/cycle failure'
 assert sorted(edges)==sorted(record['champion_edges'])
 assert sorted(external)==record['external_frontier_not_certified']
 for row in record['frozen_inputs']:verify(row)
 print(json.dumps({'status':'PASS_STATIC_SOURCE_MAP_ONLY','modules':len(modules),
  'edges':len(edges),'frozen_inputs':len(record['frozen_inputs']),
  'regression_controls':5,'source_bytes':sum(row['bytes'] for row in modules.values()),
  'unregistered_holes_or_custom_axioms_found':0,'draft_import_violations':0,
  'elaboration':False,'kernel_audit':False,'remote_actions':0,
  'process_seconds':time.process_time()-start}))
if __name__=='__main__':main()

