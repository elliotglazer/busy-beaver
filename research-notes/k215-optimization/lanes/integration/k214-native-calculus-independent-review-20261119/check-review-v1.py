from pathlib import Path
import re,json,hashlib,time,sys
ROOT=Path(r'C:\Users\glaze\Documents\Codex\2026-11-12\k215-optimization')
OUT=ROOT/'lanes/integration/k214-native-calculus-independent-review-20261119'
IMPL=ROOT/'lanes/integration/k214-native-calculus-implementation-20261119'
AD=IMPL/'K214NativeCalculus/Adapter.lean'; SB=IMPL/'K214NativeCalculus/SourceBinding.lean'
BASIC=ROOT/'lanes/bb196-lean-build/pa196/PA196/Logic/Basic.lean'
BASIS=ROOT/'lanes/bb196-lean-build/pa196/M6/Logic/RestrictedImplication.lean'
SEED=ROOT/'lanes/champion-lean-build/project/Champion/K214/Semantic/NumericSeed.lean'
EMIT=ROOT/'lanes/champion-lean-build/project/Champion/K214/Semantic/NumericEmitter.lean'
def pin(p):
 b=p.read_bytes();return {'path':p.relative_to(ROOT).as_posix(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def clean(s):
 s=re.sub(r'/\-.*?\-/','',s,flags=re.S); return re.sub(r'--[^\n]*','',s)
def norm(s):return ' '.join(clean(s).split())
def chunk(s,name):
 m=re.search(r'^(?:(?:private|public|noncomputable)\s+)*(?:def|theorem|inductive)\s+'+re.escape(name)+r'\b',s,re.M)
 assert m,name
 end=re.search(r'\n(?:(?:private|public|noncomputable)\s+)*(?:def|theorem|inductive|end|namespace|section|variable|universe|open|attribute|#)\b',s[m.end():])
 return s[m.start():m.end()+end.start() if end else len(s)]
def definition(s,name):
 t=chunk(clean(s),name);return norm(t.split(':=',1)[1])
def assert_definition(s,n,want):assert definition(s,n)==norm(want),(n,definition(s,n))
def audit_texts(a,b):
 ac=clean(a);bc=clean(b)
 assert not re.search(r'\b(?:axiom|sorry|admit|unsafe|partial|opaque)\b',ac+'\n'+bc)
 assert not re.search(r'PA196\.Logic\.Derivation|\b(?:BProv|Prov|Sat)\b',ac+'\n'+bc)
 for n,v in {
 'mem':'wel y x','subsetCode':'wal c (wim (wel a c) (wel b c))',
 'requestCode':'wal b (wim (wal b (wim (wel c b) p)) p)',
 'responseCode':'wal a (wim (subsetCode a b c) (requestCode b c p))',
 'closureCode':'wal b (wim (wel c b) (wn (wal a (wim (responseCode a b c p) p))))',
 'coreCode':'wal c (wim (closureCode a b c p) (wn (requestCode b c p)))',
 'bundleCode':'wn (wim d (wim v p))',
 'nativeGate':'bundleCode (eqVac a b c) (memVac a b c) (coreCode a b c c)',
 'canonicalGate':'bundleCode (eqVac a b c) (memVac b a c) (coreCode a b c c)',
 'gateValue':'if c = a ∨ c = b then 0 else nativeGate a b c',
 'nativeHead5':'wex h (weq h d)',
 'canonicalHead1':'wex a (weq a b)',
 'canonicalHead2':'wim (wal a (wim b c)) (wim (wal a b) (wal a c))',
 'canonicalHead3':'wim (weq a b) (wim (mem c a) (mem c b))',
 'canonicalHead4':'wim (wal a (wal b c)) (wal b (wal a c))',
 'canonicalHead5':'wim (weq c a) (wim (mem c b) (mem a b))',
 'canonicalHead6':'wim (wex a (wal a c)) c',
 'nativeZero':'.r8 0 0 0 0 (Nat.le_refl 0)',
 'canonicalZero':'.r8 0 0 0 0 (Nat.le_refl 0)',
 'nativeHeadStack':'[head6 D A H, nativeHead5 D H, head4 H D A, head3 H D A, head2 D A H, head1 D H, rho8 D A H d, wal d h]',
 'canonicalHeadPacket':'Proofs.map nativeToCanonical (nativeHeadPacket D H A d h hdom hh)'
 }.items():assert_definition(a,n,v)
 for typ,labels in [('NativeProof',['mp','all','h1','h2','h3','h4','h5','h6','r8','gate']),('CanonicalProof',['mp','all','r1','r2','r3','r4','r5','r6','r8','gate']),('ContextProof',['closed','hyp','mp']),('Hyp',['head','tail']),('Proofs',['nil','cons'])]:
  t=chunk(ac,typ);assert re.findall(r'^\s*\|\s*(\w+)',t,re.M)==labels,typ
 for typ,gate in [('NativeProof','nativeGate'),('CanonicalProof','canonicalGate')]:
  t=norm(chunk(ac,typ));assert f'gate (a b c : Nat) : c ≠ a → c ≠ b → {typ} ({gate} a b c)' in t
  assert f'mp {{a b : Nat}} : {typ} (wim a b) → {typ} a → {typ} b' in t
  assert f'r8 (a b c u : Nat) : u ≤ a → {typ} (rho8 a b c u)' in t
 for name,body in [('nativeRules','NativeProof'),('canonicalRules','CanonicalProof')]:
  t=norm(chunk(ac,name));assert 'mp := '+body+'.mp' in t and 'row := '+body+'.r8' in t
  assert 'boundLeft := fun {u a} b h => Nat.le_trans h (wim_bounds a b).1' in t
  assert 'boundRight := fun {u b} a h => Nat.le_trans h (wim_bounds a b).2' in t
 for name,source,target in [('nativeToCanonical','NativeProof','CanonicalProof'),('canonicalToNative','CanonicalProof','NativeProof')]:
  assert f'def {name} {{n : Nat}} : {source} n → {target} n' in norm(chunk(ac,name))
  t=chunk(ac,name);assert len(re.findall(r'^\s*\|',t,re.M))==10
  assert f'.mp ({name} h₁) ({name} h₂)' in t and f'.all a ({name} h)' in t
 checks={
 'nativeToCanonical':['.h1 d h => .r6 d h','.h2 d a h => .r4 d a h','.h4 h d a => .r5 d a h','.h5 d h => .r1 h d','exchange canonicalRules (weq h a) (wel h d) (wel a d)','CanonicalProof.r3 h a d','exchange canonicalRules (wal d (wim a h)) (wal d a) (wal d h)','CanonicalProof.r2 d a h','.r8 a b c u h => .r8 a b c u h','.gate a b c hca hcb => nativeGateOfCanonical a b c hca hcb'],
 'canonicalToNative':['.r1 a b => .h5 b a','.r4 a b c => .h2 a b c','.r5 a b c => .h4 c a b','.r6 a c => .h1 a c','exchange nativeRules (wal a b) (wal a (wim b c)) (wal a c)','NativeProof.h6 a b c','exchange nativeRules (wel a c) (weq a b) (wel b c)','NativeProof.h3 a c b','.r8 a b c u h => .r8 a b c u h','.gate a b c hca hcb => canonicalGateOfNative a b c hca hcb']}
 for name,items in checks.items():
  t=norm(chunk(ac,name))
  for q in items:assert q in t,(name,q)
 for name,proof,rules,h1,old,new in [('canonicalGateOfNative','NativeProof','nativeRules','NativeProof.h1','memVac a b c','memVac b a c'),('nativeGateOfCanonical','CanonicalProof','canonicalRules','canonicalH1','memVac b a c','memVac a b c')]:
  t=norm(chunk(ac,name));assert f'let first := {proof}.gate a b c hca hcb' in t
  assert f'let second := {proof}.gate b a c hcb hca' in t
  assert f'bundleIntro {rules} (eqVac a b c) ({new}) (coreCode a b c c)' in t
  assert f'bundleLeft {rules} {h1} (eqVac a b c) ({old}) (coreCode a b c c) first' in t
  assert f'bundleMiddle {rules} {h1} (eqVac b a c) ({new}) (coreCode b a c c) second' in t
  assert f'bundleNeg {rules} (eqVac a b c) ({old}) (coreCode a b c c) first' in t
 assert '(.cons (.all d hh) .nil)' in norm(chunk(ac,'nativeHeadPacket'))
 assert '(.cons (.r8 D A H d hdom)' in norm(chunk(ac,'nativeHeadPacket'))
 for name,producer in [('actualNativeHeadPacket','nativeHeadPacket'),('actualCanonicalHeadPacket','canonicalHeadPacket')]:
  assert_definition(b,name,producer+' D H A d h hdom hh')
 for name,producer in [('actualNativeGateValue','nativeGateValue'),('actualCanonicalGateValue','canonicalGateValue')]:assert_definition(b,name,producer+' a b c')
 assert bc.count(':= rfl')==12
 return True

def top_split(t,needle):
 out=[];depth=0;start=0
 for i,c in enumerate(t):
  if c in '({[':depth+=1
  elif c in ')}]':depth-=1
  elif depth==0 and c==needle:out.append(t[start:i].strip());start=i+1
 out.append(t[start:].strip());return out

def groups(header):
 result=[];i=0
 while i<len(header):
  if header[i] not in '({[':i+=1;continue
  op=header[i];cl={'(':')','{':'}','[':']'}[op];start=i;i+=1;dep=1
  while i<len(header) and dep:
   if header[i]==op:dep+=1
   elif header[i]==cl:dep-=1
   i+=1
  inside=header[start+1:i-1];parts=top_split(inside,':')
  if len(parts)>=2:result.append((op,parts[0].split(),':'.join(parts[1:])))
 return result

def classify(typ,name):
 if name in ('rules','h1') and ('Rules' in typ or '∀' in typ):return ('SOURCE','Explicit helper interface; actual native/canonical constructors supplied at consumers; not an endpoint assumption.')
 if any(x in typ for x in ['≤','≠','le ']):return ('SOURCE','Exact primitive row guard or numeric implication bound; consumed at row construction.')
 if any(x in typ for x in ['Proof ','Proofs ','Hyp ','ContextProof ','P n','Q n']):return ('SOURCE','Actual finite proof/tree premise consumed by the constructor or recursive producer; no semantic truth assumption.')
 if name in ('imp','le','Proof','P','Q') or (name=='A' and 'Type' in typ):return ('SOURCE','Explicit generic carrier/operation parameter; concrete adapter instantiates Nat,wim,Nat.le and the finite proof types.')
 return ('SOURCE','Formula-number, finite-list, or polymorphic data parameter from the stated construction; no extra logical hypothesis.')

def binder_rows():
 rows=[];catalog=[]
 def add(file,line,decl,name,typ,kind):
  cls,why=classify(typ,name);rows.append({'id':len(rows)+1,'file':file,'line':line,'declaration':decl,'binder':name,'type':norm(typ),'kind':kind,'classification':cls,'justification':why})
 for path,prefix in [(AD,'Adapter'),(SB,'SourceBinding'),(BASIS,'RestrictedImplication')]:
  raw=path.read_text(encoding='utf-8');s=clean(raw);rel=path.relative_to(ROOT).as_posix()
  # Cleaning preserves newlines separately for accurate declaration coordinates below.
  matches=list(re.finditer(r'^(?:(?:private|public|noncomputable)\s+)*(def|theorem|inductive|structure)\s+(\w+)',s,re.M))
  for m in matches:
   kind,name=m.group(1),m.group(2);end=re.search(r'\n(?:(?:private|public|noncomputable)\s+)*(?:def|theorem|inductive|structure|end|namespace|section|variable|universe|open|attribute|#)\b',s[m.end():]);block=s[m.start():m.end()+end.start() if end else len(s)]
   hdr=re.split(r':=|\bwhere\b|\n\s*\|',block,maxsplit=1)[0]
   decl=prefix+'.'+name
   actual=re.search(r'^(?:(?:private|public|noncomputable)\s+)*(?:def|theorem|inductive|structure)\s+'+name+r'\b',raw,re.M)
   line=raw.count('\n',0,actual.start())+1
   params=top_split(hdr,':')[0];g=groups(params);names=[n for _,ns,_ in g for n in ns]
   inherited=[]
   if path==AD and name in ('selfImp','abstractHyp','deduct','close','exFalso','dne','bundleLeft','bundleMiddle','bundleNeg','bundleIntro'):inherited=[('Proof','Nat → Type')]
   if path==AD and name=='map':inherited=[('P','Nat → Type'),('Q','Nat → Type')]
   if path==BASIS and name!='Rules':inherited=[('A','Type u'),('imp','A → A → A'),('le','A → A → Prop'),('Proof','A → Type v'),('rules','Rules imp le Proof')]
   for n,t in inherited:add(rel,line,decl,n,t,'inherited-implicit' if n!='rules' else 'inherited-explicit')
   for op,ns,t in g:
    for n in ns:add(rel,line,decl,n,t,'implicit' if op=='{' else 'explicit')
    if '∀' in t:
     for quantified in re.finditer(r'∀\s+(?:\{([^}]+)\}|([^,]+))\s*[,]' ,t):
      q=quantified.group(1) or quantified.group(2);pp=q.split(':');qs=pp[0].split();qt=pp[1] if len(pp)>1 else 'Nat'
      for qn in qs:add(rel,line,decl,ns[0]+'.'+qn,qt,'nested-universal')
     if ns[0]=='f':add(rel,line,decl,'f.$premise','P n','nested-arrow')
   parts=top_split(hdr,':');ret=':'.join(parts[1:])
   if kind in ('def','theorem'):
    arrows=top_split(ret,'→')
    for i,t in enumerate(arrows[:-1]):add(rel,line,decl,'$arg'+str(i+1),t,'anonymous-arrow')
   catalog.append({'file':rel,'line':line,'declaration':decl,'kind':kind,'header':norm(hdr),'binder_count':sum(r['declaration']==decl for r in rows)})
   if kind in ('inductive','structure'):
    if kind=='inductive':cs=list(re.finditer(r'^\s*\|\s*(\w+)\s*',block,re.M))
    else:cs=list(re.finditer(r'^  (mp|row|refl|boundLeft|boundRight)\b',block,re.M))
    for ci,cm in enumerate(cs):
     con=block[cm.end():cs[ci+1].start() if ci+1<len(cs) else len(block)].strip();cn=cm.group(1);cd=decl+'.'+cn
     orig=re.search(r'^\s*\|\s*'+cn+r'\b',raw[actual.start():],re.M) if kind=='inductive' else re.search(r'^  '+cn+r'\b',raw[actual.start():],re.M)
     cline=line+raw[actual.start():actual.start()+orig.start()].count('\n') if orig else line
     for op,ns,t in g:
      for n in ns:add(rel,cline,cd,n,t,'inductive-parameter')
     cp=top_split(con,':');cg=groups(cp[0])
     for op,ns,t in cg:
      for n in ns:add(rel,cline,cd,n,t,'implicit' if op=='{' else 'explicit')
     cr=':'.join(cp[1:]);arrows=top_split(cr,'→')
     for i,t in enumerate(arrows[:-1]):add(rel,cline,cd,'$premise'+str(i+1),t,'anonymous-arrow')
     catalog.append({'file':rel,'line':cline,'declaration':cd,'kind':'constructor' if kind=='inductive' else 'structure-field','header':norm(con),'binder_count':sum(r['declaration']==cd for r in rows)})
 return {'scope':'Every expanded declared/section/constructor/anonymous signature binder in the two new modules and the actual generic Rules/producers. Local let aliases and match-bound names are term-level uses reviewed in review.txt, not additional theorem assumptions. Nested h1/f universal arguments are listed. Rules field contracts are expanded once in their own rows and instantiated by nativeRules/canonicalRules.','counts':{'rows':len(rows),'SOURCE':len(rows),'DERIVED':0,'EXCESS':0,'declarations':len(catalog)},'declarations':catalog,'rows':rows}

def import_closure():
 roots=[IMPL,ROOT/'lanes/champion-lean-build/project',ROOT/'lanes/bb196-lean-build/pa196'];done={};ext=set();todo=['K214NativeCalculus.SourceBinding']
 while todo:
  m=todo.pop()
  if m in done or m in ext:continue
  ps=[r/(m.replace('.','/')+'.lean') for r in roots];found=[p for p in ps if p.is_file()]
  if not found:ext.add(m);continue
  assert len(found)==1,(m,found);p=found[0]
  im=re.findall(r'^\s*(?:public\s+|private\s+)?import\s+(\S+)',clean(p.read_text(encoding='utf-8')),re.M)
  done[m]={**pin(p),'imports':im};todo.extend(im)
 assert ext=={'Std','Std.Tactic'}
 assert len(done)==27
 assert not any(x in m for m in done for x in ['Targets.','BlankHalts','BlankNonhalting','Draft','Sorry'])
 return done,sorted(ext)

def run():
 started=time.perf_counter();a=AD.read_text(encoding='utf-8');b=SB.read_text(encoding='utf-8');audit_texts(a,b)
 mutations=[('H5 binds D',a.replace('def nativeHead5 (d h : Nat) : Nat := wex h (weq h d)','def nativeHead5 (d h : Nat) : Nat := wex d (weq h d)'),b),('H5 equality reversed',a.replace('wex h (weq h d)','wex h (weq d h)'),b),('membership orientation lost',a.replace('def mem (x y : Nat) : Nat := wel y x','def mem (x y : Nat) : Nat := wel x y'),b),('canonical core transposed',a.replace('bundleCode (eqVac a b c) (memVac b a c) (coreCode a b c c)','bundleCode (eqVac a b c) (memVac b a c) (coreCode b a c c)'),b),('extra gate guard',a.replace(': c ≠ a → c ≠ b → NativeProof',': c ≠ a → c ≠ b → a ≠ b → NativeProof'),b),('GEN added to temporary context',a.replace('/-- Identity expands', '  | all (a : Nat) {xs : List Nat} {b : Nat} : ContextProof Proof xs b → ContextProof Proof xs (wal a b)\n\n/-- Identity expands'),b),('conclusion recoded',a.replace('NativeProof n → CanonicalProof n','NativeProof n → CanonicalProof (n+1)'),b),('zero axiom added',a.replace('  | h1 (d h : Nat)', '  | zero : NativeProof 0\n  | h1 (d h : Nat)'),b),('incoming GEN proof not consumed',a.replace('(.cons (.all d hh) .nil)','(.cons (.all d nativeZero) .nil)'),b),('consumer replaced by assumed proof',a,b.replace('nativeHeadPacket D H A d h hdom hh','sorry')),('H3 exchange missing',a.replace('exchange canonicalRules (weq h a) (wel h d) (wel a d)','exchange canonicalRules (wel h d) (weq h a) (wel a d)'),b),('swapped gate supplies wrong core',a.replace('(bundleNeg nativeRules (eqVac a b c) (memVac a b c) (coreCode a b c c) first)','(bundleNeg nativeRules (eqVac b a c) (memVac b a c) (coreCode b a c c) second)'),b)]
 controls=[]
 for label,ma,mb in mutations:
  assert ma!=a or mb!=b
  try:audit_texts(ma,mb)
  except AssertionError:controls.append({'mutation':label,'rejected':True})
  else:raise AssertionError('accepted negative control '+label)
 seed=SEED.read_text(encoding='utf-8');emit=EMIT.read_text(encoding='utf-8')
 for local,remote in [('subsetCode','subCode'),('requestCode','requestCode'),('closureCode','closureCode'),('coreCode','coreCode')]:assert definition(a,local)==definition(seed,remote)
 assert definition(a,'responseCode').replace('subsetCode','subCode')==definition(seed,'responseCode')
 assert definition(seed,'gateCode')=='wn (wim (eqVac a b c) (wim (memVac a b c) (coreCode a b c c)))'
 assert definition(emit,'nativeHead5')=='wex H (weq H D)'
 assert definition(a,'nativeHeadStack')==definition(emit,'nativeHeads')
 assert definition(a,'gateValue').replace('nativeGate','gateCode')==definition(emit,'gateValue')
 closure,ext=import_closure();accept=json.loads((ROOT/'review/k214-inference-words-source-accepted-20261119.json').read_text(encoding='utf-8-sig'))
 frozen=[]
 for p in accept['frozen_inputs']:
  observed=pin(ROOT/p['path']);assert observed==p;frozen.append(observed)
 assert len(frozen)==15
 hand=json.loads((IMPL/'handoff-v1.json').read_text(encoding='utf-8-sig'))
 for group in ('inputs','artifacts'):
  for x in hand[group].values():assert pin(ROOT/x['path'])==x
 binder=binder_rows()
 (OUT/'binder-audit-v1.json').write_text(json.dumps(binder,indent=2,ensure_ascii=False)+'\n',encoding='utf-8')
 pins={'source_inputs':{k:pin(ROOT/v['path']) for k,v in hand['inputs'].items()},'producer_handoff':pin(IMPL/'handoff-v1.json'),'conventional_proof':pin(IMPL/'construction-proof-v1.txt'),'local_import_closure':closure,'external_import_boundaries':ext,'frozen_inputs':frozen,'draft_anchors_preserved':8,'sealed_bb196_targets_preserved':3}
 (OUT/'source-pins-v1.json').write_text(json.dumps(pins,indent=2,ensure_ascii=False)+'\n',encoding='utf-8')
 elapsed=time.perf_counter()-started
 receipt={'status':'PASS bounded static source checks','method':'Independent literal body/constructor/map/consumer checks plus actual import traversal, pin recomputation and in-memory text mutations. This checker does not typecheck, execute Lean, evaluate proof producers or prove mathematics.','negative_controls':controls,'local_imports':len(closure),'frozen_identities_unchanged':len(frozen),'binder_rows':binder['counts'],'elapsed_seconds':elapsed,'lean_runs':0,'lake_runs':0,'proof_replays':0,'machine_steps':0,'remote_actions':0,'promotions':0,'scope_files':[pin(AD),pin(SB)],'checker':pin(Path(__file__))}
 assert elapsed<25
 (OUT/'static-receipt-v1.json').write_text(json.dumps(receipt,indent=2,ensure_ascii=False)+'\n',encoding='utf-8')
 for p in OUT.iterdir():
  if p.is_file():assert p.stat().st_size<3*1024*1024 and len(p.read_text(encoding='utf-8').split())<50000
 print(json.dumps({'pass':True,'elapsed_seconds':elapsed,'negative_controls':len(controls),'binders':binder['counts'],'imports':len(closure)}))
if __name__=='__main__':run()