from pathlib import Path
import json, hashlib, re, time
ROOT=Path(r"C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization")
BASE=Path(__file__).resolve().parent
PROD=ROOT/'lanes/k214-lean/source-completion-20261119/proof-words'
ACCEPT=ROOT/'review/k214-residual-scheduler-source-accepted-20261119.json'
ACCEPT_SHA='ede3caf38d2cd6da5ae06be51586312a057e37c80f11f8cc169c1088598e8601'
PINS={'handoff.json':'73195a61479ddb5dc2ba4f0afbf5f1551caaa77f8e9b12dae872c4669e504dae','source-proof.txt':'febeee2a4f38c793eaf968b387ba13b8d6b6db86401d29acad9ac538e865bd82','binder-audit.json':'22383746e0d99a67ddcc365ba80c5f3e7039c14f98cb0aa82b7e48080597dfcf','source-check.json':'0478b2233ffa953a7acd96408872d3982a42ef8a87557b68b0b72b4402b9dbd4'}
NEW={'NativeWords':'3009ee9ea2d017a0c55795310aa4c352e15cb6d53460b5fa1e650dc5ed14705a','NativeRowWords':'cc5bf19e31124d6eebab320b5144e5e0f2af308aa80b975f2c29fd8d413a7154','ResetRowWords':'fcfcd72a221f8ca5aeeaa192107015f41f9d4f11b2f8a7edf5b2a12a36f1c5a9'}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def strip(s):
    out=[];i=0;depth=0;string=False
    while i<len(s):
        if depth:
            if s.startswith('/-',i):depth+=1;i+=2
            elif s.startswith('-/',i):depth-=1;i+=2
            else:out.append('\n' if s[i]=='\n' else ' ');i+=1
        elif string:
            if s[i]=='\\':i+=2
            elif s[i]=='"':string=False;i+=1
            else:out.append('\n' if s[i]=='\n' else ' ');i+=1
        elif s.startswith('/-',i):depth=1;i+=2
        elif s.startswith('--',i):
            j=s.find('\n',i);i=len(s) if j<0 else j
        elif s[i]=='"':string=True;i+=1
        else:out.append(s[i]);i+=1
    assert depth==0 and not string
    return ''.join(out)
def scan_safe(s):
    c=strip(s)
    assert not re.search(r'\b(sorry|admit|sorryAx)\b',c)
    assert not re.search(r'(?m)^\s*(?:(?:public|private|protected|noncomputable|unsafe)\s+)*(?:axiom|constant)\b',c)
    return c
def norm(s):return re.sub(r'\s+',' ',s).strip()

def classify(typ):
    if typ in ['Nat','List Nat','List Enumeration.Command','PA196.Commands.Store','HeadRow']:return 'data'
    if typ in ['executeWord cs s = .normal middle','executeWord ds middle = .normal out']:return 'compositional_execution_equality'
    if typ in ['t+h ≠ 1','t % 2 = 0','h % 2 = 0','u ≤ a','c ≠ a','c ≠ b']:return 'source_arithmetic_condition'
    raise AssertionError(('unrecognized premise/data type',typ))

def parse_decls(text,path):
    c=scan_safe(text);rows=[];decls=[]
    matches=list(re.finditer(r'(?m)^(theorem|def)\s+(\w+)\s*',c))
    for idx,m in enumerate(matches):
        kind,name=m.group(1,2);pos=m.end();end=matches[idx+1].start() if idx+1<len(matches) else len(c);bs=[]
        while pos<end:
            while c[pos].isspace():pos+=1
            if c[pos]==':':break
            op=c[pos];assert op in '({',(name,c[pos:pos+40]);stack=[')' if op=='(' else '}'];j=pos+1
            while stack:
                ch=c[j]
                if ch in '([{':stack.append({'(':')','[':']','{':'}'}[ch])
                elif ch in ')]}':assert stack.pop()==ch
                j+=1
            ns,typ=c[pos+1:j-1].split(':',1);typ=norm(typ)
            for var in ns.split():
                assert re.fullmatch(r'\w+',var)
                b={'name':var,'type':typ,'kind':classify(typ)};bs.append(b)
                rows.append({'module':Path(path).stem,'declaration':name,'declaration_kind':kind,'implicit':op=='{',**b})
            pos=j
        delim=re.search(r':=|\n\s*\|',c[pos:end]);assert delim,(name,'no definition body')
        bstart=pos+delim.start();body=c[pos+delim.end():end]
        if kind=='theorem':
            assert c[bstart:bstart+2]==':='
            for b in bs:
                if b['kind']!='data':assert re.search(r'\b'+re.escape(b['name'])+r'\b',body) or (b['type']=='u ≤ a' and re.search(r'\bomega\b',body)),('unconsumed input',name,b)
        decls.append({'kind':kind,'name':'K214.Source.ProofWords.'+name,'path':path,'statement':norm(c[m.start():bstart]),'binders':bs})
    assert not re.search(r'(?m)^\s*(variable|axiom|constant|instance)\b',c)
    return rows,decls

def source_contract(texts):
    # Static assertions document the reviewed literal constructors; not operational execution.
    n,r,s=(norm(strip(texts[k])) for k in ['NativeWords','NativeRowWords','ResetRowWords'])
    for q in ['def reset : List Enumeration.Command := [.ax 0 0 0]',
              'rho8 (d+x) c (h+y) d,pair t w,0,wal d h',
              '.normal ⟨wal d h,w,0,t⟩','List.replicate 10 .shift',
              'have hs : wal d h+t ≠ 1','[.mp 1] ++ ([.ax 1 0 0] ++ List.replicate 9 .shift) ++ [.mp 0]',
              'if u=0 then [] else [.mp u]','else .normal ⟨0,(decode w).2,0,(decode w).1⟩']:
        assert q in n,('primitive literal contract',q)
    for j,label in [(1,'head6 D A H'),(2,'nativeHead5 D H'),(3,'head4 H D A'),(4,'head3 H D A'),(5,'head2 D A H'),(6,'head1 D H')]:
        assert f'executeWord (select {j} D H A) ⟨t,w,0,0⟩ = .normal ⟨{label},w,0,0⟩' in r
    for q in ['List.replicate (j+1) .shift) ++ pops (8-j)','([.ax b (a-u) c] ++ List.replicate 8 .shift) ++ pop',
              'have hadd : u+(a-u)=a','(discard ++ [.ax c b a]) ++ pops 9',
              '.normal ⟨gateValue a b c,w,0,0⟩','(hca : c ≠ a) (hcb : c ≠ b)']:
        assert q in r,('selector literal contract',q)
    assert 'inductive HeadRow where | h1 | h2 | h3 | h4 | h5 | h6' in s
    for q in ['Enumeration.encodeWord (resetHeadWord row D H A) 0 - 1',
              'rw [Enumeration.word_candidate]','candidate_normal_steps _ _ _ (headCandidate_normal row D H A s)',
              '∃ m, 0 < m ∧ Steps Program.sites m',
              '(commandConfig 25 (headCandidate row D H A+1) 0 0',
              '(resetStore s).w','else .normal ⟨0,(Cantor.decode (resetStore s).w).2,0, (Cantor.decode (resetStore s).w).1⟩']:
        assert q in s,('consumer literal contract',q)

def main():
    start=time.perf_counter();records={};seen={};order=[];edges=[];external=set()
    def pin(p,expected=None,role='source'):
        p=p.resolve();h=sha(p);rel=p.relative_to(ROOT).as_posix()
        if expected:assert h==expected,('pin',rel)
        assert p.stat().st_size<3*1024*1024
        records[rel]={'path':rel,'sha256':h,'bytes':p.stat().st_size,'role':role}
    for n,h in PINS.items():pin(PROD/n,h,'candidate source/metadata, not acceptance premise')
    pin(ACCEPT,ACCEPT_SHA,'prior conventional source acceptance')
    accepted=json.loads(ACCEPT.read_text());hand=json.loads((PROD/'handoff.json').read_text())
    for r in hand['files']:pin(ROOT/r['path'],r['sha256'],'final producer packet identity')
    maps={r['module']:r for r in accepted['champion_import_order']};assert len(maps)==48
    for r in maps.values():pin(ROOT/r['path'],r['sha256'],'accepted prior source identity')
    texts={}
    for n,h in NEW.items():
        p=PROD/'Champion/K214/Source'/f'{n}.lean';pin(p,h,'new source mathematics read')
        maps['Champion.K214.Source.'+n]={'module':'Champion.K214.Source.'+n,'path':p.relative_to(ROOT).as_posix(),'sha256':h}
        texts[n]=p.read_text(encoding='utf-8')
    def visit(mod):
        if mod in seen:assert seen[mod]=='done',('cycle',mod);return
        assert mod in maps,('missing module',mod);seen[mod]='active';r=maps[mod]
        c=scan_safe((ROOT/r['path']).read_text(encoding='utf-8'))
        for dep in re.findall(r'(?m)^\s*(?:public\s+)?import\s+([\w.]+)',c):
            edges.append([mod,dep]);assert '.Targets.' not in dep and not dep.endswith(('.BlankHalts','.BlankNonhalting'))
            if dep.startswith('Champion.'):visit(dep)
            else:external.add(dep)
        seen[mod]='done';order.append(mod)
    visit('Champion.K214.Source.ResetRowWords')
    assert len(order)==50 and set(maps)-set(order)=={'Champion.K214.Source.FiniteSchedule'}
    for r in accepted['frozen_inputs']:pin(ROOT/r['path'],r['sha256'],'frozen identity only')
    for r in json.loads((PROD/'source-check.json').read_text())['files']:pin(ROOT/r['path'],r['sha256'],'bound source identity; producer checker not executed')
    for n in ['M6/Source/Semantics.lean','M6/Source/Determinism.lean','M6/Source/Enumeration.lean','M6/Source/Cantor.lean','M6/Source/AXCode.lean','PA196/Commands/Store.lean','PA196/Logic/Basic.lean']:
        pin(ROOT/'lanes/bb196-lean-build/pa196'/n,role='actual external definition/interface read')
    pin(ROOT/'review/k214-residual-scheduler-source-review-20261119/review.txt','2e024c6470c919d2aed453e39a1a76f380f50c5329c5945fd39d6f48e9e9d049','prior mathematical source review read')
    rows=[];decls=[]
    for n,text in texts.items():
        r,d=parse_decls(text,maps['Champion.K214.Source.'+n]['path']);rows+=r;decls+=d
    assert len(decls)==46 and sum(d['kind']=='theorem' for d in decls)==30
    theoremrows=[r for r in rows if r['declaration_kind']=='theorem'];counts={}
    for r in theoremrows:counts[r['kind']]=counts.get(r['kind'],0)+1
    assert len(theoremrows)==148 and counts=={'data':137,'compositional_execution_equality':2,'source_arithmetic_condition':9}
    expected=json.loads((PROD/'binder-audit.json').read_text())['declarations']
    canon=lambda d:{k:(norm(d[k]) if k=='statement' else d[k]) for k in ['kind','name','path','statement','binders']}
    assert sorted(decls,key=lambda d:d['name'])==sorted(map(canon,expected),key=lambda d:d['name'])
    assert sum(d['kind']=='def' for d in decls)==16
    source_contract(texts)
    audit=scan_safe((PROD/'ProofWordsAudit.lean').read_text())
    probes=set(d['name'] for d in decls if d['kind']=='theorem')
    assert set(re.findall(r'(?m)^#check\s+@?(\w[\w.]*)',audit))==probes
    assert set(re.findall(r'(?m)^#print axioms\s+(\S+)',audit))==probes
    controls=[]
    def rejects(tag,fn):
        try:fn()
        except AssertionError:controls.append(tag)
        else:raise AssertionError(('accepted corruption',tag))
    rejects('unpaid_compiler_premise',lambda:classify('NativeCompilerCorrect'))
    rejects('unpaid_progress_premise',lambda:classify('True'))
    rejects('new_axiom',lambda:scan_safe('axiom bad : False'))
    rejects('hidden_proof_hole',lambda:scan_safe('theorem bad : False := by sorry'))
    for tag,key,a,b in [('wrong_native_H5','NativeRowWords','nativeHead5 D H','head5 D H'),('wrong_shift_count','NativeWords','List.replicate 10 .shift','List.replicate 9 .shift'),('dropped_gate_guard','NativeRowWords','(hcb : c ≠ b)','(hcb : c ≠ a)'),('lost_positive_trace','ResetRowWords','0 < m ∧ Steps','Steps'),('lost_detector_stack_effect','ResetRowWords','(Cantor.decode (resetStore s).w).2','(resetStore s).w')]:
        altered=dict(texts);assert a in altered[key];altered[key]=altered[key].replace(a,b);rejects(tag,lambda:source_contract(altered))
    scan_safe('/- axiom bad /- sorry -/ -/\n-- admit\ntheorem ok : True := by trivial');controls.append('comments_not_declarations')
    return {'status':'PASS_CONVENTIONAL_SOURCE_REVIEW_STATIC_RECEIPT_ONLY','seconds':time.perf_counter()-start,
      'checker_sha256':sha(Path(__file__)),'records':list(records.values()),'pin_count':len(records),
      'new_declarations':decls,'all_explicit_binder_rows':rows,'theorem_binder_count':148,'theorem_binder_classes':counts,
      'functional_def_domains':{'pops':'Nat','headPosition':'HeadRow'},'HeadRow_nullary_constructors':['h1','h2','h3','h4','h5','h6'],
      'actual_champion_closure_count':len(order),'actual_champion_import_order':order,'actual_import_edges':edges,'external_frontier':sorted(external),
      'accepted_but_not_reachable':['Champion.K214.Source.FiniteSchedule'],'frozen_identities':len(accepted['frozen_inputs']),
      'controls':controls,'source_or_machine_execution':0,'proof_replay':0,'builds':0,'producer_checker_imports':0,'remote_actions':0,
      'limits':'No operational interpreters or examples run; metadata checks are not theorem/kernel acceptance.'}

if __name__=='__main__':
    result=main();print(json.dumps(result,indent=2,ensure_ascii=False))
