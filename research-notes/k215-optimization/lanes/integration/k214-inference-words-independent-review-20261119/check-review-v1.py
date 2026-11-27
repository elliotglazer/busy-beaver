from pathlib import Path
import json, hashlib, re, time
ROOT=Path(r"C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization")
BASE=Path(__file__).resolve().parent
PROD=ROOT/'lanes/k214-lean/source-completion-20261119/proof-words/inference-words'
ACCEPT=ROOT/'review/k214-proof-words-source-accepted-20261119.json'
ACCEPT_SHA='6c44b243723ce8a666cea42b6ef96330d4d3fd483fe4d1bed62fb06672b3aeb0'
PINS={'handoff.json':'47ca26c065ade6aa78eefaab709813d347604b726ca00d2382a5b995917d3811','source-proof.txt':'5a8927c8ab63fc882e5a39d35d60665f7159eabc6b56813a7c12d9bc2e65c6c6','binder-audit.json':'d6c11f36071570ea09af0e5c49730a28c143f75657584382698a46c48e8236d1','source-check.json':'62370f7e23a8090af093956e3d31ca32bbc175f74aa77d362cf7a751bf879989'}
NEW={'NativeInferenceWords':'b6f911b4ce4c7000246155fc8ee125b71c7c4504ecb6dfd51d5e5152bd6891a1','InferenceRowWords':'6f60d2d482f4712d87d5d220f5a48353c711126aa17c45cc4070e168e1348ba6'}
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
    if typ in ['Nat','List Enumeration.Command','PA196.Commands.Store','HeadRow']:return 'data'
    if typ in ['t+h=1','a ≠ 1']:return 'source_arithmetic_condition'
    raise AssertionError(('unrecognized input type',typ))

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
                if b['kind']!='data':assert re.search(r'\b'+re.escape(b['name'])+r'\b',body),('unconsumed input',name,b)
        decls.append({'kind':kind,'name':'K214.Source.ProofWords.'+name,'path':path,'statement':norm(c[m.start():bstart]),'binders':bs})
    assert not re.search(r'(?m)^\s*(variable|axiom|constant|instance)\b',c)
    return rows,decls


def source_contract(texts):
    # These are source-inventory guards, not an interpreter or proof checker.
    n,r=(norm(strip(texts[k])) for k in ['NativeInferenceWords','InferenceRowWords'])
    for q in ['([.ax 0 0 0] ++ List.replicate 8 .shift) ++ [.mp 0]',
              '4 * pair (rho8 d 0 h d) 0 = 4 * pair h d + 2',
              '.normal ⟨0,pair t w,0,0⟩',
              '((push ++ offset i) ++ [.shift]) ++ ([.ax i 0 0] ++ List.replicate 9 .shift)',
              'executeWord [.shift] ⟨0,pair a w,i,0⟩ = .normal ⟨0,w,i,a⟩',
              'theorem ax_shift10 (c x y t a w d h : Nat)',
              'executeCommand (.mp b) ⟨a,w,0,wim a b⟩ = .normal ⟨b,pair 0 w,b,0⟩',
              'def mpRemainder (b : Nat) : List Enumeration.Command := [.mp b] ++ ([.ax b 0 0] ++ List.replicate 10 .shift)',
              'def mpSuffix (b : Nat) : List Enumeration.Command := [.shift,.shift] ++ mpRemainder b',
              '.halted (mpRemainder b) ⟨1,pair (wim 1 b) w,0,0⟩',
              '(ha : a ≠ 1)',
              'have ht := ax_shift10 b 0 0 b 0 w b 0',
              'if a=1 then .halted (mpRemainder b ++ tail) ⟨a,pair (wim a b) w,0,0⟩ else executeWord tail ⟨b,w,0,0⟩',
              'executeWord (savedMP b) ⟨a,pair (wim a b) w,d,h⟩']:
        assert q in n,('native literal contract',q)
    for q in ['def head6Consequent (i a b : Nat) : Nat := wim (wal i (wim a b)) (wal i b)',
              '(((select 1 i b a ++ push) ++ generalizedHeadWord row D H A i) ++ push) ++ mpSuffix (head6Consequent i a b)',
              '(generalizedHeadWord_total row D H A i 0 (pair q w))',
              '(push_total (wal i a) (pair q w) 0 0)',
              'have hbound := universal_ge_two i a',
              '(mpSuffix_normal (wal i a) (head6Consequent i a b) w ha)',
              'Enumeration.encodeWord (resetHead6ApplyWord row D H A i b) 0 - 1',
              'rw [Enumeration.word_candidate]',
              '∃ m, 0 < m ∧ Steps Program.sites m',
              '(commandConfig 25 (inferenceCandidate row D H A i b+1) 0 0',
              '⟨head6Consequent i (headFormula row D H A) b,(resetStore s).w,0,0⟩',
              'candidate_normal_steps _ _ _ (inferenceCandidate_normal row D H A i b s)']:
        assert q in r,('consumer literal contract',q)
    for text in texts.values():assert not re.search(r'(?m)^\s*(inductive|structure)\b',strip(text))

def main():
    start=time.perf_counter();records={};seen={};order=[];edges=[];external=set()
    def pin(p,expected=None,role='source'):
        p=p.resolve();h=sha(p);rel=p.relative_to(ROOT).as_posix()
        if expected:assert h==expected,('pin',rel)
        assert p.stat().st_size<3*1024*1024
        records[rel]={'path':rel,'sha256':h,'bytes':p.stat().st_size,'role':role}
    for n,h in PINS.items():pin(PROD/n,h,'new final source/metadata')
    pin(ACCEPT,ACCEPT_SHA,'prior source-only scope acceptance')
    accept=json.loads(ACCEPT.read_text());hand=json.loads((PROD/'handoff.json').read_text())
    for row in hand['files']:pin(ROOT/row['path'],row['sha256'],'final producer packet identity')
    for key in ['prior_source_acceptance','independent_handoff','independent_review','independent_receipt','independent_binder_audit','producer_handoff','source_proof','stage5_acceptance']:
        row=accept[key];pin(ROOT/row['path'],row['sha256'],'prior checked source evidence; not kernel acceptance')
    prior=json.loads((ROOT/accept['prior_source_acceptance']['path']).read_text())
    maps={row['module']:row for row in prior['champion_import_order']};assert len(maps)==48
    for row in accept['source_modules']:
        m='Champion.K214.Source.'+Path(row['path']).stem;assert m not in maps;maps[m]={'module':m,**row}
    assert len(maps)==51
    for row in maps.values():pin(ROOT/row['path'],row['sha256'],'accepted prior source identity')
    texts={}
    for n,h in NEW.items():
        p=PROD/'Champion/K214/Source'/f'{n}.lean';pin(p,h,'new source mathematics read');m='Champion.K214.Source.'+n
        maps[m]={'module':m,'path':p.relative_to(ROOT).as_posix(),'sha256':h};texts[n]=p.read_text(encoding='utf-8')
    def visit(m):
        if m in seen:assert seen[m]=='done',('cycle',m);return
        assert m in maps,('missing module',m);seen[m]='active';c=scan_safe((ROOT/maps[m]['path']).read_text(encoding='utf-8'))
        for dep in re.findall(r'(?m)^\s*(?:public\s+)?import\s+([\w.]+)',c):
            edges.append([m,dep]);assert '.Targets.' not in dep and not dep.endswith(('.BlankHalts','.BlankNonhalting'))
            if dep.startswith('Champion.'):visit(dep)
            else:external.add(dep)
        seen[m]='done';order.append(m)
    visit('Champion.K214.Source.InferenceRowWords')
    assert len(order)==52 and set(maps)-set(order)=={'Champion.K214.Source.FiniteSchedule'}
    for row in accept['frozen_inputs']:pin(ROOT/row['path'],row['sha256'],'frozen identity only')
    for row in json.loads((PROD/'source-check.json').read_text())['files']:pin(ROOT/row['path'],row['sha256'],'source integrity only; checker not imported or executed')
    for name in ['M6/Source/Cantor.lean','M6/Source/AXCode.lean','M6/Source/Enumeration.lean','M6/Source/Semantics.lean','PA196/Commands/Store.lean','PA196/Logic/Basic.lean']:
        pin(ROOT/'lanes/bb196-lean-build/pa196'/name,role='actual shared definition/interface')
    rows=[];decls=[]
    for n,t in texts.items():
        rr,dd=parse_decls(t,maps['Champion.K214.Source.'+n]['path']);rows+=rr;decls+=dd
    assert len(decls)==28 and sum(d['kind']=='theorem' for d in decls)==17 and sum(d['kind']=='def' for d in decls)==11
    counts={};theoremrows=[r for r in rows if r['declaration_kind']=='theorem']
    for r in theoremrows:counts[r['kind']]=counts.get(r['kind'],0)+1
    assert len(theoremrows)==91 and counts=={'data':89,'source_arithmetic_condition':2}
    assert len(rows)==126
    expected=json.loads((PROD/'binder-audit.json').read_text())['declarations']
    canon=lambda d:{k:(norm(d[k]) if k=='statement' else d[k]) for k in ['kind','name','path','statement','binders']}
    assert sorted(decls,key=lambda d:d['name'])==sorted(map(canon,expected),key=lambda d:d['name'])
    source_contract(texts)
    audit=scan_safe((PROD/'InferenceWordsAudit.lean').read_text());probes=set(d['name'] for d in decls if d['kind']=='theorem')
    assert set(re.findall(r'(?m)^#check\s+@?(\w[\w.]*)',audit))==probes
    assert set(re.findall(r'(?m)^#print axioms\s+(\S+)',audit))==probes
    controls=[]
    def rejects(tag,fn):
        try:fn()
        except AssertionError:controls.append(tag)
        else:raise AssertionError(('accepted corruption',tag))
    for tag,typ in [('unpaid_compiler','NativeCompilerCorrect'),('unpaid_execution','executeWord cs s = .normal out'),('unpaid_progress','True')]:rejects(tag,lambda:classify(typ))
    rejects('new_axiom',lambda:scan_safe('axiom bad : False'));rejects('hidden_hole',lambda:scan_safe('theorem bad : False := by sorry'))
    for tag,key,a,b in [('wrong_push_modulus','NativeInferenceWords','4 * pair h d + 2','4 * pair h d'),('missing_second_shift','NativeInferenceWords','[.shift,.shift] ++ mpRemainder b','[.shift] ++ mpRemainder b'),('lost_major_at_halt','NativeInferenceWords','⟨1,pair (wim 1 b) w,0,0⟩','⟨1,w,0,0⟩'),('lost_caller_tail','NativeInferenceWords','mpRemainder b ++ tail','mpRemainder b'),('wrong_H6_arguments','InferenceRowWords','select 1 i b a ++ push','select 1 i a b ++ push'),('wrong_saved_major_stack','InferenceRowWords','i 0 (pair q w)','i 0 w'),('lost_positive_source','InferenceRowWords','0 < m ∧ Steps','Steps'),('lost_reset_stack','InferenceRowWords','(resetStore s).w','s.w')]:
        changed=dict(texts);assert a in changed[key];changed[key]=changed[key].replace(a,b);rejects(tag,lambda:source_contract(changed))
    return {'status':'PASS_CONVENTIONAL_SOURCE_REVIEW_STATIC_RECEIPT_ONLY','seconds':time.perf_counter()-start,'checker_sha256':sha(Path(__file__)),
      'records':list(records.values()),'pin_count':len(records),'declarations':decls,'all_explicit_binder_rows':rows,'theorem_binder_count':91,'theorem_binder_classes':counts,'definition_binders':35,
      'actual_champion_import_order':order,'actual_champion_closure_count':52,'actual_import_edges':edges,'external_frontier':sorted(external),'unused_accepted_inventory':['Champion.K214.Source.FiniteSchedule'],'frozen_identities':len(accept['frozen_inputs']),
      'controls':controls,'source_or_machine_execution':0,'proof_replays':0,'builds':0,'producer_helper_imports':0,'remote_actions':0,'kernel_and_axioms':'UNCOMPILED_AXIOMS_UNOBSERVED','scope':'Read-only source mathematics and independent static inventory; no derivation grammar/compiler or endpoint promotion.'}

if __name__=='__main__':print(json.dumps(main(),indent=2,ensure_ascii=False))
