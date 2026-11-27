from pathlib import Path
import json, hashlib, re, time, copy
ROOT=Path(r"C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization")
BASE=Path(__file__).resolve().parent
PROD=ROOT/'lanes/k214-lean/source-completion-20261119/total-command/residual-scheduler/reverse-extraction'
ACCEPT=ROOT/'review/k214-residual-scheduler-source-accepted-20261119.json'
PINS={'handoff.json':'b407c379bf2d1664eed35148f9a45c9e0ce5af1d519b03e7b22353948c50bfb5',
'source-proof.txt':'ce2d576c273da57be98ac1a3f0e2bbd5eff450aa8ceec7d50dbbda0bfc216693',
'binder-audit.json':'2a18ca60f99302b0bdd6b2a0fa23989567b251b08fe964e6528790fdebce0ef0'}
ACCEPT_SHA='ede3caf38d2cd6da5ae06be51586312a057e37c80f11f8cc169c1088598e8601'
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
def parse_decls(text,module):
    c=strip(text);rows=[];defs={}
    matches=list(re.finditer(r'(?m)^theorem\s+(\w+)\s*',c))
    for idx,m in enumerate(matches):
        name=m.group(1);pos=m.end();end=matches[idx+1].start() if idx+1<len(matches) else len(c)
        local=[]
        while pos<end:
            while c[pos].isspace():pos+=1
            if c[pos]==':':break
            op=c[pos];assert op in '({', (name,c[pos:pos+40])
            close=')' if op=='(' else '}';stack=[close];j=pos+1
            while stack:
                ch=c[j]
                if ch in '([{':stack.append({'(':')','[':']','{':'}'}[ch])
                elif ch in ')]}':assert stack.pop()==ch
                j+=1
            group=c[pos+1:j-1];names,typ=group.split(':',1);typ=norm(typ)
            for var in names.split():
                assert re.fullmatch(r'\w+',var)
                if typ in ['Nat','Array Site','Configuration','Registers','PA196.Commands.Store']:kind='DATA'
                elif typ.startswith('Steps '):kind='ACTUAL_SOURCE_TRACE'
                elif typ=='t ≤ m':kind='ARITHMETIC_BOUND'
                elif typ.startswith('M6.Source.Halts '):kind='ACTUAL_SOURCE_HALTING'
                elif typ.startswith(('executeSchedule ','executeResidual ')) and ' = .normal ' in typ:kind='COMPUTED_RESULT_SELECTION'
                else:raise AssertionError(('unknown binder type',name,var,typ))
                row={'module':module,'declaration':name,'binder':var,'type':typ,'implicit':op=='{','classification':kind}
                rows.append(row);local.append(row)
            pos=j
        body_start=c.index(':=',pos,end)+2
        body=c[body_start:end]
        for row in local:
            if row['classification']!='DATA':
                assert re.search(r'\b'+re.escape(row['binder'])+r'\b',body) or (row['classification']=='ARITHMETIC_BOUND' and re.search(r'\bomega\b',body)),('unaccounted premise',name,row)
        defs[name]={'module':module,'signature':norm(c[pos+1:body_start-2]),'logical_inputs':[r['binder'] for r in local if r['classification']!='DATA']}
    assert not re.search(r'(?m)^\s*(variable|axiom|constant|instance)\b',c)
    return rows,defs

def main():
    t=time.perf_counter();seen={};records={}
    def pin(p,expected=None,role='source'):
        p=p.resolve();rel=p.relative_to(ROOT).as_posix();h=sha(p)
        if expected:assert h==expected,rel
        records[rel]={'path':rel,'sha256':h,'bytes':p.stat().st_size,'role':role}
    for n,h in PINS.items():pin(PROD/n,h,'candidate source or metadata')
    pin(ACCEPT,ACCEPT_SHA,'accepted prior source provenance, not kernel evidence')
    hand=json.loads((PROD/'handoff.json').read_text());accepted=json.loads(ACCEPT.read_text())
    maps={r['module']:r for r in accepted['champion_import_order']}
    assert len(maps)==48
    for r in hand['moduleMap']:
        assert r['module'] not in maps;maps[r['module']]=r
    order=[];external=set();edges=[]
    def visit(module):
        if module in seen:assert seen[module]=='done';return
        seen[module]='active';r=maps[module];p=ROOT/r['path'];pin(p,r['sha256'],'Champion source closure')
        c=scan_safe(p.read_text(encoding='utf-8'))
        for dep in re.findall(r'(?m)^\s*(?:public\s+)?import\s+([\w.]+)',c):
            edges.append([module,dep])
            assert '.Targets.' not in dep and not dep.endswith(('.BlankHalts','.BlankNonhalting'))
            if dep.startswith('Champion.'):
                assert dep in maps,('missing map',dep);visit(dep)
            else:external.add(dep)
        seen[module]='done';order.append(module)
    visit('Champion.K214.Source.ResidualHaltExtraction');assert len(order)==51
    for r in accepted['frozen_inputs']:pin(ROOT/r['path'],r['sha256'],'frozen identity only')
    for r in hand['documentation']:pin(ROOT/r['path'],r['sha256'],'candidate documentation, not proof premise')
    for r in hand['moduleMap']:pin(ROOT/r['path'],r['sha256'],'new source mathematics reviewed')
    for r in json.loads((PROD/'source-check.json').read_text())['files']:
        pin(ROOT/r['path'],r['sha256'],'source integrity binding; receipt not executed')
    for n in ['M6/Source/Semantics.lean','M6/Source/Determinism.lean','M6/Source/Enumeration.lean','PA196/Commands/Store.lean']:
        pin(ROOT/'lanes/bb196-lean-build/pa196'/n,role='actual external definition/interface read')
    pin(ROOT/'review/k214-residual-scheduler-source-review-20261119/review.txt','2e024c6470c919d2aed453e39a1a76f380f50c5329c5945fd39d6f48e9e9d049','prior mathematical review consumed')
    rows=[];defs={}
    for r in hand['moduleMap']:
        rr,dd=parse_decls((ROOT/r['path']).read_text(encoding='utf-8'),r['module'].split('.')[-1]);rows+=rr;defs.update(dd)
    assert len(rows)==64 and len(defs)==13
    counts={}
    for r in rows:counts[r['classification']]=counts.get(r['classification'],0)+1
    assert counts=={'DATA':52,'COMPUTED_RESULT_SELECTION':2,'ACTUAL_SOURCE_TRACE':7,'ARITHMETIC_BOUND':2,'ACTUAL_SOURCE_HALTING':1}
    expected=json.loads((PROD/'binder-audit.json').read_text())['rows']
    key=lambda r:(r['module'],r['declaration'],r['binder'])
    assert sorted(rows,key=key)==sorted(expected,key=key)
    # Documentary parser/closure controls; no interpreter or proof execution.
    controls=[]
    for tag,s in [('custom_axiom','axiom bad : False'),('hidden_hole','theorem bad : False := by sorry')]:
        try:scan_safe(s)
        except AssertionError:controls.append(tag)
        else:raise AssertionError(tag)
    scan_safe('/- axiom bad : False /- sorry -/ -/\n-- admit\ntheorem ok : True := by trivial')
    controls.append('comment_only_words_allowed')
    altered=(ROOT/hand['moduleMap'][0]['path']).read_text().replace('(h : executeSchedule','(assumed_progress : True) (h : executeSchedule',1)
    try:parse_decls(altered,'ScheduleProgress')
    except AssertionError:controls.append('added_progress_supplier_rejected')
    else:raise AssertionError('added supplier')
    return {'status':'PASS_SOURCE_BINDER_AND_CLOSURE_CHECK_ONLY','seconds':time.perf_counter()-t,
      'source_pins':len(records),'records':list(records.values()),'new_declarations':defs,'binder_rows':rows,'binder_counts':counts,
      'champion_import_order':order,'champion_edges':edges,'external_frontier':sorted(external),
      'frozen_identities':len(accepted['frozen_inputs']),'controls':controls,
      'logical_scope':'Source math reviewed separately; uncompiled types and axioms remain unobserved',
      'proof_replay':0,'machine_or_source_execution':0,'builds':0,'remote_actions':0,'producer_imports':0}
if __name__=='__main__':print(json.dumps(main(),indent=2))
