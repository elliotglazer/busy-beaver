from pathlib import Path
import hashlib, json, copy, time
ROOT=Path(r"C:/Users/glaze/Documents/Codex/2026-11-12/k215-optimization")
BASE=Path(__file__).resolve().parent
EXPECTED_MANIFEST="822dc3a2ab2d89d006a3b864f9734fdea888670663c86236d5905c12ac8349b9"
def sha(b): return hashlib.sha256(b).hexdigest()
def terms(x):
    if isinstance(x,dict): return 1+sum(1+terms(v) for v in x.values())
    if isinstance(x,list): return 1+sum(map(terms,x))
    return 1
def validate(rows):
    assert len(rows)==32
    seen=set()
    for row in rows:
        p=Path(row['path'])
        assert not p.is_absolute() and '..' not in p.parts
        assert row['path'] not in seen
        seen.add(row['path'])
        if row['path'].startswith('review/'):
            assert row['role']=='root acceptance provenance only'
        raw=(ROOT/p).read_bytes()
        assert len(raw)==row['bytes']
        assert sha(raw)==row['sha256']
    return len(seen)
def main():
    t=time.perf_counter()
    raw=(BASE/'review-pins-v1.json').read_bytes()
    assert sha(raw)==EXPECTED_MANIFEST
    data=json.loads(raw)
    checked=validate(data['sources'])
    controls=[]
    for kind in ('wrong_hash','changed_length','duplicate_source','escaping_path','root_record_as_premise'):
        bad=copy.deepcopy(data['sources'])
        if kind=='wrong_hash':bad[0]['sha256']='0'*64
        if kind=='changed_length':bad[0]['bytes']+=1
        if kind=='duplicate_source':bad[1]=copy.deepcopy(bad[0])
        if kind=='escaping_path':bad[0]['path']='../outside'
        if kind=='root_record_as_premise':
            next(r for r in bad if r['path'].startswith('review/'))['role']='theorem premise'
        try:validate(bad)
        except (AssertionError,FileNotFoundError):controls.append(kind)
        else:raise AssertionError('control accepted '+kind)
    sizes={}
    for n in ['review-pins-v1.json','review-note-v1.txt','check-review-v1.py']:
        b=(BASE/n).read_bytes();assert len(b)<3*1024*1024
        count=terms(json.loads(b)) if n.endswith('.json') else len(b.decode().split())
        assert count<50000
        sizes[n]={'bytes':len(b),'sha256':sha(b),'serialized_terms_or_text_words':count}
    return {'status':'PASS_STATIC_INTEGRITY_ONLY','source_bindings':checked,'controls_rejected':controls,
            'files':sizes,'seconds':time.perf_counter()-t,
            'mathematical_verdict':'Conventional PASS from review-note-v1.txt; not established by this checker',
            'proof_or_machine_runs':0,'producer_imports':0,'builds':0,'remote_actions':0}
if __name__=='__main__':print(json.dumps(main(),indent=2))
