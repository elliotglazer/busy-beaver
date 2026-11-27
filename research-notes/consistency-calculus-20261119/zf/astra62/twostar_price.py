"""Price exact preserved or restricted H2 using local macro substitutions."""
from pathlib import Path
root=Path(__file__).resolve().parent
ns={'__file__':str(root/'retime.py')};exec((root/'retime.py').read_text(encoding='utf-8-sig').split('facts=[]')[0],ns)
globals().update({k:v for k,v in ns.items() if not k.startswith('__')})
inds=[120,122,131]
assert [ops[i] for i in inds]==['copyH','copyD','copyD'],[ops[i] for i in inds]
def blk(i):return sp.serial(sp.closed_forest(tree,*bind[i]))
def wrap(t,r,positive):
    cd=('CD',r);ci=('CI',r)
    return (cd,(ci,t)) if positive else ((cd,(ci,('CB',1))),t)
repl={o:next(blk(i) for i,sub in enumerate(ops) if sub==o) for o in ['copyH','copyD','copyA']}
facts=[]
def test(ed,desc):
    try:
        t=sp.apply_closed_splices(tree,ed);n,T,live=price(t)
    except (KeyError,ValueError,AssertionError):return
    facts.append([n,desc])
    if n<=206:
        import hashlib
        ids={q:i for i,q in enumerate(sorted(live))};ids[209]=n;stem='twostar-'+str(len(facts))
        lit=''.join(f'{ids[q]} {b} {w} {"R" if d==1 else "L"} {ids[z]}\n' for (q,b),(w,d,z) in sorted(T.items()) if q in live).encode(); data=s.compact(s.sites(t))
        (root/(stem+'.tm')).write_bytes(lit);(root/(stem+'.sites.json')).write_bytes(data)
        (root/(stem+'-receipt.json')).write_text(json.dumps(dict(states=n,description=desc,sha256=hashlib.sha256(lit).hexdigest(),source_sha256=hashlib.sha256(data).hexdigest(),native_to_dense=ids,decoder_entry=ids[74])))
for a,b,c in itertools.permutations(['copyH','copyD','copyA']):
    copies=[a,b,b];ed={bind[i]:repl[k] for i,k in zip(inds,copies) if ops[i]!=k}
    if ed:test(ed,['full',a,b])
    for polarity in [True,False]:
        # Selector on the third independent argument.
        r={'copyH':5,'copyD':4,'copyA':7}[c]
        ed={bind[i]:wrap(repl[k],r,positive) for i,k,positive in zip(inds,copies,[polarity,not polarity,not polarity])}
        test(ed,['star',a,b,c,polarity])
        # Only gate the source field. Arbitrary H2(x,d) when selector positive,
        # H2(0,d) otherwise; thus both complete stars remain available.
        ed={bind[i]:repl[k] for i,k in zip(inds,copies) if ops[i]!=k}
        ed[bind[inds[0]]]=wrap(repl[a],r,polarity)
        test(ed,['superset',a,b,c,polarity])
(root/'twostar-prices.json').write_text(json.dumps(facts,indent=1));print(len(facts),sorted(facts,key=lambda x:x[0])[:4])
