from scalar import *
import itertools,sys
from collections import Counter
ns={'__file__':str(root/'price194.py')}
exec((root/'price194.py').read_text(encoding='utf-8-sig').split('assert assemble(old)')[0],ns)
assemble,old,tree=map(ns.get,['assemble','old','tree'])
def at(t,p):
    for c in p:t=t[int(c)]
    return t
def rep(t,p,u):
    if not p:return u
    b=int(p[0]);s=list(t);s[b]=rep(s[b],p[1:],u);return tuple(s)
def leaves(t,p=''):
    if isinstance(t[0],str):return [[p,*t]]
    return leaves(t[0],p+'0')+leaves(t[1],p+'1')
first,second,last=patches
# Unconditional first jump skips all of second; preserve or choose any legal body.
t0=rep(old,first,('CB',1))
mid=[at(old,second)]+[(k,r) for k in ['CI','CD'] for r in range(9)]+[('CC',1),('CB',1)]
tail=[(('CD',r),('CI',r)) for r in range(9)]+[(('CB',1),u) for u in mid[1:]]+[(('CB',1),at(old,last)[1])]
best={};scores=Counter()
for i,j in itertools.product(range(len(mid)),range(len(tail))):
    t=rep(rep(t0,second,mid[i]),last,tail[j])
    lit=assemble(t);n=(len(lit.splitlines())-1)//2;scores[n]+=1
    if n not in best:best[n]=(i,j,lit,t)
print('prices',scores,flush=True)
for n,(i,j,lit,t) in sorted(best.items())[:3]:
    stem=f'scalar-variants-{n}';(root/(stem+'.tm')).write_bytes(lit.encode());(root/(stem+'.sites.json')).write_text(json.dumps(leaves(t),separators=(',',':')));print(n,i,j)
