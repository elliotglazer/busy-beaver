"""Finite symbolic AX/MP adapters for the seven-family equality-free N basis."""
from pathlib import Path
from copy import deepcopy
import json

def Z():return ('Z',)
def V(s):return ('v',s)
def B(a,b):return ('B',a,b)
def E(a,b):return ('E',a,b)
def I(a,b):return ('I',a,b)
F=('F',)

def ax(k,args):
    if k=='N1':
        a,=args;return I(E(B(Z(),a),Z()),F)
    if k=='D':
        a,b=args;return E(B(B(a,b),b),B(a,b))
    a,b,c=args
    if k=='CO':return I(E(c,a),I(E(c,b),E(a,b)))
    if k=='BL':return I(E(a,b),E(B(a,c),B(b,c)))
    if k=='BR':return I(E(a,b),E(B(c,a),B(c,b)))
    l=E(B(B(a,b),c),B(a,b));aa=E(B(a,c),a);r=E(c,b)
    if k=='N2f':return I(l,I(I(aa,F),r))
    if k=='N2l':return I(aa,l)
    raise AssertionError(k)

class Proof:
    def __init__(self):self.steps=[];self.values=[]
    def add(self,step,value):
        self.steps.append(step);self.values.append(value);return len(self.steps)-1
    def hyp(self,a):return self.add(('HYP',a),a)
    def ax(self,k,*args):return self.add(('AX',k,args),ax(k,args))
    def mp(self,ab,a):
        assert self.values[ab][0]=='I' and self.values[ab][1]==self.values[a]
        return self.add(('MP',ab,a),self.values[ab][2])
    def refl(self,t):
        d=self.ax('D',Z(),t);fw=self.ax('N2f',Z(),t,t)
        cond=self.mp(fw,d);n=self.ax('N1',t);return self.mp(cond,n)
    def sym(self,a,b,h):
        co=self.ax('CO',b,a,a);q=self.mp(co,h);r=self.refl(a);return self.mp(q,r)
    def trans(self,a,b,c,ab,bc):
        ba=self.sym(a,b,ab);co=self.ax('CO',a,c,b);q=self.mp(co,ba);return self.mp(q,bc)

def replay(steps):
    values=[];hyps=[]
    for s in steps:
        if s[0]=='HYP':v=s[1];hyps.append(v)
        elif s[0]=='AX':v=ax(s[1],s[2])
        else:
            assert s[0]=='MP'
            f,a=values[s[1]],values[s[2]]
            assert f[0]=='I'and f[1]==a
            v=f[2]
        values.append(v)
    return values[-1],hyps

def main():
    a,b,c=map(V,['a','b','c']);proofs=[]
    p=Proof();p.refl(a);proofs.append(('reflexivity',p,E(a,a),[]))
    p=Proof();h=p.hyp(E(a,b));p.sym(a,b,h)
    proofs.append(('symmetry',p,E(b,a),[E(a,b)]))
    p=Proof();ab=p.hyp(E(a,b));bc=p.hyp(E(b,c));p.trans(a,b,c,ab,bc)
    proofs.append(('transitivity',p,E(a,c),[E(a,b),E(b,c)]))
    p=Proof();cb=p.hyp(E(c,b));s=B(a,b);x=B(s,c);y=B(s,b)
    br=p.ax('BR',c,b,s);xy=p.mp(br,cb);ys=p.ax('D',a,b)
    p.trans(x,y,s,xy,ys)
    proofs.append(('full_N2right',p,E(B(B(a,b),c),B(a,b)),[E(c,b)]))
    out=[];negative=0
    for name,p,expected,hyps in proofs:
        got,found=replay(p.steps);assert got==expected and found==hyps
        bad=deepcopy(p.steps)
        last=next(i for i in range(len(bad)-1,-1,-1)if bad[i][0]=='MP')
        bad[last]=('MP',bad[last][1],bad[last][1])
        try:replay(bad)
        except AssertionError:negative+=1
        else:raise AssertionError('negative control accepted')
        out.append({'name':name,'steps':p.steps,'conclusion':expected,
                    'hypotheses':hyps,'line_count':len(p.steps)})
    result={'status':'SYMBOLIC_AX_MP_PASS','proofs':out,'negative_controls':negative,
      'scope':'Fixed algebraic adapters only; temporary hypotheses are discharged by ordinary implicational deduction; no kernel or literal machine claim.'}
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({'status':result['status'],'line_counts':{x['name']:x['line_count']for x in out},'negative_controls':negative}))
if __name__=='__main__':main()
