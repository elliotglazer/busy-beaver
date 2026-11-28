"""Replay old rows and translate them to AX/MP rows in the disassembled 21-schema family."""
from pathlib import Path
import json,gzip,hashlib,sys
from functools import lru_cache
D=Path(__file__).resolve().parent
oldfile=Path(sys.argv[1])/'efa-sum-formulas.json';newfile=Path(sys.argv[2])/'ax-current-source-check.json'
old=json.loads(oldfile.read_text());new=json.loads(newfile.read_text('utf-8-sig'))['frozen_axiom_ASTs']
def read(path):return json.loads(gzip.decompress(path.read_bytes()))
def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
assert digest(oldfile)=='9382ec822c32c5d447a709c19b94a8de19710e19d70fabc7d3b10e32f4836917'
axH=[['E',['C',29,0],['C',1,0]],['E',['C',29,1],['C',21,29]]]
old+=axH;new=[new[0],*axH,*new[1:]]
opname={'comp':'C','eqCode':'E','pairCode':'P','sumCode':'SUM','imp':'Imp','BR':'SUM','I':'Imp'}
class Arena:
    def __init__(self):self.nodes=[];self.ids={}
    def make(self,*args):
        if args not in self.ids:self.ids[args]=len(self.nodes);self.nodes.append(args)
        return self.ids[args]
def inst(A,ast,vals):
    if isinstance(ast,(str,int)):
        return vals[ast] if ast in ('a','b','c') else A.make(int(ast))
    op,a,b=ast
    return A.make(opname.get(op,op),inst(A,a,vals),inst(A,b,vals))
def env(a,b,c):return dict(a=a,b=b,c=c)
def expected(A,identity):
    z,s,l,r,plus,sub,e,h=[A.make(i) for i in (0,1,5,9,13,17,21,29)]
    c=lambda a,b:A.make('C',a,b);p=lambda a,b:A.make('P',a,b);eq=lambda a,b:A.make('E',a,b)
    minus=lambda a,b:c(sub,p(a,b));add=lambda a,b:c(plus,p(a,b));neg=c(sub,p(c(s,z),identity))
    delta=lambda a,b:c(neg,add(minus(a,b),minus(b,a)))
    a,b,x=l,c(l,r),c(r,r);ha,hb=c(h,a),c(h,b);F=minus(delta(a,b),delta(ha,hb))
    G=minus(delta(a,b),delta(c(e,ha),c(e,hb)));gap=minus(F,G)
    pack=lambda a,b,c:p(a,p(b,c))
    return {'zero_face_0':eq(c(F,pack(z,b,x)),z),'zero_face_1':eq(c(F,pack(a,z,x)),z),'successor_gap':eq(add(c(F,pack(c(s,a),c(s,b),x)),gap),F),'QH':eq(F,z)}
outpath=D/'qh-current.json.gz'
def check_current(cert):
    A=Arena(); nod=cert['nodes'];sort=[]
    for i,row in enumerate(nod):
        op,*ch=row
        if not ch:
            assert type(op)==int and op in (0,1,5,9,13,17,21,25,29);kind='term'
        else:
            assert len(ch)==2 and all(type(x)==int and 0<=x<i for x in ch)
            if op=='Imp':assert all(sort[x]=='formula' for x in ch);kind='formula'
            else:assert op in ['C','P','SUM','E'] and all(sort[x]=='term' for x in ch);kind='formula' if op=='E' else 'term'
        sort.append(kind);assert A.make(*row)==i
    vals=[];used=set();cn={}
    for row in cert['rows']:
        k,*args=row
        if k=='AX':
            i,a,b,c=args;assert 0<=i<len(new) and all(0<=j<len(nod) and sort[j]=='term' for j in (a,b,c));v=inst(A,new[i],env(a,b,c));used.add(i)
        else:
            j,k=args;assert row[0]=='MP' and all(0<=v<len(vals) for v in args)
            op,prem,v=A.nodes[vals[j]];assert (op,prem)==('Imp',vals[k])
        vals.append(v)
    ex=expected(A,A.make(25))
    for name,idx in cert['endpoints'].items():assert vals[idx]==ex[name],name;cn[name]=idx
    assert set(cn)==set(ex)
    return dict(rows=len(vals),nodes=len(nod),used_axioms=sorted(used),endpoints=cn)
if '--replay' in sys.argv or '--corrupt' in sys.argv:
    cert=read(outpath)
    if '--corrupt' in sys.argv:
        row=next(r for r in cert['rows'] if r[:2]==['AX',2]);row[1]=1
    result=check_current(cert);print(json.dumps(result));raise SystemExit
cert=read(D/'qh-symbolic.json.gz');A=Arena();B=Arena()
atoms=dict(Z=0,S=1,L=5,R=9,ADD=13,SUB=17,EXP=21,H=29);orig=[];tr=[]
for node in cert['nodes']:
    op,*args=node
    if not args:
        i=atoms[op];u=A.make(i);v=B.make(i)
    else:
        u=A.make(op,*(orig[j] for j in args));children=[tr[j] for j in args]
        if op=='P' and children==[B.make(5),B.make(9)]:v=B.make(25)
        else:v=B.make(op,*children)
    orig.append(u);tr.append(v)
omap=dict(zip(orig,tr,strict=True))
zero=B.make(0);j25=B.make(25);l=B.make(5);r=B.make(9)
def mk(op,a,b):return B.make(op,a,b)
rows=[];values=[];memo={}
def emit(r,v):
    if v not in memo:memo[v]=len(rows);rows.append(r);values.append(v)
    return memo[v]
def ax(i,a=zero,b=zero,c=zero):return emit(['AX',i,a,b,c],inst(B,new[i],env(a,b,c)))
def mp(j,k):
    op,p,v=B.nodes[values[j]];assert (op,p)==('Imp',values[k])
    return emit(['MP',j,k],v)
def trule(i):return [3,4,5,6,7,None,8,9,10,11,0,12,13,14,15,16,17,18,19,20,1,2][i]
def ends(i):
    tag,a,b=B.nodes[values[i]];assert tag=='E';return a,b
def common(i,j):
    x,a=ends(i);y,b=ends(j);assert x==y
    return mp(mp(ax(trule(15),a,b,x),i),j)
def refl(t):
    k=ax(trule(1),t);return common(k,k)
def sym(i):return common(i,refl(ends(i)[0]))
def trans(i,j):
    a,b=ends(i);v,c=ends(j);assert b==v
    return common(sym(i),j)
def comp_eq(i,j):
    a,b=ends(i);c,d=ends(j)
    return trans(mp(ax(trule(16),a,b,c),i),mp(ax(trule(17),c,d,b),j))
def pair_eq(i,j):
    a,b=ends(i);c,d=ends(j);t=mk('P',a,c);v=mk('P',b,d)
    lhs=trans(ax(trule(3),a,c),trans(i,sym(ax(trule(3),b,d))))
    rhs=trans(ax(trule(4),a,c),trans(j,sym(ax(trule(4),b,d))))
    return mp(mp(ax(trule(18),t,v),lhs),rhs)
ident=mk('P',l,r)
eta25=mp(mp(ax(trule(18),ident,j25),trans(ax(trule(3),l,r),sym(ax(trule(1),l)))),trans(ax(trule(4),l,r),sym(ax(trule(1),r))))
@lru_cache(None)
def repair(t,want):
    if t==want:return refl(t)
    if (t,want)==(ident,j25):return eta25
    op,a,b=B.nodes[t];op2,c,d=B.nodes[want];assert op==op2 and op in ('C','P')
    return (comp_eq if op=='C' else pair_eq)(repair(a,c),repair(b,d))
def convert(i,want,reverse=False):
    if values[i]==want:return i
    _,a,b=B.nodes[values[i]];_,c,d=B.nodes[want]
    if reverse:return trans(repair(c,a),trans(i,sym(repair(d,b))))
    return trans(sym(repair(a,c)),trans(i,repair(b,d)))
def adapt(i,want):
    if values[i]==want:return i
    return (i,want) if B.nodes[want][0]=='Imp' else convert(i,want)
def consume(token,arg):
    if isinstance(token,int):return mp(token,arg)
    i,want=token;_,actual,_=B.nodes[values[i]];_,p,rest=B.nodes[want]
    assert values[arg]==p
    return adapt(mp(i,convert(arg,actual,True)),rest)
oldvals=[];lines=[]
for row in cert['proof']:
    if row[0]=='AX':
        _,i,ai,bi,ci=row
        a,b,c=[tr[j] for j in (ai,bi,ci)]
        ov=inst(A,old[i],env(*(orig[j] for j in (ai,bi,ci))))
        if i==5:
            x,y=mk('C',l,a),mk('C',r,a)
            pair=mk('P',x,y)
            m=mp(mp(ax(trule(18),pair,a),ax(trule(3),x,y)),ax(trule(4),x,y))
        elif i in (3,4) and (a,b)==(l,r):m=ax(trule(1),a if i==3 else b)
        else:m=adapt(ax(trule(i),a,b,c),omap[ov])
    else:
        _,j,k=row;op,p,ov=A.nodes[oldvals[j]];assert (op,p)==('Imp',oldvals[k]);m=consume(lines[j],lines[k])
    assert omap[ov]==(values[m] if isinstance(m,int) else m[1])
    lines.append(m);oldvals.append(ov)
old_exp=expected(A,A.make('P',A.make(5),A.make(9)))
for name,endpoint in cert['conclusions'].items():
    i=endpoint['line'];assert oldvals[i]==orig[endpoint['formula']]==old_exp[name]
out={'nodes':B.nodes,'rows':rows,'endpoints':{k:lines[v['line']] for k,v in cert['conclusions'].items()}}
outpath.write_bytes(gzip.compress((json.dumps(out,separators=(',',':'))+'\n').encode(),mtime=0))
answer=check_current(out);answer.update(old_rows=len(lines),sha256=digest(outpath),source_schema_bank_sha256=digest(newfile));(D/'checked.json').write_text(json.dumps(answer,indent=2)+'\n');print(json.dumps(answer))

