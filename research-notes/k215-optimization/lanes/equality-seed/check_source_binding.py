"""Independent symbolic source/axiom binding for the no-G positive-K candidate.
No optimizer imports and no large numeric formula-code evaluation.
"""
from pathlib import Path
import hashlib, json
from collections import Counter
HERE=Path(__file__).resolve().parent
PROJECT=HERE.parent.parent
BASE=Path(r'C:\Users\glaze\Documents\Codex\2026-10-20\k230-pa-mm0\work\pa-mm0\reference\k215\upstream\sites215.json')
CAND=PROJECT/'lanes/emitter-sharing/combined-g-01-0.json'
BASE_SHA='17af207195179b2508bf91154cd00739374f8862207ca21b9a3cb9098aa6f5ba'
CAND_SHA='5892303a765afc25b032f30b07f5ea618eca95e396a7251b2009a44f0df03d12'

def read(path, expected):
    raw=path.read_bytes(); digest=hashlib.sha256(raw).hexdigest()
    assert digest==expected,(path,digest)
    rows=json.loads(raw)
    trie={}; bounds={}; order=[]
    for i,(p,op,n) in enumerate(rows):
        assert p and set(p)<={'0','1'} and op in {'CI','CD','CB','CC','CH'}
        assert (op=='CH' and n is None) or (type(n) is int and n>=0)
        assert op not in {'CI','CD'} or n<9
        assert op not in {'CB','CC'} or n>=1
        t=trie
        for c in p:
            assert 'leaf' not in t
            t=t.setdefault(c,{})
        assert not t;t['leaf']=i
    def visit(t,p):
        if 'leaf' in t:
            assert len(t)==1
            i=t['leaf'];order.append(i);v=(i,i+1)
        else:
            assert set(t)=={'0','1'}
            l=visit(t['0'],p+'0');r=visit(t['1'],p+'1')
            assert l[1]==r[0];v=l[0],r[1]
        bounds[p]=v;return v
    assert visit(trie,'')==(0,len(rows)) and order==list(range(len(rows)))
    def jump(p,edge,depth):
        while p:
            last=p[-1];p=p[:-1]
            if last==edge:
                depth-=1
                if depth==0:return bounds[p][1]%len(rows) if edge=='0' else bounds[p][0]
        return 0
    graph=[]
    for i,(p,op,n) in enumerate(rows):
        nxt=(i+1)%len(rows)
        graph.append([nxt] if op=='CI' else [jump(p,'0',1),nxt] if op=='CD' else
                     [jump(p,'0',n)] if op=='CB' else [jump(p,'1',n)] if op=='CC' else [])
    return rows,graph

# Literal primitive instruction words. R1=tw,R2=ws,R3=c,R4=a,R5=b;
# R6/R7 are scratch registers. A copy preserves its source register.
Z=(('CD',1),('CI',6),('CC',2),('CD',2),('CI',1),('CC',2),
   ('CD',1),('CI',7),('CI',6),('CC',3),('CD',6),('CI',7),
   ('CD',6),('CI',1),('CC',2),('CC',3),('CD',7),('CI',2),('CC',2))
IM=(('CD',2),('CI',7),('CD',6),('CB',1),('CD',7),('CI',6),('CC',2),('CC',3),
    ('CD',7),('CI',2),('CC',2),('CD',1),('CI',7),('CI',6),('CC',3),
    ('CD',6),('CI',7),('CD',6),('CI',1),('CC',2),('CC',3),
    ('CD',7),('CI',1),('CI',1),('CI',1),('CI',1),('CC',2))
INC=(('CI',1),)
MAC={'Z':Z,'F':Z+INC,'I':IM,'R':IM+INC,'Q':IM+INC*2,'E':IM+INC*3}
for name,reg in [('a',4),('b',5),('c',3)]:
    MAC[name]=Z+(('CD',reg),('CI',1),('CI',6),('CC',3),('CD',6),('CI',reg),('CC',2))

def tokens(rows,lo,hi):
    word=[tuple(r[1:]) for r in rows];out=[];at=lo
    choices=sorted(MAC,key=lambda k:-len(MAC[k]))
    while at<hi:
        for k in choices:
            m=MAC[k]
            if at+len(m)<=hi and tuple(word[at:at+len(m)])==m:
                out.append((k,at,at+len(m)));at+=len(m);break
        else:raise AssertionError(('unparsed source',at,word[at]))
    return out

def signature(graph,lo,hi):
    return tuple(tuple(t-lo if lo<=t<=hi else ('external',t) for t in graph[i]) for i in range(lo,hi))

I=lambda a,b:('I',a,b)
R=lambda a,b:('R',a,b)
Q=lambda a,b:('Q',a,b)
E=lambda a,b:('E',a,b)
N=lambda a:I(a,'F')
Ex=lambda a,p:N(Q(a,N(p)))
def req(b,k,m):return Q(b,I(m,N(Q(b,I(m,N(R(b,k)))))))
def clos(a,b,k,m):return Q(b,I(R(b,k),N(Q(a,I(m,N(Q(a,I(Q(k,I(R(k,a),R(k,b))),req(b,k,m)))))))))
def seed(a,b,c):return Q(c,I(clos(a,b,c,c),N(req(b,c,c))))
def vrel(a,b,c):return I(R(a,b),Q(c,R(a,b)))
def delta(a,b,c):return I(E(a,b),Q(c,E(a,b)))
def expected(no_g):
    a,b,c,u='a','b','c','u'
    ans=[I(I(I(c,u),a),I(I(a,c),I(b,c)))]
    if not no_g:ans+=[I(E(c,a),I(E(c,b),Q(R(a,b),E(a,b))))]
    ans += [I(Ex(a,Q(a,c)),c),I(E(c,a),I(R(c,b),R(a,b))),
            I(Q(a,Q(b,c)),Q(b,Q(a,c))),I(E(a,b),I(R(c,a),R(c,b))),
            I(Q(a,I(b,c)),I(Q(a,b),Q(a,c))),Ex(a,E(a,b))]
    ans += [N(I(vrel(a,b,c),I(delta(a,b,c),seed(a,b,c)))) if no_g else N(I(vrel(a,b,c),seed(a,b,c)))]
    return ans

def forest(ts,partial=False):
    st=[(I('c','u'),214,214)] if partial else []
    for k,lo,hi in ts:
        if k in {'a','b','c','F','Z'}:st.append((k,lo,hi))
        else:
            r,_,_=st.pop();l,start,_=st.pop();st.append(((k,l,r),start,hi))
    return st

def pretty(f):
    if isinstance(f,str):return f
    return f[0]+'('+pretty(f[1])+','+pretty(f[2])+')'

def main():
    br,bg=read(BASE,BASE_SHA);cr,cg=read(CAND,CAND_SHA)
    assert (len(br),len(cr))==(4751,4615)
    bt=tokens(br,26,107)+tokens(br,214,4556)
    ct=tokens(cr,26,107)+tokens(cr,214,4420)
    sigs={}
    for k,lo,hi in bt:
        sig=signature(bg,lo,hi)
        assert all(all(type(v) is int for v in targets) for targets in sig),(k,lo,'macro escape',sig)
        if k in sigs:assert sigs[k]==sig,('baseline macro cfg disagreement',k,lo)
        else:sigs[k]=sig
    for k,lo,hi in ct:assert signature(cg,lo,hi)==sigs[k],('candidate macro cfg differs',k,lo)
    assert [x[0] for x in forest(tokens(br,26,107))]==[Q('a','b')]
    assert [x[0] for x in forest(tokens(cr,26,107))]==[Q('a','b')]
    old=forest(tokens(br,214,4556),True);new=forest(tokens(cr,214,4420),True)
    assert [x[0] for x in old]==expected(False),'baseline forest mismatch'
    assert [x[0] for x in new]==expected(True),'candidate forest mismatch'
    # Preserve all code outside the G deletion and K-bundle replacement.
    ranges=[(0,479,0),(888,2643,479),(4556,4751,4420)]
    def image(t):
        for lo,hi,dest in ranges:
            if lo<=t<hi:return dest+t-lo
        if t==2643:return 2234
        if t==479:return 479
        raise AssertionError(('edge into replaced interior',t))
    count=0
    for lo,hi,dest in ranges:
        for i in range(lo,hi):
            j=dest+i-lo
            assert br[i][1:]==cr[j][1:]
            assert [image(t) for t in bg[i]]==cg[j],('preserved cfg changed',i,j,bg[i],cg[j])
            count+=1
    # Prefix data interface inherited from baseline: at26 r4=U,r5=H;
    # at214 r4=A=U+x,r5=B=H+y,r3=C, tw=I(C,U).
    labels=['rho8','rho6','rho5','rho4','rho3','rho2','rho1','bundle']
    report={'status':'pass','candidate':str(CAND),'candidate_sha256':CAND_SHA,
            'baseline_sha256':BASE_SHA,'candidate_leaf_count':len(cr),
            'checked_unchanged_control_flow_leaves':count,
            'checked_macro_instances':len(ct),'macro_counts':dict(Counter(t[0] for t in ct)),
            'emission_forest':[{'label':label,'interval':[lo,hi],'formula':pretty(f)} for label,(f,lo,hi) in zip(labels,new)],
            'gate':'0 if C=A or C=B; otherwise N(I(Vrel(A,B,C),I(Delta(A,B,C),nksOriginal(A,B,C))))',
            'guards':['C != A and C != B for all three bundled conjuncts','U <= A for emitted rho8'],
            'stack_top_first':['rho1(A,B)','rho2(A,B,C)','rho3(A,B,C)','rho4(A,B,C)','rho5(A,B,C)','rho6(A,C)','rho8(A,B,C,U)','Q(U,H)','old tw','old ws tail'],
            'macro_contracts':{'Z':'(tw,ws) -> (0,P(tw,ws))','copy a/b/c':'(tw,ws) -> (register,P(tw,ws)); source register preserved','I':'(tw,P(head,tail)) -> (4*P(head,tw),tail)','F':'push old tw, set tw=1','R/Q/E':'I then add 1/2/3'},
            'scope':['Source graph equality on unchanged code, symbolic macro reparse and identical macro control-flow signatures are checked.','Arithmetic correctness of inherited macros and prefix field-decoding interfaces use the pinned baseline source theorems; not re-proved by this checker.','No physical TM simulation or unbounded end-to-end proof is claimed.']}
    (HERE/'source-binding-result.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:report[k] for k in ['status','candidate_leaf_count','checked_unchanged_control_flow_leaves','checked_macro_instances']},indent=2))
if __name__=='__main__':main()
