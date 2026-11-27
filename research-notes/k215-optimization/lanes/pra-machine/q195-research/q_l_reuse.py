"""One exact-formula common-term reuse probe for Q's binary-formula source."""
from pathlib import Path
import sys,json,hashlib,itertools,time
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
LANES=HERE.parents[1]
sys.path.insert(0,str(LANES/'q-machine'))
sys.path.insert(0,str(HERE.parent))
import binary_formula_n as old
from k_direct_q31 import rename,run,pair
q,pa,s,sp=old.q,old.q.pa,old.q.s,old.q.sp
inc=('CI',1)
move=lambda src,dst:rename(pa.N['node37'],{1:src,6:dst})
copy16=rename(pa.mac['La'],{5:1,1:6,6:7})
one_core=(pa.N['node64'][0],move(7,1))
dup=sp.serial([copy16,rename(one_core,{1:2})])
two_core=(pa.N['node64'][0],(('CD',7),((inc,inc),('CC',2))))
erev=sp.serial([pa.mac['I'][0],rename(two_core,{1:6,6:1}),move(6,1),inc,inc,inc])
mac=dict(old.mac,DUP=dup,EREV=erev)
L=old.axioms[0][1][1]
Ltokens=('a','b','A','DUP','c','A','EREV')

def tokens(f):
    if f==L:return list(Ltokens)
    if isinstance(f,str):return [f]
    op,a,b=f
    return tokens(a)+tokens(b)+[op]

def initial(t,stack):
    r={j:j*3+1 for j in range(25)}
    r[1],r[2],r[6],r[7]=t,stack,0,0
    return r

def check_macros():
    assert sp.size(dup)==20 and sp.size(erev)==31
    assert s.boundary(dup)==s.boundary(erev)==(0,0,False)
    counts={'dup':0,'reverse_e':0,'whole_L':0};maximum=0
    for t,stack in itertools.product(range(7),range(7)):
        before=initial(t,stack);want=dict(before);want[2]=pair(t,stack)
        actual,steps=run(dup,before);assert actual==want
        maximum=max(maximum,steps);counts['dup']+=1
    for a,b,tail in itertools.product(range(5),range(5),(0,1,3)):
        before=initial(b,pair(a,tail));want=dict(before)
        want[1],want[2]=2*pair(b,a)+3,tail
        actual,steps=run(erev,before);assert actual==want
        maximum=max(maximum,steps);counts['reverse_e']+=1
    original=sp.serial([old.mac[t] for t in q.old.q.tokens(L)])
    replacement=sp.serial([mac[t] for t in Ltokens])
    for a,b,c,top,stack in itertools.product(range(2),range(2),range(2),range(2),(0,1)):
        before=initial(top,stack);before[4],before[5],before[3]=a,b,c
        want=dict(before);want[1]=old.encode(L,{'a':a,'b':b,'c':c});want[2]=pair(top,stack)
        actual,steps=run(replacement,before,2000000)
        prior,psteps=run(original,before,2000000)
        assert actual==prior==want,(a,b,c,top,stack)
        maximum=max(maximum,steps,psteps);counts['whole_L']+=1
    wrong=sp.serial([mac[t] for t in Ltokens[:-1]]+[mac['E']])
    before=initial(0,0);before[4]=before[5]=before[3]=0
    result,_=run(wrong,before)
    assert result[1]!=old.encode(L,{'a':0,'b':0,'c':0})
    dirty=[]
    for j in (6,7):
        before=initial(2,1);before[j]=1;want=dict(before);want[2]=pair(2,1)
        actual,_=run(dup,before);assert actual!=want;dirty.append(j)
    return {'cases':counts,'maximum_steps':maximum,'opposite_e_negative_control':True,
            'dirty_scratch_negative_controls':dirty,'old_L_leaves':sp.size(original),
            'new_L_leaves':sp.size(replacement),'dup_leaves':sp.size(dup),'reverse_e_leaves':sp.size(erev)}

def symbolic_check(ts):
    top='old_top';stack=[]
    for t in ts:
        if t=='DUP':stack.append(top)
        elif t=='EREV':top=('E',top,stack.pop())
        elif t in ('A','E','I'):top=(t,stack.pop(),top)
        else:stack.append(top);top=t
    assert (stack,top)==(['old_top']+[f for _,f in old.axioms[:-1]],old.axioms[-1][1])
    return {'exact_original_formula_rows':6,'reused_L_occurrences':ts.count('DUP'),
            'same_stack_order':True,'same_guarded_last_row':True}

def main():
    parent=LANES/'q-machine/binary-formula-n.sites.json'
    parent_bytes=parent.read_bytes();parent_sha=hashlib.sha256(parent_bytes).hexdigest()
    assert parent_sha=='d0932824189b8687463049cf2455f62e3732d947848b8d6b405355544091ec0c'
    diagnostic=check_macros()
    ts=[t for _,f in old.axioms for t in tokens(f)]
    symbolic=symbolic_check(ts);assert ts.count('DUP')==ts.count('EREV')==3
    parent_rows=json.loads(parent_bytes);parent_tree=s.tree(parent_rows)
    lo=old.mapped(503);hi=lo+sp.size(old.emitter)
    assert [r[1:]for r in parent_rows[lo:hi]]==[r[1:]for r in s.sites(old.emitter)]
    block=q.old.q.balance([mac[t]for t in ts])
    tree=sp.apply_closed_splices(parent_tree,{(lo,hi):block})
    old.word_dp.e.mac=mac
    start=time.monotonic()
    candidate=old.word_dp.optimize(tree,lo,lo+sp.size(block),ts,width=1,zero_bound=6)
    elapsed=time.monotonic()-start
    rows=s.sites(candidate);plain_rows=s.sites(tree)
    assert [r[1:]for r in rows]==[r[1:]for r in plain_rows]
    assert s.graph_intervals(rows)==s.graph_intervals(plain_rows)==s.graph_arithmetic(rows)[0]
    before=s.graph_intervals(parent_rows);after=s.graph_intervals(rows)
    delta=sp.size(block)-(hi-lo)
    def index(i):
        assert not lo<i<hi,('external jump into changed emitter',i)
        return i if i<=lo else i+delta
    preserved=0
    for i in range(len(parent_rows)):
        if lo<=i<hi:continue
        j=index(i)
        assert list(parent_rows[i][1:])==list(rows[j][1:])
        assert after[j]==[before[i][0],[index(k)for k in before[i][1]]]
        preserved+=1
    raw=s.compact(rows);(HERE/'q-L-reuse.sites.json').write_bytes(raw)
    out={'status':'EXACT_FORMULA_SOURCE_CONTRACT_PASS','parent_sha256':parent_sha,
         'source_sha256':hashlib.sha256(raw).hexdigest(),
         'parent_metrics':s.metrics(parent_tree),'candidate_metrics':s.metrics(candidate),
         'diagnostic':diagnostic,'symbolic_formula_check':symbolic,
         'unchanged_outside_instructions':preserved,'emitter_range_parent':[lo,hi],
         'emitter_range_candidate':[lo,lo+sp.size(block)],'optimization_seconds':elapsed,
         'scope':'Uniform macro proof plus bounded register diagnostics and full symbolic row identity. No literal allocation, physical runtime claim or new state count.'}
    (HERE/'q-L-reuse-result.json').write_text(json.dumps(out,indent=2)+'\n')
    assert parent.read_bytes()==parent_bytes
    print(json.dumps(out))
if __name__=='__main__':main()
