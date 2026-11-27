"""Bind reviewed universal helper contracts and symbolic AX execution to source.

The source sequences are independently expanded here and compared with the
frozen raw primitive tree. The analysis/proof of the recognised helper loops
is in SOURCE_REVIEW.md. This verifier imports only the standard library.
"""
from pathlib import Path
from hashlib import sha256
import json

ROOT=Path(__file__).resolve().parents[2]
HERE=Path(__file__).resolve().parent
NAMES=['nextproof','topwff','wffstack','axiomcode','param1','param2','scratch1','scratch2','prooflist']


def main():
    raw=(HERE/'actual_sequences.json').read_bytes()
    sequences={int(k):v for k,v in json.loads(raw).items()}
    source_path=ROOT/'schema_round/diagonal/outputs/diagonal_best234.sites.json'
    wanted=json.loads(source_path.read_text());expanded=[]
    def expand(q,path):
        if type(q) is int:
            a,b=sequences[q];expand(a,path+'0');expand(b,path+'1')
        elif q=='halt':expanded.append([path,'CH',None])
        elif q.startswith('_break.') or q.startswith('_continue.'):
            kind,n=q.split('.');expanded.append([path,'CB' if kind=='_break' else 'CC',int(n)])
        else:
            phase,name,op=q.split('.');assert phase=='3'
            assert op in ['inc','decnz']
            expanded.append([path,'CI' if op=='inc' else 'CD',NAMES.index(name)])
    expand(0,'')
    assert expanded==wanted,'sequence DAG does not expand to the frozen source'
    # Literal definitions used in the handwritten induction arguments.
    expected={
      0:[133,139],115:['3.prooflist.decnz',154],116:['3.wffstack.decnz',154],
      117:['3.scratch2.decnz',220],119:[160,120],120:[162,117],
      121:[171,122],122:[200,207],123:[124,128],124:['3.scratch1.decnz',125],
      125:[126,127],126:['3.param2.decnz','_continue.2'],127:[207,'3.param2.inc'],
      128:['3.param2.decnz',129],129:[199,'_break.1'],130:[123,166],132:[123,'halt'],
      133:[134,135],134:['3.prooflist.decnz','_break.1'],135:[194,136],136:[203,'3.nextproof.inc'],
      137:[138,211],138:['3.scratch1.decnz','_break.1'],139:[174,140],140:[175,141],
      141:[142,150],142:['3.axiomcode.decnz',143],143:[144,'_break.1'],144:[145,121],
      145:['3.axiomcode.decnz',146],146:[147,'_break.1'],147:[148,152],
      148:['3.axiomcode.decnz',149],149:[225,'_break.1'],150:[161,151],151:[216,130],
      152:['3.scratch1.inc',153],153:[221,222],154:[155,'_continue.2'],155:['3.scratch2.inc',137],
      156:[157,'3.topwff.inc'],157:[159,'3.topwff.inc'],158:[115,209],159:['3.topwff.inc','3.topwff.inc'],
      160:[116,212],161:[166,119],162:[215,163],163:['3.scratch1.decnz',164],
      164:[165,'_continue.3'],165:['3.scratch2.inc',208],166:[171,167],167:[198,205],
      168:[171,169],169:[193,201],170:[160,207],171:[216,172],172:[217,173],173:[162,212],
      174:[158,201],175:[158,205],176:[158,207],177:[171,'3.topwff.inc'],180:[119,159],182:[119,157],
      185:['3.scratch1.inc','_continue.2'],186:['3.topwff.inc','_continue.2'],187:[188,'_continue.2'],
      188:['3.scratch1.inc','3.scratch2.inc'],189:[190,'_continue.2'],190:['3.scratch1.inc','3.topwff.inc'],
      191:['3.param2.inc','_continue.2'],193:['3.axiomcode.decnz',189],
      194:['3.nextproof.decnz',195],195:[196,'_continue.2'],196:['3.prooflist.inc','3.scratch1.inc'],
      198:['3.param1.decnz',189],199:['3.param2.decnz','_continue.1'],200:['3.param2.decnz',189],
      201:['3.scratch1.decnz',202],202:['3.axiomcode.inc','_continue.2'],
      203:['3.scratch1.decnz',204],204:['3.nextproof.inc','_continue.2'],
      205:['3.scratch1.decnz',206],206:['3.param1.inc','_continue.2'],207:['3.scratch1.decnz',191],
      208:['3.scratch1.decnz',186],209:['3.scratch2.decnz',210],210:['3.prooflist.inc','_continue.2'],
      211:['3.scratch2.decnz',185],212:['3.scratch2.decnz',213],213:['3.wffstack.inc','_continue.2'],
      214:['3.topwff.decnz','_continue.1'],215:['3.topwff.decnz',187],216:['3.topwff.decnz',185],
      217:['3.wffstack.decnz',186],218:[177,119],220:[159,'_continue.2'],221:[242,242],222:[132,170],
      223:['3.axiomcode.decnz','_continue.1'],224:['3.param1.decnz','_continue.1'],225:[176,243],
      242:['3.scratch1.inc','3.scratch1.inc']}
    for q,definition in expected.items():assert sequences[q]==definition,('helper definition',q)
    # Normalized arithmetic expressions. The same 2P+3 code serves object
    # application and formula equality, so no spurious tag distinction exists.
    def C(offset,x,y):
        if type(x) is int and type(y) is int:return (x+y)*(x+y+1)+2*y+offset
        return ('C',offset,x,y)
    def plus(x,y):
        if x==0:return y
        if y==0:return x
        if type(x) is int and type(y) is int:return x+y
        return ('sum',x,y)
    def add_small(value,n):
        if type(value) is int:return value+n
        assert value[0]=='C'
        return ('C',value[1]+n,*value[2:])
    U=('symbol','U');D=('symbol','delta');H0=('symbol','old_h');Y=('symbol','y');C0=('symbol','c')
    oldtop=('symbol','old_top');tail=('symbol','old_tail')
    counter=('symbol','candidate_counter');stream=('symbol','proof_stream')
    regs={name:0 for name in NAMES};regs.update(param1=U,param2=H0,axiomcode=C0,topwff=oldtop,nextproof=counter,prooflist=stream,wffstack=tail)
    stack=[tail];inputs=[Y,D];events=[]
    def push(value):stack.append(regs['topwff']);regs['topwff']=value
    def run(q):
        if q in [166,121,168]:push(regs[{166:'param1',121:'param2',168:'axiomcode'}[q]])
        elif q==171:push(0)
        elif q==177:push(1)
        elif q in [119,180,182]:regs['topwff']=C({119:0,180:2,182:3}[q],stack.pop(),regs['topwff'])
        elif q==218:regs['topwff']=C(0,regs['topwff'],1)
        elif q in [156,157,159]:regs['topwff']=add_small(regs['topwff'],{156:4,157:3,159:2}[q])
        elif q in [175,176]:
            name='param1' if q==175 else 'param2'
            value=inputs.pop(0);regs[name]=plus(regs[name],value);events.append([q,name,value])
            regs['prooflist']=('tail',regs['prooflist'])
        elif type(q) is int:
            a,b=sequences[q]
            if isinstance(a,str) and a.endswith('.decnz') and b=='_continue.1':
                name=a.split('.')[1];assert name in ['axiomcode','param1','param2']
                regs[name]=0
            else:run(a);run(b)
        else:
            phase,name,op=q.split('.');assert phase=='3' and op=='inc' and name=='topwff'
            regs[name]=add_small(regs[name],1)
    run(225)
    a=plus(U,D);b=plus(H0,Y);c=C0
    I=lambda x,y:C(0,x,y)
    A=lambda x,y:C(3,x,y)
    E=A
    H=lambda x,y:C(4,x,y)
    expected_rows=[
      I(I(I(c,U),a),I(I(a,c),I(b,c))),
      I(E(A(a,b),b),E(A(A(2,a),b),0)),
      I(E(a,b),E(A(c,a),A(c,b))),
      I(E(a,c),E(A(c,b),A(a,b))),
      E(A(H(b,b),a),b),
      E(A(A(A(0,c),a),b),A(A(c,H(b,b)),A(a,b))),
      I(E(a,b),I(E(a,c),E(c,b))),
      I(I(E(A(a,b),b),1),E(A(A(2,a),b),1)),
      I(E(A(2,A(1,a)),A(2,A(1,b))),E(a,b)),
      I(E(A(a,H(a,b)),A(b,H(a,b))),E(a,b))]
    assert stack==[tail,oldtop]+expected_rows[:-1]
    assert regs['topwff']==expected_rows[-1]
    assert not inputs and len(events)==2
    assert regs['nextproof']==counter and regs['prooflist']==('tail',('tail',stream))
    assert regs['wffstack']==tail # The abstract list above alone owns stack updates.
    assert all(regs[k]==0 for k in ['axiomcode','param1','param2','scratch1','scratch2'])
    report={'passed':True,'sequence_dag_sha256':sha256(raw).hexdigest(),
       'source_path':str(source_path.relative_to(ROOT)),'source_sha256':sha256(source_path.read_bytes()).hexdigest(),
       'independently_expanded_primitive_sites':len(expanded),'literal_helper_definitions_checked':len(expected),
       'symbolically_emitted_axioms':10,'read_events':events,'goal_code':5,
       'universal_scope':'Symbolic AX correctness for arbitrary natural parameters follows from the reviewed loop invariants and matching literal helper bodies. The proof covers primitive-register semantics, not binary-tape execution.',
       'source_helper_proof':'target211_correctness/source/SOURCE_REVIEW.md'}
    (HERE/'source_contracts_receipt.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:report[k] for k in ['passed','independently_expanded_primitive_sites','literal_helper_definitions_checked','symbolically_emitted_axioms','goal_code']}))

if __name__=='__main__':main()
