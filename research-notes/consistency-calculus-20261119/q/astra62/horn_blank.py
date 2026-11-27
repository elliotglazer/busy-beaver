"""Serialize and test the complete QIL1 blank driver; never launch the unbounded run."""
from collections import defaultdict
from horn_qil import *
from horn_translate import compile_rows

def reference(desc,fuel):
    d=desc; width=1
    while d&1:
        width+=1
        d>>=1
    table=d>>1
    qstate=0; head=0; cells=set(); out=1
    for _ in range(fuel):
        b=int(head in cells)
        op=table>>((2*qstate+b)*(5+width))
        if not (op&1):return out
        if op&2:cells.add(head)
        else:cells.discard(head)
        head+=1 if op&4 else -1
        tag=(op>>3)&3
        if tag in (1,2):out=2*out+(tag-1)
        qstate=(op>>5)&((1<<width)-1)
    return 0

def descriptor(width,states):
    table=0
    for (qstate,read),(write,right,emit_bit,nextstate) in states.items():
        emit=0 if emit_bit is None else 1+emit_bit
        op=1+(write<<1)+(right<<2)+(emit<<3)+(nextstate<<5)
        table|=op<<((2*qstate+read)*(5+width))
    return (table<<width)+(1<<(width-1))-1

def main():
    grammar=[]
    for _,con,prem in RULES:
        names={}
        grammar.append([nested(a,names) for a in (con,*prem)])
    names=('horn_total','horn_generator','horn_blank')
    parts=[parse_program((HERE/(name+'.qil')).read_text()) for name in names]
    forms=sum(parts,[])+[['data','goal',nested(Th(F))],['data','rules',grammar]]
    payload,meta=serialize(forms)
    (HERE/'horn-blank.qilb').write_bytes(payload)
    rt=Program(deserialize(payload,meta['serialized_bits']))
    # Most randomly short raw code words should reject; none invokes VM Reject.
    fail_inputs=0
    for p in range(512):
        val,_=rt.run('verify',[p,1],limit=10000)
        assert val==0
        fail_inputs+=1
    fixture=[[7,q.EQ_AXIOMS[0],[0]]]
    code=cert_word(compile_rows(fixture))
    assert rt.run('verify',[code,0],limit=100000)[0]==1
    assert rt.run('verify',[code,1],limit=100000)[0]==0
    counts=defaultdict(int)
    tests=[(d,8) for d in range(256)]
    # A literal finite blank program writes, reverses, reads previously written 1,
    # and emits bits before transitioning into a disabled halt row.
    st={(0,0):(1,1,1,1),(1,0):(0,0,0,2),(2,1):(0,0,1,3)}
    targeted=descriptor(2,st)
    tests.extend((targeted,t) for t in range(6))
    for output in (2,3,6,13,27):
        bits=bin(output)[3:]; width=max(1,len(bits).bit_length())
        states={(j,b):(0,1,int(ch),j+1) for j,ch in enumerate(bits) for b in (0,1)}
        d=descriptor(width,states); tests.append((d,len(bits)+1))
        assert reference(d,len(bits)+1)==output
    for d,budget in tests:
        x,stats=rt.run('generate',[d,budget],limit=200000)
        assert x==reference(d,budget)
        counts[x]+=1
    # Explicit finite phase prefixes only; the complete blank function is not run.
    phase_trace=[]
    for m in (2,4,8,16,32):
        emitted=[]; accepted=[]
        for d in range(m):
            o,_=rt.run('generate',[d,m],limit=200000)
            if o:emitted.append((d,o))
            if rt.run('verify',[o,1],limit=100000)[0]:accepted.append(d)
        phase_trace.append(dict(m=m,completed=len(emitted),acceptances=accepted))
    result=dict(encoded_program_bits=meta['serialized_bits'],bytes=len(payload),
          sha256=hashlib.sha256(payload).hexdigest(),functions=sum(map(len,parts)),
          clauses=len(grammar),malformed_words_checked=fail_inputs,generator_checks=len(tests),
          known_generator_outputs=sorted(counts),targeted_readback_output=reference(targeted,4),
          finite_phase_trace=phase_trace,unbounded_blank_executed=False,
          full_B_equivalence=False,conditional_feasible_extractor_universality='paper only',
          binary_TM_state_count=None)
    (HERE/'horn-blank-receipt.json').write_text(json.dumps(result,indent=2))
    print(json.dumps(result))
if __name__=='__main__':main()
