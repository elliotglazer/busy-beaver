"""Find and check a quotient of the frozen bit-stack program at its own VM level."""
from collections import deque
from pathlib import Path
import hashlib, json
HERE = Path(__file__).resolve().parent
FROZEN = HERE.parent/'q105611-b-sh-20261127'/'q218-baseline-20261127'

def main():
    raw=(FROZEN/'q_verifier_vm.json').read_bytes()
    assert hashlib.sha256(raw).hexdigest()=='617dc657237ebaaa2368e2c8b06765ee397d62736acb000c18f5d765e7440940'
    vm=json.loads(raw)
    program=vm['program']; n=len(program)
    def targets(i):
        r=program[i]
        return r[3:] if r[0]=='push' else r[2:]
    reached={vm['start']}; todo=deque(reached)
    while todo:
        for d in targets(todo.popleft()):
            if d!='HALT' and d not in reached:
                reached.add(d);todo.append(d)
    order=sorted(reached)
    eq={i:0 for i in order};eq['HALT']=-1
    for roundno in range(n+1):
        sig={};nxt={'HALT':-1}
        for i in order:
            r=program[i]; prefix=tuple(r[:3] if r[0]=='push' else r[:2])
            k=prefix+tuple(eq[d] for d in targets(i))
            nxt[i]=sig.setdefault(k,len(sig))
        if all(nxt[i]==eq[i] for i in order):break
        eq=nxt
    else:raise AssertionError('partition failed to stabilize')
    cls=len(sig);program2=[None]*cls
    for i in order:
        r=program[i]
        row=r[:3] if r[0]=='push' else r[:2]
        row+=[('HALT' if d=='HALT' else eq[d]) for d in targets(i)]
        z=eq[i]
        if program2[z] is not None: assert program2[z]==row
        program2[z]=row
    assert all(program2)
    reduced={**vm,'program':program2}
    for k in ('start','phase','reject','trampoline','trampolinePop'):
        reduced[k]=eq[vm[k]]
    # Source-label dictionaries are diagnostics. Only retain reachable labels.
    reduced['sourceLabels']={k:eq[v] for k,v in vm['sourceLabels'].items() if v in reached}
    for path,obj in [('q_reduced_vm.json',reduced),('q_vm_quotient_map.json',[eq.get(i,-2) for i in range(n)])]:
        data=(json.dumps(obj,separators=(',',':'))+'\n').encode()
        dest=HERE/path
        if dest.exists() and dest.read_bytes()!=data: raise AssertionError(dest)
        if not dest.exists(): dest.write_bytes(data)
    print(json.dumps({'original':n,'reachable':len(order),'quotient':cls,'rounds':roundno,'phase':reduced['phase'],'start':reduced['start'],'stack_count':vm['stacks']}))
if __name__=='__main__':main()
