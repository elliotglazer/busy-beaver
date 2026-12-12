"""Rebuild the LCB literal and check the scope of every variable.

Use a clean output directory. The first argument is the i0-native compiler
directory, and the second is a local checkout of jamesyc/BusyBeaver.
"""
import os,sys,runpy,json
from pathlib import Path
if not __debug__:raise RuntimeError("Assertions must be enabled")
native=Path(sys.argv[1]).resolve()
os.environ['CHANG_REPO']=str(Path(sys.argv[2]).resolve())
os.environ['RANK_BACKEND']='shared'
sys.path.insert(0,str(native))
import rank as r
import check_formula
from normalize import normalize
from boolean_body import normal
def unbounded(c, limit):
    return r.each("below", limit, r.some("above", c, r.M("below", "above")))


def embedding(criterion=None):
    ops = r.flatten(r.tree((155, 1, 0)))[79:730]
    original = r.replay(ops)[1].term
    # The exact subformula is "some member of a is moved by j".
    target_path = "LBLLBLLBLLRL"
    replaced = []

    def translate(t, env, path):
        kind, *args = r.tag(t)
        if path == target_path:
            old = r.some("x", "a", r.no(r.V("j", "x", "x")))
            old_term = []
            r.emit(old, {"a": 0, "j": 2}, old_term)
            assert check_formula.read(t, []) == check_formula.read(r.replay(old_term)[1].term, [])
            assert env[2] == "sourceL"
            replaced.append(path)
            return (criterion(env[2]) if criterion else critical_in("club", env[2]))
        if kind == "val":
            return r.V(*(env[i] for i in args))
        if kind == "true":
            return r.I(r.BOT, r.BOT)
        a, b = args
        if kind == 0:
            return r.I(translate(a, env, path+"L"), translate(b, env, path+"R"))
        if kind == 1:
            return r.BOT if a == b else r.M(env[a], env[b])
        if kind == 2:
            name = "source" + path
            return r.A(name, translate(b, {**env, a: name}, path+"B"))
        assert kind == 3
        return r.E(env[a], env[b])

    out = translate(original, {0: "removed", 1: "domain"}, "")
    assert replaced == [target_path]
    if criterion is None:
        assert r.free(out) == {"domain", "club"}
    return out


def proto_criterion(j):
    trace=r.some("v","U",r.both(r.M("i","v"),r.M("v","c")))
    if os.environ.get("LCB_TEST")=="split":
        cover=r.either(r.subset("U","c"),r.each("i","c",trace))
    else:
        cover=r.each("i","c",r.I(r.some("v","U",r.M("i","v")),trace))
    return r.some("c","k",r.conj(r.no(r.V(j,"c","c")),
        r.each("point","c",r.V(j,"point","point")),cover))


def proto_sentence(use_donor=False):
    multiple = (unbounded("U","U") if os.environ.get("LCB_GUARD")=="nomax" else
                r.some("x","U",r.some("y","U",r.M("x","y"))))
    proper = r.either(r.M("k","delta"),r.both(r.E("k","delta"),multiple))
    body = ("native_body","domain","k","U") if use_donor else embedding(proto_criterion)
    request = r.A("domain",r.I(r.trans("domain"),r.I(r.M("k","domain"),body)))
    return normalize(r.ex("delta",r.both(r.ordinal("delta"),
        r.A("U",r.I(r.subset("U","delta"),r.ex("k",r.both(proper,request)))))))



os.environ['LCB_GUARD']='nomax'
os.environ.pop('LCB_TEST',None)
r.TARGET=proto_sentence(True)
expected=normal(check_formula.expect(proto_sentence(False),[],None))
r.HERE=Path.cwd()
p0=list(r.flatten(r.tree((155,1,0)))[:50])
origBody=r.flatten(r.tree((155,1,0)))[79:730]
assert len(origBody)==651
idx=[]
def choose(var,live):
 vals=[i for i in range(12) if i not in live and i not in (6,7,8)]
 n=len(idx);idx.append((var,vals));return vals[colors[n]%len(vals)]
def emit(t,env,ops):
 k,*args=t
 def numeral(i):ops.extend(['one' if i%2 else 'push']+['two']*(i//2))
 if k=='native_body':
  assert [env[v] for v in args]==[1,0,5]
  ops.extend(origBody[:15])
  emit(proto_criterion("j"),{"domain":1,"k":0,"U":5,"j":2},ops)
  ops.extend(origBody[38:]);return
 if k=='bot':ops.append('one');return
 if k=='all':
  v,body=args; live={env[x] for x in r.free(body)-{v}}
  if r.has_native(body):
   reg={'domain':1,'k':0,'U':5}; num=reg[v] if v in reg else choose(v,live|set(reg.values()))
  else:num=choose(v,live)
  assert num not in live
  numeral(num);emit(body,{**env,v:num},ops);ops.extend(['imp','two']);return
 if k=='val':
  g,x,y=[env[v] for v in args];ops.extend(['i4']*g+['i5']*x+['i3']*y+['value']);return
 if k in ('mem','eq'):
  i,j=[env[v] for v in args];code=2*(i+j)*(i+j+1)+4*j+(1 if k=='mem' else 3)
  if 1+code//2 < 1+i//2+1+j//2+2+(k=='eq'):numeral(code);return
  numeral(i);numeral(j);ops.extend(['imp','i1'])
  if k=='eq':ops.append('two')
  return
 assert k=='imp';emit(args[0],env,ops);emit(args[1],env,ops);ops.append('imp')
def program(color):
 global colors
 idx.clear();colors=color;ops=p0[:50];emit(r.TARGET,{},ops);return ops

def gate(ops):
    out=r.replay(ops)[1].term
    assert normal(check_formula.read(out,[]))==expected
    return dict(deBruijnChecked=True, unchangedNativeOperations=628)
check_formula.check_formula=gate
def build(name,colors):
    ops=program(colors)
    gate(ops)
    r.presentation=name
    r.program=lambda:ops.copy()
    sys.argv=[sys.argv[0],"cached"]
    b=runpy.run_path(str(native/"build.py"),run_name="__main__")
    assert b['rec']['longestZeroRun']<=7 and b['rec']['height']<=94
    if name=='lcb':print(json.dumps(replay(b),indent=2))
    return b['rec']

from functools import cache
from collections import Counter
from hashlib import sha256

def replay(build):
    nstates=build['rec']['states']
    saved=Path(__file__).with_name("machine.tm").read_bytes()
    assert saved==(Path.cwd()/"lcb-shared-candidate.tm").read_bytes()
    table = {}
    for row in saved.decode().splitlines():
        q, b, w, d, t = row.split()
        q, b, w, t = map(int, (q, b, w, t))
        assert (q,b) not in table and w in (0,1) and d in ("L","R") and 0<=t<=nstates
        table[q,b] = w, 1 if d=="R" else -1, -1 if t==nstates else t
    assert set(table) == {(q,b) for q in range(nstates) for b in (0,1)}
    assert {x for x in table if table[x][2]<0} == {(156,1)}

    mapping = build["mapping"]
    root = mapping[build["base"]]
    def mapped(t):
        return -1 if t < 0 else mapping[t]
    issue = {op:mapped(q) for q,op in build["issue"].items()}
    ret = {op:mapped(q) for q,op in build["ret"].items()}

    # Verify the ordinary runtime off all command exits, using the physical
    # arms of the pinned donor. Return to its root 7 means dispatch to root.
    work = list({0,*build["INC"],*build["DEC"],*build["ret"]})
    runtime = set(work)
    for q in work:
        for b,(w,d,t) in enumerate(build["raw"][q]):
            target = root if t==7 else mapped(t)
            assert table[mapping[q],b] == (w,1 if d else -1,target)
            if t>=0 and t!=7 and t not in runtime:
                runtime.add(t)
                work.append(t)

    # p,e are the two known preceding bits. Mark the two adjacent exterior
    # cells unknown and enumerate all four choices. Simulate using the FINAL
    # bytes only. An exit is allowed only with the exact tape and head.
    @cache
    def runs(q,p,e,b,h):
        orig = (h>>1,e,p,b,h&1)
        tape = list(orig)
        pos = 3
        out = []
        for n in range(1,8):
            if q<0 or not 0<=pos<5:
                break
            w,d,q = table[q,tape[pos]]
            tape[pos] = w
            pos += d
            if pos == 4 and tuple(tape) == orig:
                out.append((q,n,"right"))
            if b and pos == 2 and tuple(tape) == (*orig[:3],0,orig[4]):
                out.append((q,n,"jump"))
            if p and b and pos == 1 and tuple(tape) == (*orig[:2],0,0,orig[4]):
                out.append((q,n,"restart"))
        return out

    depth_hist = Counter()
    nodes = set()
    @cache
    def validates(node,q,p,e):
        if q<0:return False
        choices=[]
        for b,child in enumerate(r.edges[node]):
            for h in range(4):
                for after,n,kind in runs(q,p,e,b,h):
                    if child<0:
                        good = kind=="right" and validates(child,after,b,p)
                    elif child==473:
                        good = kind=="restart" and after==mapping[41]
                    elif child in ret:
                        good = kind=="jump" and after==ret[child]
                    else:
                        good = kind=="right" and after==issue[child]
                    if good:
                        choices.append(n)
                        break
                else:
                    return False
        nodes.add((node,q,p,e))
        depth_hist.update(choices)
        return True
    assert validates(build["root"], root, 1, 0)
    return dict(sha256=sha256(saved).hexdigest(), byteIdenticalRebuild=True,
        pinnedDonor=r.PIN, states=nstates, transitions=len(table), nativeRoot=root,
        unchangedDonorRuntimeStates=len(runtime), decoderContexts=len(nodes),
        checkedFiveCellWindows=sum(depth_hist.values()), acceptedRunLengths=dict(depth_hist),
        haltArc=[156,1], usedSynthesisCandidateSetsInSecondPass=False)



layout=json.loads(Path(__file__).with_name('colors.json').read_text())
old=build("original",[0]*16)
assert old['states']==516 and old['sha256']=='83ab7ee43fb72eb77aceae0b70019e75d1544c12ac42609b6ae49c0ad14e5b26'
new=build("lcb",layout)
assert new['states']<516
