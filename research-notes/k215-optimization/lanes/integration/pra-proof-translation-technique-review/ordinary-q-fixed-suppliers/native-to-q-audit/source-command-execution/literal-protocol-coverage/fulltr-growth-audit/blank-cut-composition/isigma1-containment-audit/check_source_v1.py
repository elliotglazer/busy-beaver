from pathlib import Path
import hashlib,json,time
ROOT=Path(__file__).resolve()
while not (ROOT/'AGENTS.md').exists(): ROOT=ROOT.parent
LANE=Path(__file__).resolve().parent
START=time.perf_counter()
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
pins=json.loads((LANE/'source-pins-v1.json').read_text(encoding='utf-8'))
for s in pins['sources']:
    assert sha(ROOT/s['path'])==s['sha256'],s['path']
proof=LANE/'isigma1-containment-proof-v1.txt'
assert sha(proof)=='fc2afa9abc8d502ed6de25865a88b92c63492c9c6fc4e326dc341f8fe9022c4f'
paths={Path(s['path']).name:s['path'] for s in pins['sources']}
def read(s): return (ROOT/s).read_text(encoding='utf-8-sig')
omega=read(paths['_OmegaProbe.lean'])
schema=read(paths['Schemata.lean'])
exp=read(paths['Exp.lean'])
log=read([s['path'] for s in pins['sources'] if s['path'].endswith('__Log.lean')][0])
manifest=json.loads(read('targets/manifest.json'))
assert manifest['approved_meaning_inputs'][paths['_OmegaProbe.lean']]==sha(ROOT/paths['_OmegaProbe.lean'])
def frozen_ok(t):
    return '“∀ x, ∃ l, ∃ y, !logDef l x ∧ !exponentialDef (l * l) y”' in t and '(RobinsonQ ∪' in t and 'PrenexHierarchy 𝚺 0' in t and '{omegaOneSentence}' in t
def exp_ok(t):
    sec=t[t.index('section ISigma1'):]
    return all(a in sec for a in ['lemma range_exists (x : V) : ∃ y, Exponential x y','ISigma1.sigma1_succ_induction','case zero => exact ⟨1, by simp⟩','exact ⟨2 * y, IH.succ⟩','lemma range_exists_unique'])
def log_ok(t):
    pre=t[:t.index('section ISigma1')]
    return all(a in pre for a in ['lemma log_exists_unique (y : V)','lemma log_graph','logDef : 𝚺ᴬ₀.Semisentence 2','(y = 0 → x = 0)','!exponentialDef x y\'','length_eq_binaryLength','if 0 < a then log a + 1 else 0','lemma Exponential.length_eq'])
assert frozen_ok(omega) and exp_ok(exp) and log_ok(log)
assert '𝗣𝗔⁻ ∪ InductionScheme ℒₒᵣ (ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s)' in schema
assert 'ψ = .univCl (succInd φ)' in schema
controls=[]
def reject(name,checker,text):
    assert not checker(text),name
    controls.append(name)
reject('swapped log arguments',frozen_ok,omega.replace('!logDef l x','!logDef x l'))
reject('wrong Omega exponent',frozen_ok,omega.replace('(l * l)','(x * x)'))
reject('wrong frozen induction level',frozen_ok,omega.replace('PrenexHierarchy 𝚺 0','PrenexHierarchy 𝚺 1'))
reject('missing Omega axiom',frozen_ok,omega.replace('{omegaOneSentence}','{}'))
reject('wrong Exp induction class',exp_ok,exp.replace('ISigma1.sigma1_succ_induction','ISigma0.sigma0_succ_induction'))
reject('wrong Exp successor',exp_ok,exp.replace('exact ⟨2 * y, IH.succ⟩','exact ⟨y + 1, IH.succ⟩'))
reject('wrong Exp zero',exp_ok,exp.replace('case zero => exact ⟨1, by simp⟩','case zero => exact ⟨0, by simp⟩'))
reject('wrong log zero',log_ok,log.replace('(y = 0 → x = 0)','(y = 0 → x = 1)'))
reject('length identified with log',log_ok,log.replace('if 0 < a then log a + 1 else 0','log a'))
reject('wrong literal Exp graph argument',log_ok,log.replace("!exponentialDef x y'","!exponentialDef y' x"))
for p in LANE.iterdir():
    if p.is_file(): assert p.stat().st_size<3*1024*1024
result={'verdict':'PASS source-pin and anchor checks only; mathematical proof requires independent review','source_files':len(pins['sources']),'negative_controls':controls,'elapsed_seconds':time.perf_counter()-START,'proof_sha256':sha(proof),'builds':0,'machine_steps_executed':0,'proof_replays':0,'scope':'Exact theory definitions, source sections and literal graph anchors; no theorem prover or truth evaluator.'}
(LANE/'source-check-receipt-v1.json').write_text(json.dumps(result,indent=2),encoding='utf-8')
print(json.dumps(result,indent=2))
