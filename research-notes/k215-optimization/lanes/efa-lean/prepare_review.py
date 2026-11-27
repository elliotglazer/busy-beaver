from pathlib import Path
import hashlib,json
H=Path(__file__).resolve().parent;L=H.parent;N=L/'efa-runtime/efa-next';B=L.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
accepted=B/'review/efa303-accepted.json';r=json.loads(accepted.read_text())
source=N/'efa303-identity25/machine.native.tm';assert sha(source)==r['native_sha256']
T={}
for line in source.read_text().splitlines():
 if not line or line.startswith('#'):continue
 q,read,w,d,n=line.split();T[int(q),int(read)]=(w=='1',d=='R',int(n))
qs=sorted({q for q,b in T});assert len(qs)==303 and len(T)==606 and 254 not in qs and 74 in qs
boolstr=lambda b:'true'if b else'false'
def branch(keys,level=1):
 p='  '*level
 if len(keys)==1:
  q=keys[0];v=lambda b:'some ('+', '.join([boolstr(T[q,b][0]),boolstr(T[q,b][1]),str(T[q,b][2])])+')'
  return f'{p}if q = {q} then\n{p}  if read then {v(1)} else {v(0)}\n{p}else none'
 k=len(keys)//2
 return f'{p}if q < {keys[k]} then\n'+branch(keys[:k],level+1)+f'\n{p}else\n'+branch(keys[k:],level+1)
native_T=dict(T)
native_source=source
dense=N/'efa303-identity25/machine.tm';assert sha(dense)==r['dense_sha256']
T={}
for line in dense.read_text().splitlines():
 q,read,w,d,n=line.split();T[int(q),int(read)]=(w=='1',d=='R',int(n))
assert set(T)=={(q,b)for q in range(303)for b in(0,1)}
labels=[74]+[q for q in qs if q!=74]+[254]
assert len(labels)==304 and len(set(labels))==304
for(q,b),(w,d,n)in T.items():assert native_T[labels[q],b]==(w,d,labels[n])
seen={0};todo=[0]
while todo:
 q=todo.pop()
 for b in(0,1):
  n=T[q,b][2]
  if n<303 and n not in seen:seen.add(n);todo.append(n)
assert len(seen)==303
qs=list(range(303))
header='''module
public import M6.Zip
public import M6.Source.Cantor

@[expose] public section

namespace EFA303
open M6.Zip

'''
machine='def machine : TMN := fun q read =>\n'+branch(qs)+'\n\ndef blank : Conf := ⟨0, [], []⟩\n\n'
machine+='def workingLabels : List Nat := List.range 303\n\n'
T=native_T;machine+='namespace Native\n\ndef machine : TMN := fun q read =>\n'+branch(sorted({q for q,b in T}))+'\n\ndef blank : Conf := ⟨74, [], []⟩\n\n'
machine+='def label (q : Fin 304) : Nat :=\n  match q.val with\n'+''.join(f'  | {q} => {n}\n'for q,n in enumerate(labels[:-1]))+'  | _ => 254\n\nend Native\n\n'
T={(q,b):(w,d,labels.index(n))for(qn,b),(w,d,n)in native_T.items()for q in[labels.index(qn)]}
calc='''namespace Calculus
open M6.Source.Cantor

def comp (a b : Nat) : Nat := 4 * pair a b
def pairCode (a b : Nat) : Nat := 4 * pair a b + 3
def sumCode (a b : Nat) : Nat := 4 * pair a b + 2
def imp (a b : Nat) : Nat := 4 * pair a b
def eqCode (a b : Nat) : Nat := 4 * pair a b + 3

'''
adapter=N/'identity25-adapters.json';axes=json.loads(adapter.read_text())['new_schemas'];order=[10,0,1,2,3,4,6,7,8,9,11,12,13,14,15,16,17,18,19]
def expr(t):
 if isinstance(t,str):return t
 return '('+{'C':'comp','P':'pairCode','BR':'sumCode','I':'imp','E':'eqCode'}[t[0]]+' '+expr(t[1])+' '+expr(t[2])+')'
calc+='def axioms (a b c : Nat) : List Nat :=\n  [ '+',\n    '.join(expr(axes[i])for i in order)+' ]\n\n'
calc+='''inductive Derivation : Nat → Type where
  | zero : Derivation 0
  | dummy : Derivation 2
  | axiom (a b c : Nat) {f : Nat} : f ∈ axioms a b c → Derivation f
  | bridge : Derivation (imp (eqCode 0 (comp 1 0)) 1)
  | mp {a b : Nat} : Derivation a → Derivation (imp a b) → Derivation b

end Calculus
end EFA303

namespace EFA1

inductive Term where
  | zero
  | var (index : Nat)
  | succ (t : Term)
  | add (a b : Term)
  | mul (a b : Term)
  | pow (a b : Term)
  deriving DecidableEq, Repr

inductive Formula where
  | falsum
  | eq (a b : Term)
  | lt (a b : Term)
  | imp (a b : Formula)
  | all (index : Nat) (body : Formula)
  deriving DecidableEq, Repr

def termVars : Term → List Nat
  | .zero => []
  | .var i => [i]
  | .succ t => termVars t
  | .add a b | .mul a b | .pow a b => termVars a ++ termVars b

def freeVars : Formula → List Nat
  | .falsum => []
  | .eq a b | .lt a b => termVars a ++ termVars b
  | .imp a b => freeVars a ++ freeVars b
  | .all i a => (freeVars a).filter (fun j => j != i)

def substTerm (t : Term) (x : Nat) (u : Term) : Term :=
  match t with
  | .zero => .zero
  | .var i => if i = x then u else .var i
  | .succ a => .succ (substTerm a x u)
  | .add a b => .add (substTerm a x u) (substTerm b x u)
  | .mul a b => .mul (substTerm a x u) (substTerm b x u)
  | .pow a b => .pow (substTerm a x u) (substTerm b x u)

def hasNat (i : Nat) : List Nat → Bool
  | [] => false
  | j :: js => i == j || hasNat i js

def subst? (f : Formula) (x : Nat) (u : Term) : Option Formula :=
  match f with
  | .falsum => some .falsum
  | .eq a b => some (.eq (substTerm a x u) (substTerm b x u))
  | .lt a b => some (.lt (substTerm a x u) (substTerm b x u))
  | .imp a b => do return .imp (← subst? a x u) (← subst? b x u)
  | .all i a =>
      if i == x || !(hasNat x (freeVars a)) then some (.all i a)
      else if hasNat i (termVars u) then none
      else do return .all i (← subst? a x u)

inductive Bounded : Formula → Prop where
  | falsum : Bounded .falsum
  | eq (a b : Term) : Bounded (.eq a b)
  | lt (a b : Term) : Bounded (.lt a b)
  | imp {a b : Formula} : Bounded a → Bounded b → Bounded (.imp a b)
  | all (i : Nat) (t : Term) {a : Formula} :
      i ∉ termVars t → Bounded a → Bounded (.all i (.imp (.lt (.var i) t) a))

def neg (a : Formula) : Formula := .imp a .falsum
def conj (a b : Formula) : Formula := neg (.imp a (neg b))
def iffFormula (a b : Formula) : Formula := conj (.imp a b) (.imp b a)
def existsFormula (i : Nat) (a : Formula) : Formula := neg (.all i (neg a))

def arithmeticAxioms : List Formula :=
  let x := Term.var 0
  let y := Term.var 1
  let z := Term.var 2
  [ neg (.eq (.succ x) .zero),
    .imp (.eq (.succ x) (.succ y)) (.eq x y),
    .eq (.add x .zero) x,
    .eq (.add x (.succ y)) (.succ (.add x y)),
    .eq (.mul x .zero) .zero,
    .eq (.mul x (.succ y)) (.add (.mul x y) x),
    .eq (.pow x .zero) (.succ .zero),
    .eq (.pow x (.succ y)) (.mul (.pow x y) x),
    iffFormula (.lt x y) (existsFormula 2 (.eq (.add x (.succ z)) y)) ]

inductive Derivation : Formula → Type where
  | arithmetic {a : Formula} : a ∈ arithmeticAxioms → Derivation a
  | inductionSchema (i : Nat) (a base step : Formula) :
      Bounded a →
      subst? a i .zero = some base →
      subst? a i (.succ (.var i)) = some step →
      Derivation (.imp base (.imp (.all i (.imp a step)) (.all i a)))
  | k (a b : Formula) : Derivation (.imp a (.imp b a))
  | s (a b c : Formula) :
      Derivation (.imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c)))
  | dne (a : Formula) : Derivation (.imp (neg (neg a)) a)
  | instantiate (i : Nat) (a result : Formula) (t : Term) :
      subst? a i t = some result → Derivation (.imp (.all i a) result)
  | exportImp (i : Nat) (a b : Formula) :
      i ∉ freeVars a → Derivation (.imp (.all i (.imp a b)) (.imp a (.all i b)))
  | reflexive (t : Term) : Derivation (.eq t t)
  | leibniz (i : Nat) (a leftInstance rightInstance : Formula) (t u : Term) :
      subst? a i t = some leftInstance → subst? a i u = some rightInstance →
      Derivation (.imp (.eq t u) (.imp leftInstance rightInstance))
  | mp {a b : Formula} : Derivation a → Derivation (.imp a b) → Derivation b
  | generalize (i : Nat) {a : Formula} : Derivation a → Derivation (.all i a)

end EFA1
'''
text=header+machine+calc
(H/'DeclarationDefinitions.txt').write_text(text,encoding='utf-8')
checks='''
#check (M6.Zip.Halts EFA303.machine EFA303.blank ↔ Nonempty (EFA303.Calculus.Derivation 1))
#check (M6.Zip.Halts EFA303.machine EFA303.blank ↔ Nonempty (EFA1.Derivation EFA1.Formula.falsum))
#check ((¬ M6.Zip.Halts EFA303.machine EFA303.blank) ↔ ¬ Nonempty (EFA1.Derivation EFA1.Formula.falsum))
'''
(H/'TransientElaborationInput.txt').write_text(text+checks,encoding='utf-8')
(H/'EndpointDeclarations.txt').write_text('''These exact theorem types require author approval after elaboration and independent source review.
No theorem body is supplied, no target is frozen, and no proof progress is claimed.

namespace EFA303

theorem halts_iff_calculus :
    M6.Zip.Halts machine blank ↔ Nonempty (Calculus.Derivation 1)

theorem halts_iff_efa_refutation :
    M6.Zip.Halts machine blank ↔ Nonempty (EFA1.Derivation EFA1.Formula.falsum)

theorem nonhalting_iff_efa_consistency :
    (¬ M6.Zip.Halts machine blank) ↔ ¬ Nonempty (EFA1.Derivation EFA1.Formula.falsum)

end EFA303
''',encoding='utf-8')
manifest={'status':'PRE_APPROVAL_EXACT_DEFINITION_TEXT_NOT_COMPILED','accepted_candidate':str(accepted),'accepted_sha256':sha(accepted),'native_table_sha256':sha(source),'source_sha256':r['source_sha256'],'definition_text_sha256':sha(H/'DeclarationDefinitions.txt'),'transient_input_sha256':sha(H/'TransientElaborationInput.txt'),'endpoint_text_sha256':sha(H/'EndpointDeclarations.txt'),'schema_adapter_sha256':sha(adapter),'efa1_manifest_sha256':sha(L/'efa-machine/theory-efa1.json'),'efa1_checker_sha256':sha(L/'efa-machine/efa_search.py'),'working_states':len(qs),'transition_rows':len(T),'dense_table_sha256':sha(dense),'exact_dense_native_row_checks':606,'dense_reachable_working_states':len(seen),'draft_anchors':0,'unregistered_sorries':0,'draft_import_violations':0,'sealed_this_turn':0,'notes':'Text is awaiting transient remote elaboration and independent source review. No .lean candidate or frozen declaration has been created.'}
(H/'preparation.json').write_text(json.dumps(manifest,indent=2)+'\n');print(json.dumps(manifest,indent=2))
