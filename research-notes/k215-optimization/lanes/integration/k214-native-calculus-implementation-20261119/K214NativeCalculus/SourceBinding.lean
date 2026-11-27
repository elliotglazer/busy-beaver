module
public import K214NativeCalculus.Adapter
public import Champion.K214.Semantic.NumericEmitter

/-!
Definitional source bindings and actual finite-proof consumers for the accepted
NumericSeed/NumericEmitter expressions. This file asserts no equivalence with
K214.Prov, BProv, a named theorem predicate, or a machine execution relation.
-/

@[expose] public section
namespace K214.CalculusAdapter.SourceBinding
set_option autoImplicit false

open PA196.Logic (wim wel wal weq wn wex eqVac memVac)

theorem membership_orientation (x y : Nat) :
    CalculusAdapter.mem x y = wel y x := rfl

theorem subset_code_eq (a b c : Nat) :
    CalculusAdapter.subsetCode a b c = Numeric.subCode a b c := rfl

theorem request_code_eq (b c p : Nat) :
    CalculusAdapter.requestCode b c p = Numeric.requestCode b c p := rfl

theorem response_code_eq (a b c p : Nat) :
    CalculusAdapter.responseCode a b c p = Numeric.responseCode a b c p := rfl

theorem closure_code_eq (a b c p : Nat) :
    CalculusAdapter.closureCode a b c p = Numeric.closureCode a b c p := rfl

theorem core_code_eq (a b c p : Nat) :
    CalculusAdapter.coreCode a b c p = Numeric.coreCode a b c p := rfl

theorem native_gate_eq (a b c : Nat) :
    CalculusAdapter.nativeGate a b c = Numeric.gateCode a b c := rfl

/-- Only membership vacuity is reversed; the whole core retains a,b,c,c. -/
theorem canonical_gate_eq (a b c : Nat) :
    CalculusAdapter.canonicalGate a b c =
      wn (wim (eqVac a b c) (wim (memVac b a c) (Numeric.coreCode a b c c))) := rfl

theorem native_head5_eq (D H : Nat) :
    CalculusAdapter.nativeHead5 D H = Numeric.nativeHead5 D H := rfl

theorem native_head5_literal (D H : Nat) :
    CalculusAdapter.nativeHead5 D H = wex H (weq H D) := rfl

theorem native_heads_eq (D H A d h : Nat) :
    CalculusAdapter.nativeHeadStack D H A d h = Numeric.nativeHeads D H A d h := rfl

theorem gate_value_eq (a b c : Nat) :
    CalculusAdapter.gateValue a b c = Numeric.gateValue a b c := rfl

/-- The exact emitter stack receives actual native proofs at its literal numbers. -/
def actualNativeHeadPacket (D H A d h : Nat) (hdom : d ≤ D) (hh : NativeProof h) :
    Proofs NativeProof (Numeric.nativeHeads D H A d h) :=
  nativeHeadPacket D H A d h hdom hh

/-- The same emitter numbers also receive the converted canonical proofs. -/
def actualCanonicalHeadPacket (D H A d h : Nat) (hdom : d ≤ D) (hh : NativeProof h) :
    Proofs CanonicalProof (Numeric.nativeHeads D H A d h) :=
  canonicalHeadPacket D H A d h hdom hh

/-- Both actual gate branches have a closed proof, with zero derived in the bad branch. -/
def actualNativeGateValue (a b c : Nat) : NativeProof (Numeric.gateValue a b c) :=
  nativeGateValue a b c

def actualCanonicalGateValue (a b c : Nat) : CanonicalProof (Numeric.gateValue a b c) :=
  canonicalGateValue a b c

end K214.CalculusAdapter.SourceBinding
