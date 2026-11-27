module
public import Champion.EFA303.Meaning

/-!
The deleted pairing-eta instance, using only retained projection schemas
3 and 4, pair-extensionality schema 18, and two modus-ponens steps.
Source: lanes/efa-runtime/efa-next/no-eta-calibration.txt, lines 8-21.
-/

public section

namespace EFA303.Proof
open Calculus

/-- The five-line derivation of pairing eta for every raw natural code. -/
@[expose] def pairEta (a : Nat) :
    Derivation (eqCode (pairCode (comp 5 a) (comp 9 a)) a) := by
  let l := comp 5 a
  let r := comp 9 a
  let q := pairCode l r
  have hL : Derivation (eqCode (comp 5 q) l) :=
    Derivation.axiom l r 0 (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  have hR : Derivation (eqCode (comp 9 q) r) :=
    Derivation.axiom l r 0 (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
  have hExt : Derivation
      (imp (eqCode (comp 5 q) (comp 5 a))
        (imp (eqCode (comp 9 q) (comp 9 a)) (eqCode q a))) :=
    Derivation.axiom q a 0 (by
      unfold axioms
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))
  exact Derivation.mp hR (Derivation.mp hL hExt)

end EFA303.Proof
