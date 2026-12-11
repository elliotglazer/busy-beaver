import CRaw

namespace ChimeCmd

private theorem comp {p q r : Nat} (a : Proof raw (I p q)) (b : Proof raw (I q r)) :
    Proof raw (I p r) := rawHilbert.swA_cComp a b

private theorem wk (p q : Nat) : Proof raw (I p (I q p)) := rawHilbert.swA_cK p q

theorem explode (h x : Nat) : Proof raw (I (D h) x) := by
  have u : Proof raw (I (I (Q h x) 0) 0) := .mp (wk 0 _) .zero
  have v : Proof raw (I (N h (Q h 0)) x) := .mp (Proof.a16 0 h x) (.gen h u)
  exact comp (wk (D h) _) v

theorem core (a d h : Nat) (ad : a ≠ d) (ah : a ≠ h) : Proof raw (N d (K a d h)) :=
  .g a d h ad ah

#print axioms explode
#print axioms core
end ChimeCmd
