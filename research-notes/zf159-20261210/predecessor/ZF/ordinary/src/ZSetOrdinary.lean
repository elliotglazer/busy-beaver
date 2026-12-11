import ZSetInner
open OrdinaryReview ConjectureMachines ConjectureMachines.Zf173.Logic ConjectureMachines.Semantics.Zf173
namespace Hier
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {M : Str}

/- Ordinary ZF in the same primitive language. Free parameters are universally
   closed in ZFSentence. Replacement asks total uniqueness only on the domain. -/
def emptyRow : FOFormula := .ex 0 (.all 1 (.not (.mem 1 0)))
def pairRow : FOFormula := .ex 2 (.all 3 (.iff (.mem 3 2) (.or (.eq 3 0) (.eq 3 1))))
def unionRow : FOFormula := .ex 1 (.all 2 (.iff (.mem 2 1) (.ex 3 (.and (.mem 2 3) (.mem 3 0)))))
def powerRow : FOFormula := .ex 1 (.all 2 (.iff (.mem 2 1) (.all 3 (.imp (.mem 3 2) (.mem 3 0)))))
def foundationRow : FOFormula :=
  .imp (.ex 1 (.mem 1 0)) (.ex 1 (.and (.mem 1 0) (.all 2 (.imp (.mem 2 1) (.not (.mem 2 0))))))
def infRow : FOFormula :=
  .ex 0 (.and (.ex 1 (.and (.all 2 (.not (.mem 2 1))) (.mem 1 0)))
    (.all 1 (.imp (.mem 1 0) (.ex 2 (.and
      (.all 3 (.iff (.mem 3 2) (.or (.mem 3 1) (.eq 3 1)))) (.mem 2 0))))))

def sepRow (p : FOFormula) (a i b : Nat) : FOFormula :=
  .ex b (.all i (.iff (.mem i b) (.and (.mem i a) p)))

def repRow (p : FOFormula) (a i j k b : Nat) : FOFormula :=
  .imp (.all i (.imp (.mem i a) (.ex k (.all j (.iff p (.eq j k))))))
    (.ex b (.all j (.iff (.mem j b) (.ex i (.and (.mem i a) p)))))

inductive ZFRow : FOFormula → Prop where
  | ext : ZFRow foAxExt
  | empty : ZFRow emptyRow
  | pair : ZFRow pairRow
  | union : ZFRow unionRow
  | power : ZFRow powerRow
  | foundation : ZFRow foundationRow
  | infinity : ZFRow infRow
  | sep (p : FOFormula) (a i b : Nat) :
      i ≠ a → b ≠ a → b ≠ i → p.usesVar b = false → ZFRow (sepRow p a i b)
  | rep (p : FOFormula) (a i j k b : Nat) :
      i ≠ a → j ≠ a → i ≠ j → k ≠ i → k ≠ j → k ≠ a → b ≠ i → b ≠ j →
      b ≠ a → b ≠ k → p.usesVar k = false → p.usesVar b = false → ZFRow (repRow p a i j k b)

inductive ZFSentence : FOFormula → Prop where
  | closeRow {p} : ZFRow p → ZFSentence (close p p.freshVar)

theorem disj (em : EM) (p q : Prop) : ((p → False) → q) ↔ p ∨ q :=
  ⟨fun f => (em p).elim Or.inl (fun np => Or.inr (f np)),
    fun h np => h.elim (fun a => False.elim (np a)) id⟩

theorem emptySat (em : EM) (g : Nat → M.D) :
    sat M g emptyRow ↔ ∃ e, Empty M e := by
  exact someVal em (fun e => Empty M e)

theorem pairSat (em : EM) (g : Nat → M.D) :
    sat M g pairRow ↔ ∃ p, Pair M (g 0) (g 1) p := by
  simp only [pairRow,sat,conj em,someVal em,bi,disj em]
  rfl

theorem uniSat (em : EM) (g : Nat → M.D) :
    sat M g unionRow ↔ ∃ u, Uni M (g 0) u := by
  simp only [unionRow,sat,conj em,someVal em,bi]
  rfl

theorem powerSat (em : EM) (g : Nat → M.D) :
    sat M g powerRow ↔ ∃ p, Power M (g 0) p := by
  simp only [powerRow,sat,conj em,someVal em,bi]
  rfl

theorem foundationSat (em : EM) (g : Nat → M.D) :
    sat M g foundationRow ↔ ((∃ x, M.E x (g 0)) →
        ∃ x, M.E x (g 0) ∧ ∀ z, M.E z x → ¬M.E z (g 0)) := by
  simp only [foundationRow,sat,conj em,someVal em]
  rfl

theorem infSat (em : EM) (g : Nat → M.D) :
    sat M g infRow ↔ ∃ j, Ind M j := by
  simp only [infRow,sat,conj em,someVal em,bi,disj em]
  rfl

theorem sepSat (em : EM) (g : Nat → M.D) (p : FOFormula) (a i b : Nat)
    (ia : i ≠ a) (ba : b ≠ a) (bi' : b ≠ i) (pb : p.usesVar b = false) :
    sat M g (sepRow p a i b) ↔
      ∃ d, ∀ x, M.E x d ↔ M.E x (g a) ∧ sat M (upd g i x) p := by
  have ignore (d x) : sat M (upd (upd g b d) i x) p ↔ sat M (upd g i x) p := by
    apply agree
    intro z hz
    have ne : z ≠ b := by intro h; subst z; rw [pb] at hz; cases hz
    simp [upd,ne]
  simp only [sepRow,sat,conj em,someVal em,bi,ignore]
  simp [upd,ia.symm,ba.symm,bi']

theorem repSat (em : EM) (g : Nat → M.D) (p : FOFormula) (a i j k b : Nat)
    (ia : i ≠ a) (ja : j ≠ a) (ij : i ≠ j) (kj : k ≠ j)
    (bj : b ≠ j) (ba : b ≠ a) (pk : p.usesVar k = false) (pb : p.usesVar b = false) :
    sat M g (repRow p a i j k b) ↔
      ((∀ x, M.E x (g a) → ∃ z, ∀ y, sat M (upd (upd g i x) j y) p ↔ y=z) →
       ∃ d, ∀ y, M.E y d ↔ ∃ x, M.E x (g a) ∧ sat M (upd (upd g i x) j y) p) := by
  have left (x z y) : sat M (upd (upd (upd g i x) k z) j y) p ↔
      sat M (upd (upd g i x) j y) p := by
    apply agree
    intro t ht
    have ne : t ≠ k := by intro h; subst t; rw [pk] at ht; cases ht
    simp [upd,ne]
  have right (d y x) : sat M (upd (upd (upd g b d) j y) i x) p ↔
      sat M (upd (upd g i x) j y) p := by
    apply agree
    intro t ht
    have ne : t ≠ b := by intro h; subst t; rw [pb] at ht; cases ht
    by_cases e : t=i
    · simp [upd,e,ij]
    · simp [upd,e,ne]
  simp only [repRow,sat,conj em,someVal em,bi,left,right]
  simp [upd,ia.symm,ja.symm,kj,bj,ba.symm]

theorem Ordinary.rows (z : Ordinary M) : Models M ZFRow := by
  intro p hp g
  have em := z.em
  cases hp with
  | ext => exact (extMeaning em g).mpr (z.ext _ _)
  | empty => exact (emptySat em g).mpr z.empty
  | pair => exact (pairSat em g).mpr (z.pair _ _)
  | union => exact (uniSat em g).mpr (z.uni _)
  | power => exact (powerSat em g).mpr (z.pow _)
  | foundation => exact (foundationSat em g).mpr (z.foundation _)
  | infinity => exact (infSat em g).mpr z.infinity
  | sep p a i b ia ba bi' pb =>
    exact (sepSat em g p a i b ia ba bi' pb).mpr (z.toBasic.sep _ _ (unAny g p i))
  | rep p a i j k b ia ja ij _ kj _ _ bj ba _ pk pb =>
    apply (repSat em g p a i j k b ia ja ij kj bj ba pk pb).mpr
    intro total
    apply z.image _ _ (binAny g p i j)
    intro x hx y v hy hv
    obtain ⟨t,h⟩ := total x hx
    exact ((h y).mp hy).trans ((h v).mp hv).symm

theorem closeSat {p : FOFormula} (h : ∀ g, sat M g p) (n : Nat) :
    ∀ g, sat M g (close p n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact fun g a => ih (upd g n a)

theorem Ordinary.sentences (z : Ordinary M) : Models M ZFSentence := by
  rintro _ ⟨h⟩
  exact closeSat (z.rows _ h) _

theorem fiveModel_to_ordinaryModel (em : EM) (m : Models M ZFAx) : ∃ N, Models N ZFSentence := by
  obtain ⟨N,z⟩ := ordinaryOfFive em m
  exact ⟨N,z.sentences⟩

theorem ordinaryRefutation_to_five (em : EM) (h : ND ZFSentence [] .bot) : ND ZFAx [] .bot := by
  apply (em _).resolve_right
  intro c
  obtain ⟨M,m⟩ := (consistency_iff_model em ZFAx).mp c
  exact (consistency_iff_model em ZFSentence).mpr (fiveModel_to_ordinaryModel em m) h

theorem ordinaryRefutation_to_numerical (em : EM) (h : ND ZFSentence [] .bot) : ZFInconsistent :=
  Sail.five.mp (ordinaryRefutation_to_five em h)

#print axioms fiveModel_to_ordinaryModel
#print axioms ordinaryRefutation_to_five
#print axioms ordinaryRefutation_to_numerical
end Hier
