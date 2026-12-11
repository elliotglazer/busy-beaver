import OpenNightSafe

/-!
Label translation for arbitrary raw codes in every PA model. The small
constants, membership and equality operations are mapped at their own
nodes. Variable positions use the original indices, without recursively
translating them.
-/
noncomputable section
namespace OpenNight
open ConjectureMachines.Semantics.PA ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173 ZfcIndependentTm.Sigma1
open SPA.Fold
variable {M : Type} [PAStructure M] [PAModel M]
local notation "A" => PAM M
local notation "cI" => cIA A
local notation "cQ" => cQA A
local notation "cM" => cMA A
local notation "cE" => cEA A
local notation "cF" => cFA A

def T (i : A) : A := cI (cQ i 0) (cQ i 0)
def idx (i : A) : A := T (i + 4)
def testLabel : A := T 3

theorem defT {k : ℕ} {a : (Fin k → A) → A} (ha : PAFunN k a) :
    PAFunN k (fun xs => T (a xs)) :=
  paFun_cIA (paFun_cQA ha (paFun_const 0)) (paFun_cQA ha (paFun_const 0))

theorem defIdx {k : ℕ} {a : (Fin k → A) → A} (ha : PAFunN k a) :
    PAFunN k (fun xs => idx (a xs)) :=
  defT (paFun_add ha (paFun_const 4))

omit [PAModel M] in
theorem goodT (i : A) : Good (T i) := ⟨i,rfl⟩
theorem goodIdx (i : A) : Good (idx i) := goodT _
theorem goodTestLabel : Good (testLabel (M := M)) := goodT _

theorem T_inj {i j : A} (h : T i = T j) : i = j := by
  have hi := (SPA.Recode.rc_dec_cI (cQ i 0) (cQ i 0)).2.1
  have hj := (SPA.Recode.rc_dec_cI (cQ j 0) (cQ j 0)).2.1
  unfold T at h
  rw [h,hj] at hi
  have hq := (pa_pairC_inj pam_models_PA hi).1
  have di := (SPA.Recode.rc_dec_cQ i (0 : A)).2.1
  have dj := (SPA.Recode.rc_dec_cQ j (0 : A)).2.1
  rw [hq,di] at dj
  exact (pa_pairC_inj pam_models_PA dj).2

theorem idx_inj {i j : A} (h : idx i = idx j) : i = j :=
  (add_right_inj_pam 4).mp (T_inj h)

theorem idx_ne_T (i : A) {j : A} (h : j < 4) : idx i ≠ T j := by
  have e : 4 ≤ i + 4 := by rw [add_comm]; exact le_add_right_pam _ _
  exact fun he => (ne_of_gt (lt_of_lt_of_le h e)) (T_inj he)

theorem idx_ne_testLabel (i : A) : idx i ≠ testLabel :=
  idx_ne_T i (by simpa using SPA.Recode.rc_lt4 (M := M) 3 (by decide))

theorem idx_ne {i j : A} (h : i ≠ j) : idx i ≠ idx j := fun e => h (idx_inj e)

abbrev trNot (p : A) := cI p cF
abbrev trPos (x y : A) := trNot (cM x y)
abbrev trAnd (p q : A) := trNot (cI p (trNot q))
abbrev trTester (x y : A) := cQ testLabel
  (trAnd (cI (trPos x testLabel) (trPos y testLabel))
    (cI (trPos testLabel x) (trPos testLabel y)))

theorem defTrNot {k : ℕ} {p : (Fin k → A) → A} (hp : PAFunN k p) :
    PAFunN k (fun xs => trNot (p xs)) := paFun_cIA hp (paFun_cFA _)

theorem defTrPos {k : ℕ} {x y : (Fin k → A) → A} (hx : PAFunN k x) (hy : PAFunN k y) :
    PAFunN k (fun xs => trPos (x xs) (y xs)) := defTrNot (paFun_cMA hx hy)

theorem defTrAnd {k : ℕ} {p q : (Fin k → A) → A} (hp : PAFunN k p) (hq : PAFunN k q) :
    PAFunN k (fun xs => trAnd (p xs) (q xs)) := defTrNot (paFun_cIA hp (defTrNot hq))

theorem defTrTester {k : ℕ} {x y : (Fin k → A) → A} (hx : PAFunN k x) (hy : PAFunN k y) :
    PAFunN k (fun xs => trTester (x xs) (y xs)) := by
  have ht := paFun_const (k := k) (testLabel (M := M))
  exact paFun_cQA ht (defTrAnd
    (paFun_cIA (defTrPos hx ht) (defTrPos hy ht))
    (paFun_cIA (defTrPos ht hx) (defTrPos ht hy)))

private def trRecipe (M : Type) [PAStructure M] [PAModel M] : Recipe M where
  base _ a := if a = 0 ∨ a = 3 then 0 else cFA (PAM M)
  node _ tag l r u v := pick tag
    (cIA (PAM M) u v) (cQA (PAM M) (idx r) u)
    (if l = r then 0 else cMA (PAM M) (idx r) (idx l))
    (trNot (trTester (idx l) (idx r)))
  dbase _ ha := paFun_ite (paDef_or (paDef_eq ha (paFun_const 0)) (paDef_eq ha (paFun_const 3)))
    (paFun_const 0) (paFun_cFA _)
  dnode _ ht hl hr hu hv := defPick ht (paFun_cIA hu hv) (paFun_cQA (defIdx hr) hu)
    (paFun_ite (paDef_eq hl hr) (paFun_const 0) (paFun_cMA (defIdx hr) (defIdx hl)))
    (defTrNot (defTrTester (defIdx hl) (defIdx hr)))

def tr (a : A) : A := (trRecipe M).eval 0 a

theorem defTr {k : ℕ} {a : (Fin k → A) → A} (ha : PAFunN k a) :
    PAFunN k (fun xs => tr (a xs)) :=
  (trRecipe M).defEval (paFun_const 0) ha

theorem trSmall {a : A} (ha : a < 4) : tr a = if a = 0 ∨ a = 3 then 0 else cF := by
  rw [tr,Recipe.small _ _ ha]
  rfl

theorem tr0 : tr (0 : A) = 0 := by
  rw [trSmall (by simpa using SPA.Recode.rc_lt4 (M := M) 0 (by decide)),ite_eq_left (.inl rfl)]

theorem tr1 : tr (1 : A) = cF := by
  rw [trSmall (by simpa using SPA.Recode.rc_lt4 (M := M) 1 (by decide))]
  exact ite_eq_right (not_or.mpr ⟨SPA.Recode.pne01'.symm,SPA.Recode.pne13'⟩)

theorem tr2 : tr (2 : A) = cF := by
  rw [trSmall (by simpa using SPA.Recode.rc_lt4 (M := M) 2 (by decide))]
  exact ite_eq_right (not_or.mpr ⟨SPA.Recode.pne02'.symm,SPA.Recode.pne23'⟩)

theorem trF : tr cF = cF := by rw [cFA_pam_eqR,tr2,cFA_pam_eqR]

theorem tr3 : tr (3 : A) = 0 := by
  rw [trSmall (by simpa using SPA.Recode.rc_lt4 (M := M) 3 (by decide)),ite_eq_left (.inr rfl)]

theorem trI (a b : A) : tr (cI a b) = cI (tr a) (tr b) := by
  simp only [tr,Recipe.imp,trRecipe,pick0]

theorem trQ (x a : A) : tr (cQ x a) = cQ (idx x) (tr a) := by
  simp only [tr,Recipe.box,trRecipe,pick1]

theorem trM (a b : A) : tr (cM a b) = if a = b then 0 else cM (idx b) (idx a) := by
  simp only [tr,Recipe.mem,trRecipe,pick2]

theorem trE (a b : A) : tr (cE a b) = trNot (trTester (idx a) (idx b)) := by
  simp only [tr,Recipe.eqn,trRecipe,pick3]


private theorem ltZero : (0 : A) < 4 := by
  simpa using SPA.Recode.rc_lt4 (M := M) 0 (by decide)

private theorem ltF : cF < 4 := by
  rw [cFA_pam_eqR]
  simpa using SPA.Recode.rc_lt4 (M := M) 2 (by decide)

theorem cleanTr (k : SPA.CodeKit M) (a : A) : k.clean (tr a) := by
  have dz := (k.cleanSmall ltZero).mpr (.inl rfl)
  have df := (k.cleanSmall ltF).mpr (.inr rfl)
  have hd : PADef1 (fun c : A => k.clean (tr c)) :=
    k.defClean (defTr (paFun_proj (0 : Fin 1)))
  refine codeA_induction hd ?_ ?_ ?_ ?_ ?_ a
  · intro c hc
    rw [trSmall hc]
    split
    · exact dz
    · exact df
  · intro b c ib ic
    rw [trI,k.cleanI]
    exact ⟨ib,ic⟩
  · intro z c ic
    rw [trQ,k.cleanQ]
    exact ic
  · intro i j
    rw [trM]
    split
    · exact dz
    · next h => exact (k.cleanM _ _).mpr (idx_ne (Ne.symm h))
  · intro i j
    simp only [trE,trNot,trTester,trAnd,trPos,k.cleanI,k.cleanQ,k.cleanM,df,ne_eq,not_false_eq_true,
      idx_ne_testLabel i,idx_ne_testLabel j,(idx_ne_testLabel i).symm,(idx_ne_testLabel j).symm,
      and_self]

theorem safeTr (a : A) : Safe (tr a) := by
  have dz : Safe (0 : A) := safeSmall ltZero
  have df : Safe cF := safeSmall ltF
  have hd : PADef1 (fun c : A => Safe (tr c)) :=
    defSafe (defTr (paFun_proj (0 : Fin 1)))
  refine codeA_induction hd ?_ ?_ ?_ ?_ ?_ a
  · intro c hc
    rw [trSmall hc]
    split
    · exact dz
    · exact df
  · intro b c ib ic
    rw [trI,safeI]
    exact ⟨ib,ic⟩
  · intro z c ic
    rw [trQ,safeQ]
    exact ⟨goodIdx z,ic⟩
  · intro i j
    rw [trM]
    split
    · exact dz
    · exact safeM _ _
  · intro i j
    simp only [trE,trNot,trTester,trAnd,trPos,safeI,safeQ,safeM,df,goodTestLabel,and_self]

/-- A source variable which is absent stays absent at its translated label.
    This includes binder occurrences and both indices of an atom. -/
theorem unusedTrOfUnused (b a : A) (h : cUsesVarA b a = 0) :
    cUsesVarA (idx b) (tr a) = 0 := by
  have pc := paFun_proj (M := M) (0 : Fin 1)
  have hd : PADef1 (fun c : A => cUsesVarA b c = 0 → cUsesVarA (idx b) (tr c) = 0) :=
    paDef_imp
      (paDef_eq (paFun_cUsesVarA (paFun_const b) pc) (paFun_const 0))
      (paDef_eq (paFun_cUsesVarA (paFun_const (idx b)) (defTr pc)) (paFun_const 0))
  refine codeA_induction hd ?_ ?_ ?_ ?_ ?_ a h
  · intro c hc _
    rw [trSmall hc]
    split
    · exact cUsesVarA_zero _
    · exact cUsesVarA_cFA _
  · intro x y ix iy hxy
    obtain ⟨hx,hy⟩ := (cUsesVarA_cIA _ _ _).mp hxy
    rw [trI,cUsesVarA_cIA]
    exact ⟨ix hx, iy hy⟩
  · intro z c ic hzc
    obtain ⟨hz,hc⟩ := (cUsesVarA_cQA _ _ _).mp hzc
    rw [trQ,cUsesVarA_cQA]
    exact ⟨idx_ne hz,ic hc⟩
  · intro x y hxy
    obtain ⟨hx,hy⟩ := (cUsesVarA_cMA _ _ _).mp hxy
    rw [trM]
    split
    · exact cUsesVarA_zero _
    · exact (cUsesVarA_cMA _ _ _).mpr ⟨idx_ne hy,idx_ne hx⟩
  · intro x y hxy
    obtain ⟨hx,hy⟩ := (cUsesVarA_cEA _ _ _).mp hxy
    simp only [trE,trNot,trTester,trAnd,trPos,cUsesVarA_cIA,cUsesVarA_cQA,cUsesVarA_cMA,
      cUsesVarA_cFA,ne_eq,not_false_eq_true,idx_ne hx,idx_ne hy,idx_ne_testLabel b,and_self]

theorem unusedTrOfLe {b a : A} (h : a ≤ b) : cUsesVarA (idx b) (tr a) = 0 :=
  unusedTrOfUnused b a (cUsesVarA_of_le h)

theorem unusedTr (a : A) : cUsesVarA (idx a) (tr a) = 0 :=
  unusedTrOfLe le_rfl

#print axioms T_inj
#print axioms idx_ne_T
#print axioms defTr
#print axioms trE
#print axioms cleanTr
#print axioms safeTr
#print axioms unusedTrOfUnused
#print axioms unusedTr
end OpenNight
