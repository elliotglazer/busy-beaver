import SPABase
noncomputable section
namespace SPA
open ConjectureMachines.Semantics.PA
open ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173
open ZfcIndependentTm.Sigma1
variable {M : Type} [PAStructure M] [PAModel M]
local notation "A" => PAM M
local notation "cI" => cIA A
local notation "cQ" => cQA A
local notation "cE" => cEA A
local notation "cM" => cMA A
local notation "cF" => cFA A
local notation "cAnd" => cAndA
local notation "cCoreQ" => cCoreQA A
local notation "cHB" => cHBA A
local notation "cHS" => cHSA A
local notation "cHP" => cHPA A
local notation "cVMQ" => cVMQA A
local notation "cA34Q" => cA34QA A

abbrev cMt (x y : A) := cI (cM y x) cF

set_option linter.unusedSectionVars false
variable {P : PAM M → Prop} (rul : Rules P) (selfax : Fresh P)
include rul selfax

abbrev neg (a : A) := cI a cF
abbrev stable (P : A → Prop) (v a : A) := P (cI a (cQ v a))

theorem contra {a b : A} (h : P (cI a b)) : P (cI (neg b) (neg a)) :=
  rul.mp (s_cB rul a b cF) h

theorem neg_stable {v a : A} (h : stable P v a) : stable P v (neg a) :=
  s_cImp_vacQuant rul v a cF h (s_cExFalso rul _)

theorem neg_imp (a b : A) : P (cI (neg a) (cI a b)) :=
  rul.mp (s_cB' rul a cF b) (s_cExFalso rul b)

theorem padding (n a : A) :
    ∃ c, n < c ∧ P (cI c a) ∧ P (cI a c) := by
  refine ⟨cI (cQ n 0) a, lt_trans (right_lt_cQP _ _) (left_lt_cIP _ _), ?_, s_cK rul a _⟩
  exact rul.mp (rul.mp (s_cSwap rul _ _ _) (s_cId rul _)) (rul.gen n rul.ax0)

theorem highGuard (n a : A) : ∃ d, n < d ∧ stable P d a := by
  obtain ⟨d, hd, f, g⟩ := padding rul selfax n a
  exact ⟨d, hd, s_cComp rul (s_cComp rul g (selfax d)) (s_cRM rul d _ _ f)⟩

theorem qmp {x a b : A} (f : P (cQ x (cI a b))) (h : P (cQ x a)) :
    P (cQ x b) :=
  rul.mp (rul.mp (s_cAxA1 rul a x b) h) f

theorem cqmp {L : List A} {x a b : A}
    (f : Ctx P L (cQ x (cI a b))) (h : Ctx P L (cQ x a)) :
    Ctx P L (cQ x b) :=
  Ctx_mp rul (Ctx_mp rul (Ctx_of_proof rul (s_cAxA1 rul a x b)) h) f

/-- This is a rule on theorems. It uses symmetry and seriality. -/
theorem reflect_box {x a : A} (h : P (cQ x a)) : P a :=
  rul.mp (s_cAxA6 rul x a) (s_cComp rul (rul.mp (s_cAxA1 rul _ x cF) (rul.gen x h)) (s_cDomainD rul x))

theorem sym_neg (x a : A) : P (cI a (cQ x (neg (cQ x (neg a))))) :=
  s_cComp rul (s_cComp rul (s_cDni rul a) (contra rul selfax (s_cAxA6 rul x (neg a)))) (s_cDne rul _)

/-- If the B conjunct at a hull for c implies c, the hull gives c outright. -/
theorem hull_reflect {c x : A} (hne : c ≠ x) (h : P (cI (cHB c x) c)) :
    P c := by
  let d := c+1
  have k : P (cI (neg c) (cI (cHB c x) (neg (cHP c d x)))) :=
    s_cComp rul (contra rul selfax h) (neg_imp rul selfax _ _)
  have f : P (cI (neg c) (cCoreQ c d x)) :=
    s_cComp rul (neg_stable rul selfax (selfax c)) (s_cRM rul c _ _ k)
  exact rul.mp (s_cDne rul c) (s_cComp rul f (s_cHull rul c d x (ne_of_lt (lt_succ_self_pam _)) hne))

/-- Recover reflexivity for every code, including impure ones. -/
theorem allT (x a : A) : P (cI (cQ x a) a) := by
  let b := cAnd (cQ x a) (neg a)
  let c := cQ x (neg b)
  let z := cQ x (cI c (cM c x))
  have ab : P (cI a (neg b)) :=
    s_cComp rul (s_cDni rul a) (contra rul selfax (s_cAnd_elimR rul _ _))
  have bc : P (cI b c) :=
    s_cComp rul (s_cAnd_elimL rul _ _) (s_cRM rul x _ _ ab)
  have bz : P (cI b z) :=
    s_cComp rul (sym_neg rul selfax x b) (s_cRM rul x _ _ (neg_imp rul selfax c (cM c x)))
  have bad : P (cI (cI c (neg z)) (neg b)) := by
    refine @Ctx_imp_intro M _ _ P rul [] _ _ (Ctx_imp_intro rul ?_)
    have hc : Ctx P [b, cI c (neg z)] c := Ctx_mp rul (Ctx_of_proof rul bc) (Ctx_head rul b _)
    have hz : Ctx P [b, cI c (neg z)] z := Ctx_mp rul (Ctx_of_proof rul bz) (Ctx_head rul b _)
    exact Ctx_mp rul (Ctx_mp rul (Ctx_tail rul (Ctx_head rul _ _)) hc) hz
  have yesC : P c :=
    hull_reflect rul selfax (x := x) (ne_of_gt (right_lt_cQP x (neg b))) (s_cRM rul x _ _ bad)
  have nb : P (neg b) := reflect_box rul selfax (x := x) yesC
  refine @Ctx_imp_intro M _ _ P rul [] (cQ x a) a (Ctx_mp rul (Ctx_of_proof rul (s_cDne rul a)) (Ctx_imp_intro rul ?_))
  exact Ctx_mp rul (Ctx_of_proof rul nb) (s_cAnd_intro rul (Ctx_tail rul (Ctx_head rul _ _)) (Ctx_head rul _ _))


abbrev cop (x y : A) := neg (cE x y)

/-- The two raw transports, extracted using the derived T. -/
theorem a34 (u x y : A) (hux : u ≠ x) (huy : u ≠ y) :
    P (cI (cop x y)
      (cAnd (cQ u (cI (cM u y) (cM u x))) (cQ u (cI (cM y u) (cM x u))))) :=
  contra rul selfax (a := cI (cQ u (cI (cM u y) (cM u x))) (neg (cQ u (cI (cM y u) (cM x u)))))
    (b := cE x y) (s_cA34Q rul u x y hux huy)

theorem rawL (u x y : A) (hux : u ≠ x) (huy : u ≠ y) :
    P (cI (cop x y) (cI (cM u y) (cM u x))) :=
  s_cComp rul (s_cComp rul (a34 rul selfax u x y hux huy) (s_cAnd_elimL rul _ _)) (allT rul selfax u _)

theorem rawR (u x y : A) (hux : u ≠ x) (huy : u ≠ y) :
    P (cI (cop x y) (cI (cM y u) (cM x u))) :=
  s_cComp rul (s_cComp rul (a34 rul selfax u x y hux huy) (s_cAnd_elimR rul _ _)) (allT rul selfax u _)

theorem fwdL (u x y : A) (hux : u ≠ x) (huy : u ≠ y) :
    P (cI (cop x y) (cI (cMt x u) (cMt y u))) :=
  s_cComp rul (rawL rul selfax u x y hux huy) (s_cB rul _ _ cF)

theorem fwdR (u x y : A) (hux : u ≠ x) (huy : u ≠ y) :
    P (cI (cop x y) (cI (cMt u x) (cMt u y))) :=
  s_cComp rul (rawR rul selfax u x y hux huy) (s_cB rul _ _ cF)

theorem vm (v x y : A) (hvx : v ≠ x) (hvy : v ≠ y) :
    stable P v (cMt x y) := neg_stable rul selfax (s_cVM rul v y x hvy hvx)

/-- The P conjunct plus stability of not-c at d suffices to force c on x-members. -/
theorem pGuard (c x d : A) (hd : stable P d (neg c)) :
    P (cI (neg c) (cHS c d x)) :=
  s_cComp rul hd (s_cRM rul d _ _ (neg_imp rul selfax c _))

/-- A c-hull with c true forces y ∈ c as soon as c entails a copy from x to y. -/
theorem bMember (x y c : A) (hxy : x ≠ y) (hcx : c ≠ x) (hcy : c ≠ y)
    (hc : P (cI c (cop x y))) :
    P (cI c (cI (cHB c x) (cMt y c))) := by
  let z := cQ x (cI c (cM c x))
  have f : P (cI (cM c y) (cI c (cM c x))) :=
    rul.mp (s_cSwap rul _ _ _) (s_cComp rul hc (rawL rul selfax c x y hcx hcy))
  have g : P (cI (cM c y) z) :=
    s_cComp rul (s_cVM rul x c y (Ne.symm hcx) hxy) (s_cRM rul x _ _ f)
  have t : P (cI (cHB c x) (cI c (neg z))) := allT rul selfax x _
  exact rul.mp (s_cSwap rul _ _ _) (s_cComp rul t (rul.mp (s_cB' rul c _ _) (contra rul selfax g)))

/-- At an x-copy of y the two protected facts at y contradict P. -/
theorem copyClash (x y c d r s : A) (hcx : c ≠ x) (hcy : c ≠ y)
    (hd : stable P d (neg c)) (hr : P (cI c (neg r)))
    (htr : P (cI (cop y x) (cI s r))) :
    P (cI s (cI (cMt y c) (cI (cI (cHS c d x) (cM c x)) (cE y x)))) := by
  let v := cI (cHS c d x) (cM c x)
  let L := [cop y x, v, cMt y c, s]
  refine @Ctx_imp_intro M _ _ P rul [] s _ (Ctx_imp_intro rul (Ctx_imp_intro rul ?_))
  refine Ctx_mp rul (Ctx_of_proof rul (s_cDne rul (cE y x))) (Ctx_imp_intro rul ?_)
  have h1 : Ctx P L (cop y x) := Ctx_head rul _ _
  have h2 : Ctx P L v := Ctx_tail rul (Ctx_head rul _ _)
  have h3 : Ctx P L (cMt y c) := Ctx_tail rul (Ctx_tail rul (Ctx_head rul _ _))
  have h4 : Ctx P L s := Ctx_tail rul (Ctx_tail rul (Ctx_tail rul (Ctx_head rul _ _)))
  have h5 : Ctx P L r := Ctx_mp rul (Ctx_mp rul (Ctx_of_proof rul htr) h1) h4
  have h6 : Ctx P L (neg c) :=
    Ctx_mp rul (Ctx_of_proof rul (s_cComp rul (s_cDni rul r) (contra rul selfax hr))) h5
  have h7 : Ctx P L (cM c x) :=
    Ctx_mp rul h2 (Ctx_mp rul (Ctx_of_proof rul (pGuard rul selfax c x d hd)) h6)
  exact Ctx_mp rul h3 (Ctx_mp rul (Ctx_mp rul (Ctx_of_proof rul (rawL rul selfax c y x hcy hcx)) h1) h7)

/-- Symmetry of a single directed test via an auxiliary hull label. -/
theorem bilateral (x y u r s : A) (hxy : x ≠ y)
    (hsx : stable P x s) (hsm : ∀ v, max (max x y) u < v → stable P v s)
    (htr : P (cI (cop y x) (cI s r))) :
    P (cI (cop x y) (cI s r)) := by
  obtain ⟨c, hc, f, g⟩ := padding rul selfax (max (max x y) u) (cAnd (cop x y) (neg r))
  have hcx : c ≠ x := ne_of_gt (max_lt_iff.mp (max_lt_iff.mp hc).1).1
  have hcy : c ≠ y := ne_of_gt (max_lt_iff.mp (max_lt_iff.mp hc).1).2
  obtain ⟨d, hd, hs⟩ := highGuard rul selfax c (neg c)
  have t := copyClash rul selfax x y c d r s hcx hcy hs (s_cComp rul f (s_cAnd_elimR rul _ _)) htr
  have m := bMember rul selfax x y c hxy hcx hcy (s_cComp rul f (s_cAnd_elimL rul _ _))
  have k : P (cI c (cI s (cI (cHB c x) (neg (cHP c d x))))) := by
    let L := [cHP c d x, cHB c x, s, c]
    refine @Ctx_imp_intro M _ _ P rul [] c _ (Ctx_imp_intro rul (Ctx_imp_intro rul (Ctx_imp_intro rul ?_)))
    have h1 : Ctx P L (cHP c d x) := Ctx_head rul _ _
    have h2 : Ctx P L (cHB c x) := Ctx_tail rul (Ctx_head rul _ _)
    have h3 : Ctx P L s := Ctx_tail rul (Ctx_tail rul (Ctx_head rul _ _))
    have h4 : Ctx P L c := Ctx_tail rul (Ctx_tail rul (Ctx_tail rul (Ctx_head rul _ _)))
    have mem : Ctx P L (cMt y c) := Ctx_mp rul (Ctx_mp rul (Ctx_of_proof rul m) h4) h2
    have qs : Ctx P L (cQ x s) := Ctx_mp rul (Ctx_of_proof rul hsx) h3
    have qm : Ctx P L (cQ x (cMt y c)) :=
      Ctx_mp rul (Ctx_of_proof rul (vm rul selfax x y c hxy (Ne.symm hcx))) mem
    have he : Ctx P L (cQ x (cE y x)) :=
      cqmp rul selfax (cqmp rul selfax (cqmp rul selfax (Ctx_of_proof rul (rul.gen x t)) qs) qm) h1
    exact Ctx_mp rul (Ctx_of_proof rul (rul.axA2 y x)) he
  have ck : P (cI c (cI s cF)) := by
    refine @Ctx_imp_intro M _ _ P rul [] c _ (Ctx_imp_intro rul ?_)
    have qc : Ctx P [s,c] (cQ c c) := Ctx_mp rul (Ctx_of_proof rul (selfax c)) (Ctx_tail rul (Ctx_head rul _ _))
    have qs : Ctx P [s,c] (cQ c s) := Ctx_mp rul (Ctx_of_proof rul (hsm c hc)) (Ctx_head rul _ _)
    have core : Ctx P [s,c] (cCoreQ c d x) := cqmp rul selfax (cqmp rul selfax (Ctx_of_proof rul (rul.gen c k)) qc) qs
    exact Ctx_mp rul (Ctx_of_proof rul (s_cHull rul c d x (ne_of_lt hd) hcx)) core
  refine @Ctx_imp_intro M _ _ P rul [] _ _ (Ctx_imp_intro rul (Ctx_mp rul (Ctx_of_proof rul (s_cDne rul r)) (Ctx_imp_intro rul ?_)))
  have hy : Ctx P [neg r,s,cop x y] (cop x y) := Ctx_tail rul (Ctx_tail rul (Ctx_head rul _ _))
  have cy : Ctx P [neg r,s,cop x y] c := Ctx_mp rul (Ctx_of_proof rul g) (s_cAnd_intro rul hy (Ctx_head rul _ _))
  exact Ctx_mp rul (Ctx_mp rul (Ctx_of_proof rul ck) cy) (Ctx_tail rul (Ctx_head rul _ _))

theorem revL (u x y : A) (hux : u ≠ x) (huy : u ≠ y) :
    P (cI (cop x y) (cI (cMt y u) (cMt x u))) := by
  by_cases hxy : x = y
  · subst y
    exact rul.mp (s_cK rul _ _) (s_cId rul _)
  · exact bilateral rul selfax x y u _ _ hxy (vm rul selfax x y u hxy (Ne.symm hux))
      (fun v hv => vm rul selfax v y u (ne_of_gt (max_lt_iff.mp (max_lt_iff.mp hv).1).2) (ne_of_gt (max_lt_iff.mp hv).2)) (fwdL rul selfax u y x huy hux)

theorem revR (u x y : A) (hux : u ≠ x) (huy : u ≠ y) :
    P (cI (cop x y) (cI (cMt u y) (cMt u x))) := by
  by_cases hxy : x = y
  · subst y
    exact rul.mp (s_cK rul _ _) (s_cId rul _)
  · exact bilateral rul selfax x y u _ _ hxy (vm rul selfax x u y (Ne.symm hux) hxy)
      (fun v hv => vm rul selfax v u y (ne_of_gt (max_lt_iff.mp hv).2) (ne_of_gt (max_lt_iff.mp (max_lt_iff.mp hv).1).2)) (fwdR rul selfax u y x huy hux)


abbrev dia (x a : A) := neg (cQ x (neg a))
theorem diamond_mono (x : A) {a b : A} (h : P (cI a b)) :
    P (cI (dia x a) (dia x b)) :=
  contra rul selfax (s_cRM rul x _ _ (contra rul selfax h))

theorem adj (x a b : A) :
    P (cI a (cQ x b)) ↔ P (cI (dia x a) b) :=
  ⟨fun h => s_cComp rul (diamond_mono rul selfax x h) (s_cAxA6 rul x b),
   fun h => s_cComp rul (sym_neg rul selfax x a) (s_cRM rul x _ _ h)⟩

/-- A guard A can be carried to the new t-copy together with the negation of B. -/
theorem pull (y t a b : A) (ha : stable P t a) (hb : stable P t b)
    (h : P (cI (cop y t) (cI a b))) : P (cI a b) := by
  have tstep : P (cI a (cI (neg b) (cE y t))) := by
    refine @Ctx_imp_intro M _ _ P rul [] a _ (Ctx_imp_intro rul ?_)
    refine Ctx_mp rul (Ctx_of_proof rul (s_cDne rul _)) (Ctx_imp_intro rul ?_)
    have hc : Ctx P [cop y t,neg b,a] (cop y t) := Ctx_head rul _ _
    have ha' : Ctx P [cop y t,neg b,a] a := Ctx_tail rul (Ctx_tail rul (Ctx_head rul _ _))
    exact Ctx_mp rul (Ctx_tail rul (Ctx_head rul _ _)) (Ctx_mp rul (Ctx_mp rul (Ctx_of_proof rul h) hc) ha')
  refine @Ctx_imp_intro M _ _ P rul [] a _ (Ctx_mp rul (Ctx_of_proof rul (s_cDne rul b)) (Ctx_imp_intro rul ?_))
  have qa : Ctx P [neg b,a] (cQ t a) := Ctx_mp rul (Ctx_of_proof rul ha) (Ctx_tail rul (Ctx_head rul _ _))
  have qn : Ctx P [neg b,a] (cQ t (neg b)) := Ctx_mp rul (Ctx_of_proof rul (neg_stable rul selfax hb)) (Ctx_head rul _ _)
  exact Ctx_mp rul (Ctx_of_proof rul (rul.axA2 y t)) (cqmp rul selfax (cqmp rul selfax (Ctx_of_proof rul (rul.gen t tstep)) qa) qn)

theorem pull_box (y t a b : A) (hb : stable P t b)
    (h : P (cI (cop y t) (cI a b))) : P (cI (cQ t a) b) := by
  have step : P (cI a (cI (neg b) (cE y t))) := by
    refine @Ctx_imp_intro M _ _ P rul [] a _ (Ctx_imp_intro rul ?_)
    refine Ctx_mp rul (Ctx_of_proof rul (s_cDne rul _)) (Ctx_imp_intro rul ?_)
    have hc : Ctx P [cop y t,neg b,a] (cop y t) := Ctx_head rul _ _
    have ha' : Ctx P [cop y t,neg b,a] a := Ctx_tail rul (Ctx_tail rul (Ctx_head rul _ _))
    exact Ctx_mp rul (Ctx_tail rul (Ctx_head rul _ _)) (Ctx_mp rul (Ctx_mp rul (Ctx_of_proof rul h) hc) ha')
  refine @Ctx_imp_intro M _ _ P rul [] _ _ (Ctx_mp rul (Ctx_of_proof rul (s_cDne rul b)) (Ctx_imp_intro rul ?_))
  have qa : Ctx P [neg b,cQ t a] (cQ t a) := Ctx_tail rul (Ctx_head rul _ _)
  have qn : Ctx P [neg b,cQ t a] (cQ t (neg b)) := Ctx_mp rul (Ctx_of_proof rul (neg_stable rul selfax hb)) (Ctx_head rul _ _)
  exact Ctx_mp rul (Ctx_of_proof rul (rul.axA2 y t)) (cqmp rul selfax (cqmp rul selfax (Ctx_of_proof rul (rul.gen t step)) qa) qn)

/-- Propositional transport of implications under the same guard. -/
theorem under_imp {r a b c d : A} (f : P (cI r (cI c a))) (g : P (cI r (cI b d))) :
    P (cI r (cI (cI a b) (cI c d))) := by
  refine @Ctx_imp_intro M _ _ P rul [] r _ (Ctx_imp_intro rul (Ctx_imp_intro rul ?_))
  have hr : Ctx P [c,cI a b,r] r := Ctx_tail rul (Ctx_tail rul (Ctx_head rul _ _))
  have ha := Ctx_mp rul (Ctx_mp rul (Ctx_of_proof rul f) hr) (Ctx_head rul c _)
  exact Ctx_mp rul (Ctx_mp rul (Ctx_of_proof rul g) hr) (Ctx_mp rul (Ctx_tail rul (Ctx_head rul _ _)) ha)

def eqAt (P : A → Prop) (e a b : A) := P (cI e (cI a b)) ∧ P (cI e (cI b a))

theorem eqSame (e a : A) : eqAt P e a a :=
  ⟨rul.mp (s_cK rul _ _) (s_cId rul _), rul.mp (s_cK rul _ _) (s_cId rul _)⟩

theorem eqImp {e a b c d : A} (h : eqAt P e a c) (g : eqAt P e b d) :
    eqAt P e (cI a b) (cI c d) :=
  ⟨under_imp rul selfax h.2 g.1, under_imp rul selfax h.1 g.2⟩

theorem eqNeg_aux (e a b : A) (h : P (cI e (cI (neg b) (neg a)))) :
    P (cI e (cI a b)) := by
  have f := s_cComp rul h (s_cB rul (neg b) (neg a) cF)
  exact s_cComp rul (s_cComp rul f (rul.mp (s_cB rul _ _ _) (s_cDni rul a))) (rul.mp (s_cB' rul a _ _) (s_cDne rul b))

theorem eqNeg {e a b : A} (h : eqAt P e (neg a) (neg b)) : eqAt P e a b :=
  ⟨eqNeg_aux rul selfax _ _ _ h.2, eqNeg_aux rul selfax _ _ _ h.1⟩

theorem box_under (x e a b : A) (h : P (cI (dia x e) (cI a b))) :
    P (cI e (cI (cQ x a) (cQ x b))) :=
  s_cComp rul ((adj rul selfax x e (cI a b)).mpr h)
    (rul.mp (s_cSwap rul _ _ _) (s_cAxA1 rul a x b))

theorem eqBox (x : A) {e a b : A} (h : eqAt P (dia x e) a b) : eqAt P e (cQ x a) (cQ x b) :=
  ⟨box_under rul selfax x _ _ _ h.1, box_under rul selfax x _ _ _ h.2⟩


#print axioms allT
#print axioms revL
#print axioms revR
#print axioms eqBox
end SPA
