import Five

/- Private ZF project review, 2026-12-05 UTC. -/
open ConjectureMachines.Zf173.Logic
open ConjectureMachines.Semantics.Zf173
open FOFormula

namespace OrdinaryReview
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
variable {A : FOFormula → Prop} {Γ : List FOFormula} {P : FOFormula} {x y : Nat}

abbrev Cons (A : FOFormula → Prop) (Γ : List FOFormula) := ¬ND A Γ .bot

theorem freshElim (h : ND A Γ (.all x P)) (y : Nat) :
    ND A Γ ((freshAlpha (max x y + 1) P).subst x y) := by
  apply ND.allE (freshAlpha_hasBound_false _ x _ (by omega))
    (freshAlpha_hasBound_false _ y _ (by omega))
  exact .impE (ND.weakenNil (ND.iffEL (ND.allCongr_nil (ND.freshAlpha_iff _ _)))) h

def witnessName (Γ : List FOFormula) (x : Nat) (P : FOFormula) :=
  max (freshVarList Γ) (max (.all x P : FOFormula).freshVar (freshAlpha (x+1) P).freshVar)

def inst (Γ : List FOFormula) (x : Nat) (P : FOFormula) :=
  (freshAlpha (x+1) P).subst x (witnessName Γ x P)

theorem addWitness (hc : Cons A Γ) (hn : ND A Γ (.not (.all x P))) :
    Cons A ((inst Γ x P).not :: Γ) := by
  intro bad
  let y := witnessName Γ x P
  have hy : freshVarList Γ ≤ y := Nat.le_max_left _ _
  have hQ : (freshAlpha (x+1) P).usesVar y = false :=
    usesVar_of_ge_freshVar _ (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  have h : ND A Γ ((freshAlpha (x+1) P).subst x y) := ND.dneE (.impI bad)
  have hg := ND.allI (usesVar_mem_of_ge_freshVarList hy) h
  have hr := ND.alphaRename_nil (Ax:=A)
    (freshAlpha_hasBound_false _ x _ (Nat.lt_succ_self x)) hQ
  have hu := ND.impE (ND.weakenNil (ND.iffER hr)) hg
  have hb := ND.allCongr_nil (Ax:=A) (x:=x) (ND.freshAlpha_iff (x+1) P)
  exact hc (.impE hn (.impE (ND.weakenNil (ND.iffER hb)) hu))

theorem negBranch (hc : Cons A Γ) (h : ¬Cons A (P :: Γ)) : Cons A (P.not :: Γ) := by
  intro bad
  exact h fun hp => hc (ND.cut (.impI hp) bad)

#print axioms Sail.five
#print axioms freshElim
#print axioms addWitness
#print axioms negBranch


/- Semantics with ordinary identity. Only propositional excluded middle is
   passed as an assumption. No choice of a family of witnesses is needed. -/
abbrev EM := ∀ p : Prop, p ∨ ¬p
structure Str where
  D : Type
  d : D
  E : D → D → Prop

def upd {D : Type} (g : Nat → D) (x : Nat) (a : D) : Nat → D :=
  fun i => if i = x then a else g i

def sat (M : Str) (g : Nat → M.D) : FOFormula → Prop
  | .bot => False
  | .eq i j => g i = g j
  | .mem i j => M.E (g i) (g j)
  | .imp p q => sat M g p → sat M g q
  | .all i p => ∀ a, sat M (upd g i a) p

def Models (M : Str) (A : FOFormula → Prop) := ∀ p, A p → ∀ g, sat M g p

variable {M : Str}

theorem agree (p : FOFormula) {g h : Nat → M.D}
    (e : ∀ i, p.usesVar i = true → g i = h i) :
    sat M g p ↔ sat M h p := by
  induction p generalizing g h with
  | bot => rfl
  | eq x y | mem x y =>
    have ex := e x (by simp [usesVar])
    have ey := e y (by simp [usesVar])
    simp [sat, ex, ey]
  | imp p q ip iq =>
    have hp := ip (g:=g) (h:=h) (fun i hi => e i (by simp [usesVar, hi]))
    have hq := iq (g:=g) (h:=h) (fun i hi => e i (by simp [usesVar, hi]))
    simp only [sat, hp, hq]
  | all x p ih =>
    simp only [sat]
    apply forall_congr'
    intro a
    apply ih
    intro i hi
    by_cases hix : i = x
    · simp [upd,hix]
    · simp [upd,hix,e i (by simp [usesVar,hi])]

theorem satSub (p : FOFormula) (g : Nat → M.D) (hy : p.hasBound y = false) :
    sat M g (p.subst x y) ↔ sat M (upd g x (g y)) p := by
  induction p generalizing g with
  | bot => rfl
  | eq i j | mem i j =>
    by_cases hi : i=x <;> by_cases hj : j=x <;> simp [subst,sat,upd,hi,hj]
  | imp p q ip iq =>
    simp [hasBound] at hy
    simp only [subst,sat,ip g hy.1,iq g hy.2]
  | all z p ih =>
    simp [hasBound,natEq_eq_false] at hy
    by_cases hz : z=x
    · subst z
      simp only [subst,ite_true,sat]
      apply forall_congr'
      intro a
      have e : upd (upd g x (g y)) x a = upd g x a := by
        funext i
        by_cases h : i=x <;> simp [upd,h]
      rw [e]
    · simp only [subst,ite_eq_right hz,sat]
      apply forall_congr'
      intro a
      rw [ih _ hy.2]
      have e : upd (upd g z a) x (upd g z a y) = upd (upd g x (g y)) z a := by
        funext i
        by_cases h : i=z
        · subst i; simp [upd,hz]
        · simp [upd,h,hy.1]
      rw [e]

theorem sound (em : EM) (m : Models M A) (d : ND A Γ P)
    (g : Nat → M.D) (h : ∀ p ∈ Γ, sat M g p) : sat M g P := by
  induction d generalizing g with
  | ax ha => exact m _ ha _
  | hyp hp => exact h _ hp
  | weaken inc _ ih => exact ih g (fun p hp => h p (inc _ hp))
  | impI _ ih =>
    rw [sat]
    intro hp
    apply ih
    intro q hq
    cases hq with
    | head => exact hp
    | tail _ hq => exact h _ hq
  | impE _ _ f a => exact (show sat M g _ → sat M g _ from f g h) (a g h)
  | efq => simp [sat]
  | dne =>
    rename_i _ p
    simp only [sat]
    intro hh
    exact (em (sat M g p)).resolve_right hh
  | @allI _ x _ fresh _ ih =>
    rw [sat]
    intro a
    apply ih
    intro p hp
    apply (agree p _).mp (h p hp)
    intro i hi
    have n : i ≠ x := by
      intro e; subst i; rw [fresh p hp] at hi; cases hi
    simp [upd,n]
  | @allE _ x y p _ hy _ ih =>
    apply (satSub p g hy).mpr
    exact (show ∀ a, sat M (upd g x a) p from ih g h) (g y)
  | allDist => simp only [sat]; exact fun f a i => f i (a i)
  | eqRefl => simp [sat]
  | eqTrans => simp only [sat]; exact fun e f => e.symm.trans f
  | eqMemL | eqMemR => simp only [sat]; intro e; rw [e]; exact id

theorem satFresh (em : EM) (p : FOFormula) (b : Nat) (g : Nat → M.D) :
    sat M g (freshAlpha b p) ↔ sat M g p := by
  let Z : FOFormula → Prop := fun _ => False
  have h := ND.freshAlpha_iff (Ax:=Z) (Γ:=[]) b p
  have m : Models M Z := fun _ ha => False.elim ha
  exact ⟨sound em m (ND.iffER h) g (by simp), sound em m (ND.iffEL h) g (by simp)⟩

#print axioms sound

/- A separate exhaustive enumeration, including literal bottom. -/
open ConjectureMachines
def depth : FOFormula → Nat
  | .eq .. | .mem .. | .bot => 0
  | .imp p q => max (depth p) (depth q) + 1
  | .all _ p => depth p + 1

theorem depthSub (p : FOFormula) : depth (p.subst x y) = depth p := by
  induction p with
  | all z p ih => by_cases h : z=x <;> simp [subst,h,depth,ih]
  | imp p q ip iq => simp [subst,depth,ip,iq]
  | _ => rfl

theorem depthRename (p : FOFormula) (b : Nat) : depth (renameBinders p b).1 = depth p := by
  induction p generalizing b with
  | all z p ih => simp only [renameBinders,depth,depthSub,ih]
  | imp p q ip iq => simp only [renameBinders,depth,ip,iq]
  | _ => rfl

def code : FOFormula → Nat
  | .bot => cantorPair 0 0
  | .eq x y => cantorPair 1 (cantorPair x y)
  | .mem x y => cantorPair 2 (cantorPair x y)
  | .imp p q => cantorPair 3 (cantorPair (code p) (code q))
  | .all x p => cantorPair 4 (cantorPair x (code p))

def readCode : Nat → Nat → FOFormula
  | 0, _ => .bot
  | k+1, n =>
    let r := zfUnpair n
    let s := zfUnpair r.2
    match r.1 with
    | 1 => .eq s.1 s.2
    | 2 => .mem s.1 s.2
    | 3 => .imp (readCode k s.1) (readCode k s.2)
    | 4 => .all s.1 (readCode k s.2)
    | _ => .bot

def enumerate (n : Nat) := readCode (zfUnpair n).1 (zfUnpair n).2

theorem readCode_code (p : FOFormula) (k : Nat) (h : depth p < k) :
    readCode k (code p) = p := by
  induction p generalizing k with
  | imp p q ip iq =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [depth] at h
      simp [code,readCode,ip k (by omega),iq k (by omega)]
  | all x p ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [depth] at h
      simp [code,readCode,ih k (by omega)]
  | _ => cases k <;> first | omega | simp [code,readCode]

theorem exhaustive (p : FOFormula) : ∃ n, enumerate n = p := by
  refine ⟨cantorPair (depth p + 1) (code p), ?_⟩
  simp [enumerate,readCode_code p (depth p + 1) (Nat.lt_succ_self _)]

/- A functional relation on finite contexts. Its existence argument uses EM,
   and the sequence itself is kept as a relation. -/
def negative (Γ : List FOFormula) (p : FOFormula) : List FOFormula :=
  match p with
  | .all x q =>
    let Δ := (.all x q : FOFormula).not :: Γ
    (inst Δ x q).not :: Δ
  | _ => p.not :: Γ

inductive Next (A : FOFormula → Prop) (Γ : List FOFormula) (p : FOFormula) :
    List FOFormula → Prop where
  | yes : Cons A (p :: Γ) → Next A Γ p (p :: Γ)
  | no : ¬Cons A (p :: Γ) → Next A Γ p (negative Γ p)

inductive Stage (A : FOFormula → Prop) : Nat → List FOFormula → Prop where
  | init : Stage A 0 []
  | more {n Γ Δ} : Stage A n Γ → Next A Γ (enumerate n) Δ → Stage A (n+1) Δ

variable {n k : Nat} {Δ : List FOFormula}

theorem Next.unique {Θ} (h : Next A Γ P Δ) (g : Next A Γ P Θ) : Δ = Θ := by
  cases h <;> cases g <;> first | rfl | contradiction

theorem Next.inc (h : Next A Γ P Δ) : ∀ q ∈ Γ, q ∈ Δ := by
  intro q hq
  cases h with
  | yes => exact List.Mem.tail _ hq
  | no => cases P <;> simp [negative,hq]

theorem Next.safe (h : Next A Γ P Δ) (c : Cons A Γ) : Cons A Δ := by
  cases h with
  | yes hp => exact hp
  | no hp =>
    have cn := negBranch c hp
    cases P with
    | all x p => exact addWitness cn ND.hyp0
    | _ => exact cn

theorem stageExists (em : EM) (A : FOFormula → Prop) (n : Nat) : ∃ Γ, Stage A n Γ := by
  induction n with
  | zero => exact ⟨[], .init⟩
  | succ n ih =>
    obtain ⟨Γ,h⟩ := ih
    cases em (Cons A (enumerate n :: Γ)) with
    | inl y => exact ⟨_,.more h (.yes y)⟩
    | inr z => exact ⟨_,.more h (.no z)⟩

theorem Stage.unique (h : Stage A n Γ) (g : Stage A n Δ) : Γ = Δ := by
  induction h generalizing Δ with
  | init => cases g; rfl
  | more _ a ih =>
    cases g with
    | more h b => cases ih h; exact a.unique b

theorem Stage.safe (c : Cons A []) (h : Stage A n Γ) : Cons A Γ := by
  induction h with
  | init => exact c
  | more _ a ih => exact a.safe ih

theorem Stage.inc (h : Stage A n Γ) (g : Stage A k Δ) (le : n ≤ k) :
    ∀ p ∈ Γ, p ∈ Δ := by
  induction g with
  | init =>
    have e : n=0 := by omega
    subst n
    rw [h.unique .init]
    simp
  | @more k Δ Θ g a ih =>
    by_cases lt : n ≤ k
    · exact fun p hp => a.inc p (ih lt p hp)
    · have e : n=k+1 := by omega
      subst n
      rw [h.unique (.more g a)]
      exact fun _ hp => hp

def H (A : FOFormula → Prop) (p : FOFormula) := ∃ n Γ, Stage A n Γ ∧ ND A Γ p

theorem H.thm (d : ND A [] P) : H A P := ⟨0,[],.init,d⟩

theorem H.mp {Q : FOFormula} (f : H A (.imp P Q)) (a : H A P) : H A Q := by
  obtain ⟨i,G,u,b⟩ := f
  obtain ⟨j,D,v,c⟩ := a
  rcases Nat.le_total i j with h|h
  · exact ⟨_,_,v,.impE (.weaken (u.inc v h) b) c⟩
  · exact ⟨_,_,u,.impE b (.weaken (v.inc u h) c)⟩

theorem H.noBot (c : Cons A []) : ¬H A .bot := by
  rintro ⟨_,_,s,d⟩
  exact s.safe c d

theorem H.neg (em : EM) (h : ¬H A P) : H A P.not := by
  obtain ⟨i,e⟩ := exhaustive P
  obtain ⟨G,s⟩ := stageExists em A i
  subst P
  cases em (Cons A (enumerate i :: G)) with
  | inl y => exact False.elim (h ⟨_,_,.more s (.yes y), ND.hyp0⟩)
  | inr z =>
    refine ⟨_,_,.more s (.no z),.hyp ?_⟩
    cases enumerate i <;> simp [negative]

theorem H.imp (em : EM) {Q : FOFormula} : H A (.imp P Q) ↔ (H A P → H A Q) := by
  refine ⟨H.mp, fun f => ?_⟩
  cases em (H A P) with
  | inl hp =>
    obtain ⟨_,_,s,d⟩ := f hp
    exact ⟨_,_,s,.impI (ND.weaken1 d)⟩
  | inr hn =>
    obtain ⟨_,_,s,d⟩ := H.neg em hn
    exact ⟨_,_,s,.impI (.impE .efq (.impE (ND.weaken1 d) ND.hyp0))⟩

theorem H.counter (em : EM) (c : Cons A []) (hn : ¬H A (.all x P)) :
    ∃ Γ, ¬H A (inst Γ x P) := by
  obtain ⟨i,e⟩ := exhaustive (.all x P)
  obtain ⟨G,s⟩ := stageExists em A i
  cases em (Cons A ((.all x P : FOFormula) :: G)) with
  | inl y =>
    have w : Next A G (enumerate i) ((.all x P : FOFormula) :: G) := e.symm ▸ Next.yes y
    exact False.elim (hn ⟨_,_,.more s w,ND.hyp0⟩)
  | inr z =>
    have w : Next A G (enumerate i) (negative G (.all x P)) := by rw [e]; exact .no z
    let D := (.all x P : FOFormula).not :: G
    have a : H A (inst D x P).not := ⟨_,_,.more s w,ND.hyp0⟩
    exact ⟨D,fun b => H.noBot c (H.mp a b)⟩

#print axioms exhaustive
#print axioms H.counter

/- Quotient with actual identity. -/
theorem H.symm (h : H A (.eq x y)) : H A (.eq y x) := by
  obtain ⟨_,_,s,d⟩ := h
  exact ⟨_,_,s,ND.eqSymm d⟩

theorem H.trans {z : Nat} (h : H A (.eq x y)) (g : H A (.eq y z)) :
    H A (.eq x z) :=
  H.mp (H.mp (H.thm (.eqTrans y x z)) (H.symm h)) g

def names (A : FOFormula → Prop) : Setoid Nat where
  r x y := H A (.eq x y)
  iseqv := ⟨fun x => H.thm (.eqRefl x), fun h => H.symm h, fun h g => H.trans h g⟩

theorem transfer {x' y' : Nat} (a : H A (.eq x x')) (b : H A (.eq y y'))
    (h : H A (.mem x y)) : H A (.mem x' y') :=
  H.mp (H.mp (H.thm (.eqMemR _ _ _)) b)
    (H.mp (H.mp (H.thm (.eqMemL _ _ _)) a) h)

def canon (A : FOFormula → Prop) : Str where
  D := Quotient (names A)
  d := Quotient.mk (names A) 0
  E u v := Quotient.liftOn₂ u v (fun i j => H A (.mem i j))
    (fun _ _ _ _ a b => propext ⟨transfer a b, transfer (H.symm a) (H.symm b)⟩)

def g (A : FOFormula → Prop) (i : Nat) : (canon A).D := Quotient.mk (names A) i

theorem truth (em : EM) (c : Cons A []) (p : FOFormula) :
    sat (canon A) (g A) p ↔ H A p := by
  suffices h : ∀ k, ∀ q, depth q < k → (sat (canon A) (g A) q ↔ H A q) from
    h (depth p+1) p (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro q h; exact False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    intro q h
    cases q with
    | bot => exact ⟨False.elim, H.noBot c⟩
    | eq i j =>
      change Quotient.mk (names A) i = Quotient.mk (names A) j ↔ H A (.eq i j)
      exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound (show (names A).r i j from h)⟩
    | mem => rfl
    | imp p q =>
      simp only [depth] at h
      rw [sat,ih p (by omega),ih q (by omega),H.imp em]
    | all x p =>
      simp only [depth] at h
      rw [sat]
      constructor
      · intro hall
        cases em (H A (.all x p)) with
        | inl hy => exact hy
        | inr hn =>
          obtain ⟨Γ,bad⟩ := H.counter em c hn
          exfalso
          apply bad
          apply (ih _ (by simp only [inst,depthSub,freshAlpha,depthRename]; omega)).mp
          let y := witnessName Γ x p
          have hy : (freshAlpha (x+1) p).usesVar y = false :=
            usesVar_of_ge_freshVar _ (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
          apply (satSub _ _ (hasBound_eq_false_of_usesVar hy)).mpr
          exact (satFresh em _ _ _).mpr (hall (g A y))
      · intro hforall a
        change Quotient (names A) at a
        induction a using Quotient.inductionOn with
        | _ y =>
          obtain ⟨n,Γ,s,d⟩ := hforall
          have v : H A ((freshAlpha (max x y + 1) p).subst x y) :=
            ⟨_,_,s,freshElim d y⟩
          have t := (ih _ (by simp only [depthSub,freshAlpha,depthRename]; omega)).mpr v
          have u := (satSub _ _ (freshAlpha_hasBound_false _ y _ (by omega))).mp t
          exact (satFresh em _ _ _).mp u

/- Generalize over every index below the strict bound on all symbols.
   This keeps the assignment argument independent of free-name analysis. -/
def close (p : FOFormula) : Nat → FOFormula
  | 0 => p
  | n+1 => .all n (close p n)

theorem closeThm (h : A P) (n : Nat) : ND A [] (close P n) := by
  induction n with
  | zero => exact .ax h
  | succ _ ih => exact .allI (by simp) ih

theorem closedSat (p : FOFormula) (n : Nat) (g h : Nat → M.D)
    (e : ∀ i, p.usesVar i = true → n ≤ i → g i = h i)
    (d : sat M g (close p n)) : sat M h p := by
  induction n generalizing g with
  | zero => exact (agree p (fun i hi => e i hi (Nat.zero_le i))).mp d
  | succ n ih =>
    apply ih (upd g n (h n)) _ ((show ∀ a, sat M (upd g n a) (close p n) from d) (h n))
    intro i hi le
    by_cases z : i=n
    · simp [upd,z]
    · simp [upd,z,e i hi (by omega)]

theorem complete (em : EM) (c : Cons A []) : Models (canon A) A := by
  intro p hp h
  apply closedSat p p.freshVar (g A) h
  · intro i hi le
    rw [usesVar_of_ge_freshVar _ le] at hi
    cases hi
  · exact (truth em c _).mpr (H.thm (closeThm hp _))

theorem consistency_iff_model (em : EM) (A : FOFormula → Prop) :
    (¬ND A [] .bot) ↔ ∃ M, Models M A := by
  refine ⟨fun c => ⟨_,complete em c⟩, ?_⟩
  rintro ⟨M,m⟩ d
  exact sound em m d (fun _ => M.d) (by simp)

theorem five_consistency_iff_model (em : EM) :
    (¬ZFInconsistent) ↔ ∃ M, Models M ZFAx := by
  rw [← Sail.five]
  exact consistency_iff_model em ZFAx

#print axioms truth
#print axioms complete
#print axioms consistency_iff_model
#print axioms five_consistency_iff_model


/- Exact semantic shape of the five set rows, including the shadowed
   occurrences of v₁ and the use of v₀ as both seed and bound element. -/

theorem conj (em : EM) (p q : Prop) :
    ((p → q → False) → False) ↔ (p ∧ q) := by
  constructor
  · intro h
    exact ⟨(em _).resolve_right (fun np => h (fun a _ => np a)),
           (em _).resolve_right (fun nq => h (fun _ b => nq b))⟩
  · exact fun h f => f h.1 h.2

theorem someVal (em : EM) {D : Type} (p : D → Prop) :
    ((∀ a, p a → False) → False) ↔ ∃ a, p a :=
  ⟨fun h => (em _).resolve_right (fun hn => h (fun a ha => hn ⟨a,ha⟩)),
   fun ⟨a,ha⟩ f => f a ha⟩

theorem bi (p q : Prop) : ((p → q) ∧ (q → p)) ↔ (p ↔ q) :=
  ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

theorem extMeaning (em : EM) (g : Nat → M.D) :
    sat M g foAxExt ↔ ((∀ z, M.E z (g 0) ↔ M.E z (g 1)) → g 0 = g 1) := by
  simp only [foAxExt, conj em, sat, bi]
  rfl

theorem powMeaning (em : EM) (g : Nat → M.D) :
    sat M g foAxPow ↔ ∃ b, ∀ u, (∀ z, M.E z u → M.E z (g 0)) → M.E u b := by
  simp only [foAxPow, someVal em, sat]
  rfl

theorem uniMeaning (em : EM) (g : Nat → M.D) :
    sat M g foAxUni ↔ ∃ b, ∀ u, (∃ z, M.E u z ∧ M.E z (g 0)) → M.E u b := by
  simp only [foAxUni, someVal em, conj em, sat]
  rfl

theorem infMeaning (em : EM) (g : Nat → M.D) :
    sat M g foAxInf ↔ ∃ b, M.E (g 0) b ∧
      ∀ t, M.E t b → ∃ s, M.E s b ∧ ∀ z, M.E z s ↔ z = t := by
  simp only [foAxInf, foAxInfSingleton, someVal em, conj em, sat, bi]
  rfl

def rel (M : Str) (g : Nat → M.D) (p : FOFormula) (t u : M.D) :=
  ∀ i, sat M (upd (upd (upd g 3 t) 2 u) 1 i) p

theorem shieldL (g : Nat → M.D) (p : FOFormula) (t b u : M.D) :
    (∀ i, sat M (upd (upd (upd (upd g 3 t) 1 b) 2 u) 1 i) p) ↔ rel M g p t u := by
  apply forall_congr'
  intro i
  have h : upd (upd (upd (upd g 3 t) 1 b) 2 u) 1 i =
      upd (upd (upd g 3 t) 2 u) 1 i := by
    funext j
    by_cases e : j=1 <;> simp [upd,e]
  rw [h]

theorem shieldR (g : Nat → M.D) (p : FOFormula) (t b u : M.D) :
    (∀ i, sat M (upd (upd (upd (upd g 1 b) 2 u) 3 t) 1 i) p) ↔ rel M g p t u := by
  apply forall_congr'
  intro i
  have h : upd (upd (upd (upd g 1 b) 2 u) 3 t) 1 i =
      upd (upd (upd g 3 t) 2 u) 1 i := by
    funext j
    by_cases e : j=1
    · simp [upd,e]
    by_cases f : j=2 <;> simp [upd,e,f]
  rw [h]

theorem repMeaning (em : EM) (g : Nat → M.D) (p : FOFormula) :
    sat M g (foAxRep p) ↔
      ((∀ t, ∃ b, ∀ u, rel M g p t u → u=b) →
        ∃ b, ∀ u, M.E u b ↔ ∃ t, M.E t (g 0) ∧ rel M g p t u) := by
  simp only [foAxRep, foAxRepRhs, someVal em, conj em, sat, bi, shieldL, shieldR]
  rfl

#print axioms extMeaning
#print axioms powMeaning
#print axioms uniMeaning
#print axioms infMeaning
#print axioms repMeaning

end OrdinaryReview
