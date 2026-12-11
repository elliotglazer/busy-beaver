import SPAInterface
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

namespace CodeKit
variable (k : CodeKit M)

theorem isPure (a : A) (ha : k.clean a) : cPureMemA a = 1 := by
  have hd : PADef1 (fun c : A => k.clean c → cPureMemA c = 1) :=
    paDef_imp (k.defClean (paFun_proj (0 : Fin 1)))
      (paDef_eq (paFun_cPureMemA (paFun_proj (0 : Fin 1))) (paFun_const 1))
  refine codeA_induction hd ?_ ?_ ?_ ?_ ?_ a ha
  · intro c hc hs
    rcases (k.cleanSmall hc).mp hs with rfl | rfl
    · exact cPureMemA_zero
    · exact cPureMemA_cFA
  · intro b c ib ic h
    obtain ⟨hb,hc⟩ := (k.cleanI b c).mp h
    exact (cPureMemA_cIA b c).mpr ⟨ib hb,ic hc⟩
  · intro x c ic h
    rw [cPureMemA_cQA]; exact ic ((k.cleanQ x c).mp h)
  · intro x y _; exact cPureMemA_cMA x y
  · intro x y h; exact (k.cleanE x y h).elim

theorem nfOfUnused (v a : A) (ha : k.clean a) (hv : cUsesVarA v a = 0) : k.nf v a := by
  have hd : PADef1 (fun c : A => k.clean c → cUsesVarA v c = 0 → k.nf v c) :=
    paDef_imp (k.defClean (paFun_proj (0 : Fin 1)))
      (paDef_imp (paDef_eq (paFun_cUsesVarA (paFun_const v) (paFun_proj (0 : Fin 1))) (paFun_const 0))
        (k.defNf (paFun_const v) (paFun_proj (0 : Fin 1))))
  refine codeA_induction hd ?_ ?_ ?_ ?_ ?_ a ha hv
  · intro c hc _ _; exact k.nfSmall v hc
  · intro b c ib ic h g
    obtain ⟨hb,hc⟩ := (k.cleanI b c).mp h
    obtain ⟨vb,vc⟩ := (cUsesVarA_cIA v b c).mp g
    exact (k.nfI v b c).mpr ⟨ib hb vb,ic hc vc⟩
  · intro x c ic h g
    exact (k.nfQ v x c).mpr (.inr (ic ((k.cleanQ x c).mp h) ((cUsesVarA_cQA v x c).mp g).2))
  · intro x y _ g; exact (k.nfM v x y).mpr ((cUsesVarA_cMA v x y).mp g)
  · intro x y h; exact (k.cleanE x y h).elim

theorem renFacts (x t a : A) (ha : k.clean a) (ht : a < t) :
    k.clean (k.ren x t a) ∧ k.depth (k.ren x t a) = k.depth a := by
  have pc := paFun_proj (M := M) (0 : Fin 1)
  have pr := k.defRen (paFun_const x) (paFun_const t) pc
  have hd : PADef1 (fun c : A => k.clean c → c < t →
      k.clean (k.ren x t c) ∧ k.depth (k.ren x t c) = k.depth c) :=
    paDef_imp (k.defClean pc) (paDef_imp (paDef_lt pc (paFun_const t))
      (paDef_and (k.defClean pr) (paDef_eq (k.defDepth pr) (k.defDepth pc))))
  refine codeA_induction hd ?_ ?_ ?_ ?_ ?_ a ha ht
  · intro c hc h _
    rw [k.renSmall x t hc]; exact ⟨h,rfl⟩
  · intro b c ib ic h g
    obtain ⟨hb,hc⟩ := (k.cleanI b c).mp h
    obtain ⟨cb,db⟩ := ib hb (lt_trans (left_lt_cIP b c) g)
    obtain ⟨cc,dc⟩ := ic hc (lt_trans (right_lt_cIP b c) g)
    rw [k.renI,k.depthI,k.depthI,db,dc,k.cleanI]; exact ⟨⟨cb,cc⟩,rfl⟩
  · intro z c ic h g
    rw [k.renQ]; split
    · exact ⟨h,rfl⟩
    · obtain ⟨cc,dc⟩ := ic ((k.cleanQ z c).mp h) (lt_trans (body_lt_cQP z c) g)
      rw [k.depthQ,k.depthQ,k.cleanQ,dc]; exact ⟨cc,rfl⟩
  · intro i j h g
    have hij := (k.cleanM i j).mp h
    have hit := ne_of_lt (lt_trans (left_lt_cMP i j) g)
    have hjt := ne_of_lt (lt_trans (right_lt_cMP i j) g)
    rw [k.renM,k.cleanM,k.depthM,k.depthM]
    refine ⟨?_,rfl⟩
    by_cases hi : i = x
    · have hj : j ≠ x := fun e => hij (hi.trans e.symm)
      rw [ite_eq_left hi,ite_eq_right hj]; exact hjt.symm
    · rw [ite_eq_right hi]; split
      · exact hit
      · exact hij
  · intro i j h; exact (k.cleanE i j h).elim

theorem renNf (x t v a : A) (ha : k.clean a) (hvt : v ≠ t) (hv : v = x ∨ k.nf v a) :
    k.nf v (k.ren x t a) := by
  have pc := paFun_proj (M := M) (0 : Fin 1)
  have hd : PADef1 (fun c : A => k.clean c → (v = x ∨ k.nf v c) → k.nf v (k.ren x t c)) :=
    paDef_imp (k.defClean pc) (paDef_imp
      (paDef_or (paDef_eq (paFun_const v) (paFun_const x)) (k.defNf (paFun_const v) pc))
      (k.defNf (paFun_const v) (k.defRen (paFun_const x) (paFun_const t) pc)))
  refine codeA_induction hd ?_ ?_ ?_ ?_ ?_ a ha hv
  · intro c hc _ _; rw [k.renSmall x t hc]; exact k.nfSmall v hc
  · intro b c ib ic h g
    obtain ⟨hb,hc⟩ := (k.cleanI b c).mp h
    rw [k.nfI] at g
    rw [k.renI,k.nfI]
    exact ⟨ib hb (g.imp_right And.left),ic hc (g.imp_right And.right)⟩
  · intro z c ic h g
    rw [k.nfQ] at g
    rw [k.renQ]
    by_cases hvz : v = z
    · split <;> exact (k.nfQ _ _ _).mpr (.inl hvz)
    have g' := g.imp_right (fun w => w.resolve_left hvz)
    split
    · next hz => exact (k.nfQ _ _ _).mpr (.inr (g'.resolve_left (fun e => hvz (e.trans hz.symm))))
    · exact (k.nfQ _ _ _).mpr (.inr (ic ((k.cleanQ _ _).mp h) g'))
  · intro i j _ g
    rw [k.nfM] at g
    rw [k.renM,k.nfM]
    have aux : ∀ u, (v=x ∨ v ≠ u) → v ≠ (if u=x then t else u) := by
      intro u hu; split
      · exact hvt
      · next he => intro e; exact he (e.symm.trans (hu.resolve_right (fun h => h e)))
    exact ⟨aux i (g.imp_right And.left),aux j (g.imp_right And.right)⟩
  · intro i j h; exact (k.cleanE i j h).elim

end CodeKit
#print axioms CodeKit.renFacts
#print axioms CodeKit.renNf
end SPA
