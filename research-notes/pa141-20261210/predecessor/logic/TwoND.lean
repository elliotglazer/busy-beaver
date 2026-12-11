module

public import TwoAxioms

/-!
# Natural deduction compiler for two-sorted empty columns, adjunction and separation

Deriv is a first-order proof system with source-language formation and hygiene
checks. Its constructors mention no native formulas or native proof predicates.
The compiler yields the open implication chain and in particular a native
refutation from a source refutation.
-/

@[expose] public section
namespace ConjectureMachines.Zf173.Logic.Two

open FOFormula

inductive Deriv : List FOFormula → FOFormula → Prop where
  | ax {Γ φ} : Ax φ → Deriv Γ φ
  | hyp {Γ φ} : Form φ → φ ∈ Γ → Deriv Γ φ
  | weaken {Γ Δ φ} : (∀ ψ, ψ ∈ Γ → ψ ∈ Δ) → Deriv Γ φ → Deriv Δ φ
  | impI {Γ φ ψ} : Form φ → Deriv (φ :: Γ) ψ → Deriv Γ (.imp φ ψ)
  | impE {Γ φ ψ} : Deriv Γ (.imp φ ψ) → Deriv Γ φ → Deriv Γ ψ
  | efq {Γ φ} : Form φ → Deriv Γ (.imp .bot φ)
  | dne {Γ φ} : Form φ → Deriv Γ (.imp (.not (.not φ)) φ)
  | allI {Γ x φ} : (∀ ψ ∈ Γ, ψ.hasFree x = false) → Deriv Γ φ → Deriv Γ (.all x φ)
  | allE {Γ x y φ} : tag x = tag y → φ.hasBound y = false →
      Deriv Γ (.all x φ) → Deriv Γ (φ.subst x y)
  | allFresh {Γ x y φ} : tag x = tag y → Deriv Γ (.all x φ) → Deriv Γ (instanceAt x y φ)
  | allSelf {Γ x φ} : Deriv Γ (.all x φ) → Deriv Γ φ
  | allDist {Γ x φ ψ} : Form φ → Form ψ →
      Deriv Γ (.imp (.all x (.imp φ ψ)) (.imp (.all x φ) (.all x ψ)))
  | rename {Γ φ} (B : Nat) : Form φ → Deriv Γ (.iff φ (clean B φ))
  | eqRefl {Γ} (x : Nat) : Deriv Γ (.eq x x)
  | eqTrans {Γ x y z} : tag x = tag y → tag x = tag z →
      Deriv Γ (.imp (.eq x y) (.imp (.eq x z) (.eq y z)))
  | eqMemL {Γ x y z} : tag x = tag y → tag x ≠ tag z →
      Deriv Γ (.imp (.eq x y) (.imp (.mem x z) (.mem y z)))
  | eqMemR {Γ x y z} : tag x = tag y → tag z ≠ tag x →
      Deriv Γ (.imp (.eq x y) (.imp (.mem z x) (.mem z y)))
  | eqCongr {Γ x y φ} : Form φ → tag x = tag y → φ.hasBound y = false →
      Deriv Γ (.imp (.eq x y) (.iff φ (φ.subst x y)))

def Prov (Γ : List FOFormula) (φ : FOFormula) := cGB2ProvL (Γ.map tr) (tr φ)

theorem mapped_stable {x : Nat} {Γ : List FOFormula} (hf : ∀ φ ∈ Γ, φ.hasFree x = false) :
    ∀ c ∈ Γ.map tr, OldCGB2Proof (cI c (cQ (lab x) c)) := by
  intro c hc
  obtain ⟨φ,hφ,rfl⟩ := List.mem_map.mp hc
  exact stable (hf φ hφ)

theorem mapped_mono {Γ Δ : List FOFormula} (h : ∀ φ ∈ Γ, φ ∈ Δ) :
    ∀ c ∈ Γ.map tr, c ∈ Δ.map tr := by
  intro c hc
  obtain ⟨φ,hφ,rfl⟩ := List.mem_map.mp hc
  exact List.mem_map.mpr ⟨φ,h φ hφ,rfl⟩

theorem eqTrans_proof {x y : Nat} (z : Nat) (h : tag x = tag y) :
    OldCGB2Proof (tr (.imp (.eq x y) (.imp (.eq x z) (.eq y z)))) := by
  simp only [tr, ← h]
  exact gb2_cComp (gb2_cColSym _ _ _) (gb2_cColTrans _ _ _ _)

theorem eqMemL_proof {x y : Nat} (z : Nat) (h : tag x = tag y) :
    OldCGB2Proof (tr (.imp (.eq x y) (.imp (.mem x z) (.mem y z)))) := by
  simp only [tr, ← h]
  exact gb2_cColMemLeft _ _ _ _ _ (tag_ne_lab _ _) (tag_ne_lab _ _)

theorem eqMemR_proof {x y : Nat} (z : Nat) (h : tag x = tag y) :
    OldCGB2Proof (tr (.imp (.eq x y) (.imp (.mem z x) (.mem z y)))) := by
  simp only [tr, ← h]
  exact gb2_cColMemRight _ _ _ _ _

theorem Deriv.correct {Γ : List FOFormula} {φ : FOFormula} (d : Deriv Γ φ) :
    Form φ ∧ Prov Γ φ := by
  induction d with
  | ax h => exact ⟨h.form, cGB2ProvL_of_proof h.compile⟩
  | hyp h hΓ => exact ⟨h, cGB2ProvL_mem (List.mem_map.mpr ⟨_,hΓ,rfl⟩)⟩
  | weaken hs _ ih => exact ⟨ih.1, cGB2ProvL_mono (mapped_mono hs) ih.2⟩
  | impI hp _ ih => exact ⟨⟨hp,ih.1⟩, cGB2ProvL_imp_intro ih.2⟩
  | impE _ _ ih ik => exact ⟨ih.1.2, cGB2ProvL_mp ih.2 ik.2⟩
  | efq hp => exact ⟨⟨trivial,hp⟩, cGB2ProvL_of_proof (gb2_cExFalso _)⟩
  | dne hp => exact ⟨⟨hp.not.not,hp⟩, cGB2ProvL_of_proof (gb2_cDne _)⟩
  | allI hf _ ih => exact ⟨ih.1, cGB2ProvL_gen_vac _ (mapped_stable hf) ih.2⟩
  | @allE Γ x y φ hs hb _ ih =>
    have hp : Form φ := ih.1
    exact ⟨hp.subst hs, cGB2ProvL_mp (cGB2ProvL_of_proof (specialize hp hs hb)) ih.2⟩
  | @allFresh Γ x y φ hs _ ih =>
    have hp : Form φ := ih.1
    exact ⟨(clean_form y hp).subst hs, cGB2ProvL_mp (cGB2ProvL_of_proof (specialize_clean hp hs)) ih.2⟩
  | allSelf _ ih => exact ⟨ih.1, cGB2ProvL_mp (cGB2ProvL_of_proof (gb2_cT _ _ (pure_tr _))) ih.2⟩
  | allDist hp hq => exact ⟨⟨⟨hp,hq⟩, hp,hq⟩, cGB2ProvL_of_proof (dist _ _ _)⟩
  | rename B hp => exact ⟨hp.iff (clean_form B hp), cGB2ProvL_of_proof (clean_iff B hp)⟩
  | eqRefl x => exact ⟨rfl, cGB2ProvL_of_proof (gb2_cColRefl _ _)⟩
  | eqTrans h k => exact ⟨⟨h,k,h.symm.trans k⟩, cGB2ProvL_of_proof (eqTrans_proof _ h)⟩
  | eqMemL h k =>
    exact ⟨⟨h,k,fun e => k (h.trans e)⟩, cGB2ProvL_of_proof (eqMemL_proof _ h)⟩
  | eqMemR h k =>
    exact ⟨⟨h,k,fun e => k (e.trans h.symm)⟩, cGB2ProvL_of_proof (eqMemR_proof _ h)⟩
  | eqCongr hp h hb => exact ⟨⟨h,hp.iff (hp.subst h)⟩, cGB2ProvL_of_proof (congr hp h hb)⟩

theorem Deriv.form {Γ : List FOFormula} {φ : FOFormula} (d : Deriv Γ φ) :
    Form φ := d.correct.1

theorem Deriv.compile {Γ : List FOFormula} {φ : FOFormula} (d : Deriv Γ φ) :
    cGB2ProvL (Γ.map tr) (tr φ) := d.correct.2

theorem refutation (d : Deriv [] .bot) : OldCGB2Inconsistent := d.compile

#print axioms Deriv.compile
#print axioms refutation
end ConjectureMachines.Zf173.Logic.Two
