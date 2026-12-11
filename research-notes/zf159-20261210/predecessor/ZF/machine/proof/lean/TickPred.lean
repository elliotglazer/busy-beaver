import TickBase

open FirstOrder FirstOrder.Language
open ZfcIndependentTm.Sigma1
open ConjectureMachines.Semantics.PA ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173
namespace Tick166
variable {M : Type} [PAStructure M] [PAModel M]
local notation "A" => PAM M
noncomputable section

def Stop (b : A → A → Prop) (c w L : A) : Prop :=
  w = 0 ∨ ∃ n, c < n ∧ n ≤ c + L ∧ b n 0

def Fast (b : A → A → Prop) (p L : A) : Prop :=
  ∀ c w, w ≤ p → b c w → Stop b c w L

def Near (b : A → A → Prop) (m i p : A) : Prop :=
  ∀ c w j, j ≤ 4*m → w+j = p → b c w → 2*i < j ∧ Stop b c w (m+i)

def Inv (b : A → A → Prop) (m i : A) : Prop :=
  ∃ p, 4*m ≤ p ∧ Fast b p (m+3*i) ∧ Near b m i p

def Clear (b : A → A → Prop) (p : A) : Prop := ∀ c, ¬ b c p

variable {b : PAM M → PAM M → Prop}

theorem dStop (db : Rel b) {f g L : A → A}
    (df : DefinableFun1 A f) (dg : DefinableFun1 A g) (dl : DefinableFun1 A L) :
    Definable1 A (fun x => Stop b (f x) (g x) (L x)) := by
  unfold Stop
  refine (Definable1.eq_const_right dg).or (dEx ?_)
  exact (dLt (df.comp dF) dS).and
    ((dLe dS ((dAdd df dl).comp dF)).and (db dS (DefinableFun1.const 0)))

theorem dFast (db : Rel b) {p L : A → A}
    (dp : DefinableFun1 A p) (dl : DefinableFun1 A L) :
    Definable1 A (fun x => Fast b (p x) (L x)) := by
  unfold Fast
  apply dAll
  apply dAll
  exact (dLe dS ((dp.comp dF).comp dF)).imp
    ((db (dS.comp dF) dS).imp (dStop db (dS.comp dF) dS ((dl.comp dF).comp dF)))

theorem dNear (db : Rel b) (m : A) {i p : A → A}
    (di : DefinableFun1 A i) (dp : DefinableFun1 A p) :
    Definable1 A (fun x => Near b m (i x) (p x)) := by
  unfold Near
  apply dAll
  apply dAll
  apply dAll
  have di' := ((di.comp dF).comp dF).comp dF
  have dp' := ((dp.comp dF).comp dF).comp dF
  refine (dLe dS (DefinableFun1.const (4*m))).imp ?_
  refine (Definable1.eq_funs (dAdd (dS.comp dF) dS) dp').imp ?_
  refine (db ((dS.comp dF).comp dF) (dS.comp dF)).imp ?_
  exact (dLt (dMul (DefinableFun1.const 2) di') dS).and
    (dStop db ((dS.comp dF).comp dF) (dS.comp dF) (dAdd (DefinableFun1.const m) di'))

theorem dInv (db : Rel b) (m : A) : Definable1 A (Inv b m) := by
  unfold Inv
  apply dEx
  exact (dLe (DefinableFun1.const (4*m)) dS).and
    ((dFast db dS (dAdd (DefinableFun1.const m) (dMul (DefinableFun1.const 3) dF))).and
      (dNear db m dF dS))

theorem dGap (db : Rel b) (p : A) :
    Definable1 A (fun j => ∀ c, 0 < c → c+j = p → ¬ b c 0) := by
  apply dAll
  exact (dLt (DefinableFun1.const 0) dS).imp
    ((Definable1.eq_const_right (dAdd dS dF)).imp (db dS (DefinableFun1.const 0)).not)

end
end Tick166
