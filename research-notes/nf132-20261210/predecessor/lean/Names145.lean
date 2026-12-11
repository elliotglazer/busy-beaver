import Interface
import NFBase145

namespace Forward
open NFUCut Quine.Pure ConNF.NF
namespace Names

def width : Fml → Nat
  | .eq x y | .mem x y => max (x+1) (y+1)
  | .set x => x+1
  | .and p q => max (width p) (width q)
  | .neg p | .all _ p => width p

def enter (b : Nat → Nat) (k i : Nat) := if i=k then 0 else b i + 1

def toFm (σ : Nat → Nat) (b : Nat → Nat) : Fml → Fm
  | .eq x y => .eq (b x) (b y)
  | .mem x y => .mem (b x) (b y)
  | .set x => .eq (b x) (b x)
  | .and p q => .and (toFm σ b p) (toFm σ b q)
  | .neg p => .neg (toFm σ b p)
  | .all k p => .all (σ k) (toFm σ (enter b k) p)

def Tracks {U : Type} (n : Nat) (b : Nat → Nat) (l : List U) (z : Nat → U) :=
  ∀ i, i<n → l[b i]? = some (z i)

variable {U V : Type} {n : Nat} {b : Nat → Nat} {l : List U} {z : Nat → U}
theorem Tracks.bind (d : Tracks n b l z) (k : Nat) (a : U) :
    Tracks n (enter b k) (a::l) (Function.update z k a) := by
  intro i h
  by_cases e : i=k
  · simp [e,enter]
  · simp [enter,e,d i h]

theorem Tracks.same (d : Tracks n b l z) (k : Nat) :
    Tracks n (enter b k) (z k::l) z := by
  have e : Function.update z k (z k) = z := by
    funext i
    by_cases h : i=k <;> simp [h]
  simpa only [e] using d.bind k (z k)

theorem Tracks.small (d : Tracks n b l z) {m : Nat} (h : m ≤ n) : Tracks m b l z :=
  fun i e => d i (Nat.lt_of_lt_of_le e h)

theorem start (n : Nat) (z : Nat → U) : Tracks n id ((List.range n).map z) z := by
  intro i h
  simp [h]

theorem typed (σ : Nat → Nat) (p : Fml) (h : p.strat σ = true) {Γ : List Nat}
    (v : Tracks (width p) b Γ σ) : Strat Γ (toFm σ b p) := by
  induction p generalizing b Γ with
  | mem x y =>
    have e : σ y = σ x+1 := by simpa [Fml.strat] using h
    exact ⟨σ x,v x (by simp [width];omega), (v y (by simp [width];omega)).trans (congrArg some e)⟩
  | eq x y =>
    have e : σ x = σ y := by simpa [Fml.strat] using h
    exact ⟨σ x,v x (by simp [width];omega), (v y (by simp [width];omega)).trans (congrArg some e.symm)⟩
  | set x => exact ⟨σ x,v x (by simp [width]),v x (by simp [width])⟩
  | neg _ ih => exact ih h v
  | and p q a c =>
    have e := Bool.and_eq_true_iff.mp h
    exact ⟨a e.1 (v.small (Nat.le_max_left _ _)), c e.2 (v.small (Nat.le_max_right _ _))⟩
  | all k _ ih => exact ih h (v.same k)

theorem sat (σ : Nat → Nat) (m : V → V → Prop) (p : Fml) (h : noTag p)
    {a : List V} {z : Nat → V} (v : Tracks (width p) b a z) :
    ConNF.NF.Sat m (toFm σ b p) a ↔ NFUCut.Sat m (fun _ => False) p z := by
  induction p generalizing b a z with
  | mem x y =>
    have hx := v x (by simp [width];omega)
    have hy := v y (by simp [width];omega)
    simp [ConNF.NF.Sat,NFUCut.Sat,toFm,hx,hy]
  | eq x y =>
    have hx := v x (by simp [width];omega)
    have hy := v y (by simp [width];omega)
    simp [ConNF.NF.Sat,NFUCut.Sat,toFm,hx,hy]
  | set _ => exact False.elim h
  | neg _ ih => exact not_congr (ih h v)
  | and p q ih jh =>
    exact and_congr (ih h.1 (v.small (Nat.le_max_left _ _))) (jh h.2 (v.small (Nat.le_max_right _ _)))
  | all k _ ih => exact forall_congr' fun x => ih h (v.bind k x)

theorem pure {m : V → V → Prop} (H : IsNF V m) :
    Nonempty V ∧ Extensional m ∧ Comprehension m := by
  obtain ⟨u,_⟩ := H.comprehension 0 [] (.eq 0 0) ⟨0,rfl,rfl⟩ [] rfl
  refine ⟨⟨u⟩,H.ext,?_⟩
  intro σ p k h t e
  have w := typed σ p t ((start (width p) σ).same k)
  obtain ⟨s,g⟩ := H.comprehension _ _ _ w ((List.range (width p)).map e) (by simp)
  exact ⟨s,fun x => (g x).trans (sat σ m p h ((start (width p) e).bind k x))⟩
end Names

/-- The missing upstream theorem. In NFUInterpretsNFEq.lean use the fixed
    formulas nfDom and nfEps, with the assignment for dmem at slot 103. -/
def ArchiveTransfer : Prop :=
  ∃ dom eps : Fml, ∀ {V : Type} [Nonempty V] (M : Model V) [Fact M.Infinity],
    let W := {x : V // NFUCut.Sat M.mem M.isSet dom (fun _ => x)}
    IsNF W (fun x y => NFUCut.Sat M.mem M.isSet eps (Function.update (fun _ => x.val) 103 y.val))

#print axioms Names.pure
end Forward
