import Weak143
import Forward145

/-! Client of the positive-argument result. The older calculus supplies
the enumeration and its surjectivity proof. Its generation predicate and
its completeness theorem are unnecessary. -/
namespace Weak
open Rising Rising145 NFUCut Quine.Pure
variable {r : Nat → Nat → Prop} (v : Raw r) (no : ¬r 0 1)
include v no

theorem universal :
    ∃ w : Stage Loose.sig, ∀ a b, Split Loose.sig w.rel a b := by
  obtain ⟨U,c,e,sep,_⟩ := finite v no []
  let w : Stage Loose.sig := ⟨U,c,e,sep⟩
  exact ⟨w.union Gate45.pairAt,w.total Gate45.pairAt Gate45.covers⟩

theorem nfui :
    ∃ V : Type, ∃ _ : Nonempty V, ∃ M : Model V, M.Infinity := by
  obtain ⟨w,z⟩ := universal v no
  let A := w.ops z
  letI : Nonempty w.cong.Space := ⟨A.yes⟩
  exact ⟨_,inferInstance,A.nfu,A.infinity⟩

theorem pure (bridge : Forward.ArchiveTransfer) :
    ∃ V : Type, Nonempty V ∧ ∃ m : V → V → Prop, Extensional m ∧ Comprehension m := by
  obtain ⟨dom,eps,F⟩ := bridge
  obtain ⟨V,ne,M,inf⟩ := nfui v no
  letI : Fact M.Infinity := ⟨inf⟩
  obtain ⟨ne,e,c⟩ := Forward.Names.pure (F M)
  exact ⟨_,ne,_,e,c⟩

#check @universal
#check @nfui
#check @pure
#print axioms universal
#print axioms nfui
#print axioms pure
end Weak
