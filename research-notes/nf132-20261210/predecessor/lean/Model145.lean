import Algebra145
import NFBase145
import Gate45

namespace Quine.Pure
variable {V : Type} [Nonempty V] (m : V → V → Prop)
    (ext : Extensional m) (comp : Comprehension m)

-- Any preassigned common off-diagonal value n works.
include m ext comp in
theorem cascade145 (n : V) :
    ∃ a : Cascade.Algebra V, a.n=n ∧ a.Collection :=
  let N := Quine.Fresh.pure (cut m ext comp) (fun _ => trivial)
  ⟨N.shift.algebra145 n,rfl,N.shift.collection145 n⟩

include m ext comp in
theorem gate145 : ¬ Gate45.Generated 2 := by
  obtain ⟨a,_,c⟩ := cascade145 m ext comp (Classical.arbitrary V)
  exact Gate45.sound a c

theorem noModel145 (h : Gate45.Generated 2) :
    ¬∃ A : Type, Nonempty A ∧ ∃ r : A → A → Prop, Extensional r ∧ Comprehension r := by
  rintro ⟨A,ne,r,e,c⟩
  exact gate145 r e c h

#check @cascade145
#check @gate145
#print axioms cascade145
#print axioms gate145
#print axioms noModel145
end Quine.Pure
