import Ops145
import Infinity145
import Names145

namespace Forward
open NFUCut Quine.Pure
open Rising145

/-- The model comes from a quotient of the actual positive-code algebra. -/
theorem realized145 (no : ¬Gate45.Generated 2) :
    ∃ w : Stage Loose.sig, ∃ z : ∀ a b, Rising.Split Loose.sig w.rel a b,
      ∃ _ : Nonempty w.cong.Space, (w.ops z).nfu.Infinity := by
  obtain ⟨w,z⟩ := Gate45.universal no
  letI : Nonempty w.cong.Space := ⟨(w.ops z).yes⟩
  exact ⟨w,z,inferInstance,(w.ops z).infinity⟩

/-- Unconditional implication into NFU with Frege Infinity. -/
theorem nfui145 (no : ¬Gate45.Generated 2) :
    ∃ V : Type, ∃ _ : Nonempty V, ∃ M : Model V, M.Infinity := by
  obtain ⟨w,z,ne,h⟩ := realized145 no
  exact ⟨_,ne,(w.ops z).nfu,h⟩

/-- Expose the fixed interpretation and its de Bruijn schema before translation. -/
theorem isNF145 (bridge : ArchiveTransfer) (no : ¬Gate45.Generated 2) :
    ∃ W : Type, ∃ m : W → W → Prop, ConNF.NF.IsNF W m := by
  obtain ⟨dom,eps,F⟩ := bridge
  obtain ⟨V,ne,M,inf⟩ := nfui145 no
  letI : Fact M.Infinity := ⟨inf⟩
  exact ⟨_,_,F M⟩

theorem pure145 (bridge : ArchiveTransfer) (no : ¬Gate45.Generated 2) :
    ∃ V : Type, Nonempty V ∧ ∃ m : V → V → Prop, Extensional m ∧ Comprehension m := by
  obtain ⟨W,m,F⟩ := isNF145 bridge no
  obtain ⟨ne,e,c⟩ := Names.pure F
  exact ⟨W,ne,m,e,c⟩

#check @realized145
#check @nfui145
#check @isNF145
#check @pure145
#print axioms realized145
#print axioms nfui145
#print axioms isNF145
#print axioms pure145
end Forward
