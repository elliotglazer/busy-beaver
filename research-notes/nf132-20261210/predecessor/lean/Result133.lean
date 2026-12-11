import Ready133
import Correspondence
import Model145
import WeakModels143
import Gate42

namespace Blank133
def Halt : Prop := ∃ t : Nat, (Boot.run t ⟨0,0,0,0⟩).q = 133
theorem exact_run : Halt ↔ Gate42.Generated 2 :=
  Micro.packed133.trans Firn133.reaches

def HasPure : Prop :=
  ∃ V : Type, Nonempty V ∧ ∃ m : V → V → Prop,
       Quine.Pure.Extensional m ∧ Quine.Pure.Comprehension m
def HasNamed : Prop :=
  ∃ V : Type, ∃ m : V → V → Prop, ConNF.NF.IsNF V m
theorem no_halt (h : HasPure) : ¬Halt := by
  obtain ⟨_,ne,r,e,c⟩ := h
  obtain ⟨a,_,ha⟩ := Quine.Pure.cascade145 r e c (Classical.arbitrary _)
  exact fun p => Gate42.sound a ha (exact_run.mp p)
theorem named_no_halt (h : HasNamed) : ¬Halt := by
  obtain ⟨V,r,hr⟩ := h
  obtain ⟨ne,e,c⟩ := Forward.Names.pure hr
  exact no_halt ⟨V,ne,r,e,c⟩
theorem nfui (h : ¬Halt) :
    ∃ V : Type, ∃ _ : Nonempty V, ∃ M : NFUCut.Model V, M.Infinity :=
  Weak.nfui Gate42.rows (fun p => h (exact_run.mpr p))
theorem pure_iff (bridge : Forward.ArchiveTransfer) : ¬Halt ↔ HasPure :=
  ⟨fun h => Weak.pure Gate42.rows (fun p => h (exact_run.mpr p)) bridge, no_halt⟩
theorem named_iff (bridge : Forward.ArchiveTransfer) : ¬Halt ↔ HasNamed :=
  by
    refine ⟨?_,named_no_halt⟩
    intro h
    obtain ⟨_,_,f⟩ := bridge
    obtain ⟨V,ne,M,inf⟩ := nfui h
    letI : Fact M.Infinity := ⟨inf⟩
    exact ⟨_,_,f M⟩

#print axioms exact_run
#print axioms no_halt
#print axioms named_no_halt
#print axioms nfui
#print axioms pure_iff
#print axioms named_iff
end Blank133
