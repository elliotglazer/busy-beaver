import Cryptids.Semantics.Zf173.NDToZF
import Cryptids.Semantics.Zf173.ZFDecode
open ConjectureMachines ConjectureMachines.Zf173.Logic ConjectureMachines.Semantics.Zf173
namespace Sail
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

theorem sameInterp (p : FOFormula) : p.interp .eq .mem = p := by
  induction p <;> simp_all [FOFormula.interp]

theorem self (h : ZFInconsistent) : ND ZFAx [] (.mem 0 0) := by
  have r : ND ZFAx [] ((decodeZF (zfMem 0 0)).interp .eq .mem) := by
    refine zfProvable_interp_to_nd .eq .mem ?_ ?_ (fun x => .eqRefl x) ?_
      (fun x y z => .eqTrans x y z) (fun x y z => .eqMemL x y z)
      (fun x y z => .eqMemR x y z) ?_ ?_ ?_ ?_ ?_ h
    · intro v x y a b
      simp [FOFormula.hasFree,natEq_false_of_ne a,natEq_false_of_ne b]
    · intro v x y a b
      simp [FOFormula.hasFree,natEq_false_of_ne a,natEq_false_of_ne b]
    · intro x y
      refine ND.exI (y:=y) rfl rfl ?_
      simp [FOFormula.subst]
      exact .eqRefl y
    · simp only [sameInterp,axExt,decodeZF_zfImp,decodeZF_zfAll,decodeZF_zfAnd,
        decodeZF_zfMem,decodeZF_zfEq]
      exact .ax .ext
    · intro p
      simp only [sameInterp,axRep,axRepRhs,decodeZF_zfImp,decodeZF_zfAll,decodeZF_zfAnd,
        decodeZF_zfMem,decodeZF_zfEq,decodeZF_zfEx]
      exact .ax (.rep (decodeZF p))
    · simp only [sameInterp,axPow,decodeZF_zfImp,decodeZF_zfAll,decodeZF_zfMem,decodeZF_zfEx]
      exact .ax .pow
    · simp only [sameInterp,axUni,decodeZF_zfAnd,decodeZF_zfImp,decodeZF_zfAll,decodeZF_zfMem,decodeZF_zfEx]
      exact .ax .uni
    · simp only [sameInterp,axInf,axInfSingleton,decodeZF_zfImp,decodeZF_zfAll,decodeZF_zfAnd,
        decodeZF_zfMem,decodeZF_zfEq,decodeZF_zfEx]
      exact .ax .inf
  simpa only [sameInterp,decodeZF_zfMem] using r

/-- Use the empty partial image. Its self-membership would supply a false witness. -/
theorem absurdSelf (h : ND ZFAx [] (.mem 0 0)) : ND ZFAx [] .bot := by
  have all : ND ZFAx [] (.all 0 (.mem 0 0)) := .allI (by simp) h
  have one : ND ZFAx [] (.mem 1 1) := ND.allE (y:=1) (φ:=.mem 0 0) rfl rfl all
  let r := foAxRepRhs .bot
  let spec := FOFormula.all 2 (.and (.imp (.mem 2 1) r) (.imp r (.mem 2 1)))
  have emp : ND ZFAx [] (.ex 1 spec) := by
    refine ND.impE (φ:=.all 3 (.ex 1 (.all 2 (.imp (.all 1 .bot) (.eq 2 1))))) (.ax (.rep .bot)) ?_
    refine ND.allI (by simp) (ND.exI_same (ND.allI (by simp) (.impI ?_)))
    exact .impE .efq (ND.allE_same_any ND.hyp0)
  refine ND.exE_free (by simp) rfl emp ?_
  have eq : ND ZFAx [spec] (.ex 2 (.eq 1 2)) :=
    ND.exI (y:=1) rfl rfl (by exact ND.eqRefl 1)
  refine ND.exE_free (by intro ψ hψ; simp at hψ; subst ψ; rfl) rfl eq ?_
  have mem := ND.eqMemLE (ND.hyp0 (Ax:=ZFAx) (Γ:=[spec]) (φ:=.eq 1 2)) (ND.weakenNil one)
  have ex : ND ZFAx [.eq 1 2,spec] (.ex 3 (.and (.mem 3 0) (.all 1 .bot))) :=
    .impE (ND.andEL (ND.allE_same_any ND.hyp1)) mem
  refine ND.exE_free (by intro ψ hψ; simp at hψ; rcases hψ with rfl|rfl <;> rfl) rfl ex ?_
  exact ND.allE_same_any (ND.andER ND.hyp0)

theorem five : ND ZFAx [] .bot ↔ ZFInconsistent := by
  constructor
  · intro h
    exact ndZFAx_to_zfProvable (ND.efqE (φ:=.mem 0 0) h)
  · exact fun h => absurdSelf (self h)
#print axioms five
end Sail
