import NPAInj
import NPALogic
import SPAFrame
noncomputable section
namespace NightPA.Back
open ConjectureMachines.Semantics.PA ConjectureMachines.Semantics.PA.PAM
open ConjectureMachines.Semantics.PA.Zf173 ZfcIndependentTm.Sigma1
variable {M : Type} [PAStructure M] [PAModel M]
local notation "A" => PAM M
local notation "cI" => cIA A
local notation "cQ" => cQA A
local notation "cE" => cEA A
local notation "cM" => cMA A
local notation "cF" => cFA A
local notation "cAnd" => cAndA
local notation "cMt" => cMtA
local notation "O" => CProofA A
set_option maxHeartbeats 1900000
set_option maxRecDepth 4096

theorem cleanTest (k : SPA.CodeKit M) (i j : A) : k.clean (test (f i) (f j)) := by
  simp only [test,cAndA,cMtA,k.cleanQ,k.cleanI,k.cleanM,k.cleanF,f_ne1,
    Ne.symm (f_ne1 i),Ne.symm (f_ne1 j),ne_eq,not_false_eq_true,and_self]

/-- All translated formulas are pure and avoid diagonal membership, including
    those with nonstandard codes in the given model. -/
theorem clean (k : SPA.CodeKit M) (a : A) : k.clean (t a) := by
  have hd : PADef1 (fun u : A => k.clean (t u)) :=
    k.defClean (defT (paFun_proj (0 : Fin 1)))
  refine codeA_induction hd ?_ ?_ ?_ ?_ ?_ a
  · intro c hc
    rcases SPA.Recode.split4 c hc with rfl|rfl|rfl|rfl
    · rw [t0]; exact k.cleanZero
    · rw [t1,k.cleanQ]; exact k.cleanF
    · rw [t2]; exact k.cleanF
    · rw [t3,k.cleanQ]; exact k.cleanZero
  · intro b c hb hc; rw [tI,k.cleanI]; exact ⟨hb,hc⟩
  · intro i b hb; rw [tQ,k.cleanQ]; exact hb
  · intro i j
    rw [tM]
    split
    · simp only [diag,neg,k.cleanQ,k.cleanI,k.cleanM,k.cleanF,Ne.symm (f_ne1 i),ne_eq,not_false_eq_true,and_self]
    · next h => rw [k.cleanM]; exact f_ne (Ne.symm h)
  · intro i j
    rw [tE,eqTag,k.cleanQ,neg,k.cleanI]
    exact ⟨cleanTest k i j,k.cleanF⟩

theorem pureT (a : A) : cPureMemA (t a) = 1 :=
  (SPA.codeKit M).isPure _ (clean _ _)

theorem testVac (p q : A) (h3p : 3 ≠ p) (h3q : 3 ≠ q) :
    cUsesVarA 3 (neg (test p q)) = 0 := by
  simp only [neg,test,cAndA,cMtA,cUsesVarA_cIA,cUsesVarA_cQA,cUsesVarA_cFA,cUsesVarA_cMA,
    SPA.threeNeOne,h3p,h3q,ne_eq,not_false_eq_true,and_self]

theorem eqTagEq (i j : A) :
    Both (eqTag (f i) (f j)) (neg (test (f i) (f j))) := by
  have hp : cPureMemA (neg (test (f i) (f j))) = 1 :=
    (cPureMemA_cIA _ _).mpr ⟨(SPA.codeKit M).isPure _ (cleanTest _ i j), cPureMemA_cFA⟩
  exact ⟨cProof_cT 3 _ hp,cProof_cVacQuant 3 _ hp
    (testVac _ _ (Ne.symm (f_ne3 i)) (Ne.symm (f_ne3 j)))⟩

theorem memVac (a d h : A) (had : a≠d) (hah : a≠h) :
    cUsesVarA (f a) (t (cM d h)) = 0 := by
  rw [tM]
  split
  · simp only [diag,neg,cUsesVarA_cQA,cUsesVarA_cIA,cUsesVarA_cFA,cUsesVarA_cMA,
      f_ne3,f_ne1,f_ne had,ne_eq,not_false_eq_true,and_self]
  · exact (cUsesVarA_cMA _ _ _).mpr ⟨f_ne hah,f_ne had⟩

theorem transVM (a d h : A) (had : a≠d) (hah : a≠h) : O (t (J168.cVMQA A a d h)) := by
  simp only [J168.cVMQA,jI,jQ,jM,tI,tQ]
  apply cProof_cVacQuant
  · exact (cPureMemA_cIA _ _).mpr ⟨pureT a, pureT (cM d h)⟩
  · exact (cUsesVarA_cIA _ _ _).mpr ⟨f_fresh a,memVac a d h had hah⟩

#print axioms clean
#print axioms pureT
#print axioms eqTagEq
#print axioms transVM
end NightPA.Back
