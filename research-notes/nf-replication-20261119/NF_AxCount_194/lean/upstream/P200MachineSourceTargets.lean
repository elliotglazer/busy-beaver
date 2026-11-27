module
public import P200MachineSource
public import P200SignedSource
public meta import P200MachineSource

@[expose] public section

/-! Bounds for the register and every outgoing edge of the literal source program. -/
namespace P200.Frame
open Source
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def validTargets : Source.Command → Prop
  | .inl (r, d) => r < 9 ∧ d < siteCount
  | .inr (.inl (r, z, p, _)) => r < 9 ∧ z < siteCount ∧ p < siteCount
  | .inr (.inr d) => d < siteCount

instance (c : Source.Command) : Decidable (validTargets c) := by
  rcases c with ⟨r,d⟩ | ⟨r,z,p,b⟩ | d <;> unfold validTargets <;> infer_instance

section
open C200.Literal

private def bounded (ins : NF192.Emitter.Instruction) : Bool := decide (validTargets (C200.Raw.asCommand ins))


private theorem bound_at {xs : List NF192.Emitter.Instruction} {i : Nat}
    (ok : xs.all bounded = true) (hi : i < xs.length) (d : NF192.Emitter.Instruction) :
    validTargets (C200.Raw.asCommand (xs.getD i d)) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact of_decide_eq_true (List.all_eq_true.mp ok _ (List.getElem_mem hi))


private theorem bound_pre0 : pre0.all bounded = true := by decide +kernel

private theorem bound_pre : pre.all bounded = true := by
  simp only [pre,List.all_flatten,List.all_cons,List.all_nil,Bool.and_true,bound_pre0]

private theorem len_pre : pre.length = 40 := by decide +kernel

private theorem bound_mid0 : mid0.all bounded = true := by decide +kernel

private theorem bound_mid1 : mid1.all bounded = true := by decide +kernel

private theorem bound_mid2 : mid2.all bounded = true := by decide +kernel

private theorem bound_mid3 : mid3.all bounded = true := by decide +kernel

private theorem bound_mid4 : mid4.all bounded = true := by decide +kernel

private theorem bound_mid5 : mid5.all bounded = true := by decide +kernel

private theorem bound_mid6 : mid6.all bounded = true := by decide +kernel

private theorem bound_mid7 : mid7.all bounded = true := by decide +kernel

private theorem bound_mid8 : mid8.all bounded = true := by decide +kernel

private theorem bound_mid9 : mid9.all bounded = true := by decide +kernel

private theorem bound_mid10 : mid10.all bounded = true := by decide +kernel

private theorem bound_mid11 : mid11.all bounded = true := by decide +kernel

private theorem bound_mid12 : mid12.all bounded = true := by decide +kernel

private theorem bound_mid13 : mid13.all bounded = true := by decide +kernel

private theorem bound_mid14 : mid14.all bounded = true := by decide +kernel

private theorem bound_mid15 : mid15.all bounded = true := by decide +kernel

private theorem bound_mid16 : mid16.all bounded = true := by decide +kernel

private theorem bound_mid17 : mid17.all bounded = true := by decide +kernel

private theorem bound_mid18 : mid18.all bounded = true := by decide +kernel

private theorem bound_mid19 : mid19.all bounded = true := by decide +kernel

private theorem bound_mid20 : mid20.all bounded = true := by decide +kernel

private theorem bound_mid21 : mid21.all bounded = true := by decide +kernel

private theorem bound_mid22 : mid22.all bounded = true := by decide +kernel

private theorem bound_mid23 : mid23.all bounded = true := by decide +kernel

private theorem bound_mid24 : mid24.all bounded = true := by decide +kernel

private theorem bound_mid25 : mid25.all bounded = true := by decide +kernel

private theorem bound_mid26 : mid26.all bounded = true := by decide +kernel

private theorem bound_mid27 : mid27.all bounded = true := by decide +kernel

private theorem bound_mid28 : mid28.all bounded = true := by decide +kernel

private theorem bound_mid29 : mid29.all bounded = true := by decide +kernel

private theorem bound_mid30 : mid30.all bounded = true := by decide +kernel

private theorem bound_mid31 : mid31.all bounded = true := by decide +kernel

private theorem bound_mid32 : mid32.all bounded = true := by decide +kernel

private theorem bound_mid33 : mid33.all bounded = true := by decide +kernel

private theorem bound_mid34 : mid34.all bounded = true := by decide +kernel

private theorem bound_mid35 : mid35.all bounded = true := by decide +kernel

private theorem bound_mid36 : mid36.all bounded = true := by decide +kernel

private theorem bound_mid37 : mid37.all bounded = true := by decide +kernel

private theorem bound_mid38 : mid38.all bounded = true := by decide +kernel

private theorem bound_mid39 : mid39.all bounded = true := by decide +kernel

private theorem bound_mid40 : mid40.all bounded = true := by decide +kernel

private theorem bound_mid41 : mid41.all bounded = true := by decide +kernel

private theorem bound_mid42 : mid42.all bounded = true := by decide +kernel

private theorem bound_mid43 : mid43.all bounded = true := by decide +kernel

private theorem bound_mid44 : mid44.all bounded = true := by decide +kernel

private theorem bound_mid45 : mid45.all bounded = true := by decide +kernel

private theorem bound_mid46 : mid46.all bounded = true := by decide +kernel

private theorem bound_mid47 : mid47.all bounded = true := by decide +kernel

private theorem bound_mid48 : mid48.all bounded = true := by decide +kernel

private theorem bound_mid49 : mid49.all bounded = true := by decide +kernel

private theorem bound_mid50 : mid50.all bounded = true := by decide +kernel

private theorem bound_mid51 : mid51.all bounded = true := by decide +kernel

private theorem bound_mid52 : mid52.all bounded = true := by decide +kernel

private theorem bound_mid53 : mid53.all bounded = true := by decide +kernel

private theorem bound_mid54 : mid54.all bounded = true := by decide +kernel

private theorem bound_mid55 : mid55.all bounded = true := by decide +kernel

private theorem bound_mid56 : mid56.all bounded = true := by decide +kernel

private theorem bound_mid57 : mid57.all bounded = true := by decide +kernel

private theorem bound_mid58 : mid58.all bounded = true := by decide +kernel

private theorem bound_mid59 : mid59.all bounded = true := by decide +kernel

private theorem bound_mid60 : mid60.all bounded = true := by decide +kernel

private theorem bound_mid61 : mid61.all bounded = true := by decide +kernel

private theorem bound_mid62 : mid62.all bounded = true := by decide +kernel

private theorem bound_mid63 : mid63.all bounded = true := by decide +kernel

private theorem bound_mid64 : mid64.all bounded = true := by decide +kernel

private theorem bound_mid65 : mid65.all bounded = true := by decide +kernel

private theorem bound_mid66 : mid66.all bounded = true := by decide +kernel

private theorem bound_mid67 : mid67.all bounded = true := by decide +kernel

private theorem bound_mid68 : mid68.all bounded = true := by decide +kernel

private theorem bound_mid : mid.all bounded = true := by
  simp only [mid,List.all_flatten,List.all_cons,List.all_nil,Bool.and_true,bound_mid0,bound_mid1,bound_mid2,bound_mid3,bound_mid4,bound_mid5,bound_mid6,bound_mid7,bound_mid8,bound_mid9,bound_mid10,bound_mid11,bound_mid12,bound_mid13,bound_mid14,bound_mid15,bound_mid16,bound_mid17,bound_mid18,bound_mid19,bound_mid20,bound_mid21,bound_mid22,bound_mid23,bound_mid24,bound_mid25,bound_mid26,bound_mid27,bound_mid28,bound_mid29,bound_mid30,bound_mid31,bound_mid32,bound_mid33,bound_mid34,bound_mid35,bound_mid36,bound_mid37,bound_mid38,bound_mid39,bound_mid40,bound_mid41,bound_mid42,bound_mid43,bound_mid44,bound_mid45,bound_mid46,bound_mid47,bound_mid48,bound_mid49,bound_mid50,bound_mid51,bound_mid52,bound_mid53,bound_mid54,bound_mid55,bound_mid56,bound_mid57,bound_mid58,bound_mid59,bound_mid60,bound_mid61,bound_mid62,bound_mid63,bound_mid64,bound_mid65,bound_mid66,bound_mid67,bound_mid68]

private theorem len_mid : mid.length = 3285 := by decide +kernel

private theorem bound_post0 : post0.all bounded = true := by decide +kernel

private theorem bound_post1 : post1.all bounded = true := by decide +kernel

private theorem bound_post2 : post2.all bounded = true := by decide +kernel

private theorem bound_post : post.all bounded = true := by
  simp only [post,List.all_flatten,List.all_cons,List.all_nil,Bool.and_true,bound_post0,bound_post1,bound_post2]

private theorem len_post : post.length = 121 := by decide +kernel

theorem targets_valid (pc : Nat) (h : pc < siteCount) : validTargets (Source.program pc) := by
  rw [eq_raw pc h]
  unfold C200.Raw.program C200.Literal.program
  split
  · exact bound_at bound_pre (by rw [len_pre]; assumption) _
  · split
    · exact bound_at bound_mid (by rw [len_mid]; omega) _
    · exact bound_at bound_post (by rw [len_post]; change pc < 3446 at h; omega) _

end
theorem inc_target_valid {pc r d : Nat} (h : pc < siteCount)
    (step : program pc = Command.inc r d) : r < 9 ∧ d < siteCount := by
  have bound := targets_valid pc h
  rw [step] at bound
  exact bound

theorem dec_targets_valid {pc r z p : Nat} {b : Bool} (h : pc < siteCount)
    (step : program pc = Command.dec r z p b) : r < 9 ∧ z < siteCount ∧ p < siteCount := by
  have bound := targets_valid pc h
  rw [step] at bound
  exact bound

theorem jump_target_valid {pc d : Nat} (h : pc < siteCount)
    (step : program pc = Command.jump d) : d < siteCount := by
  have bound := targets_valid pc h
  rw [step] at bound
  exact bound

#print axioms targets_valid
end P200.Frame
