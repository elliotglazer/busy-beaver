module
public import Champion.K214.Source.AXPrelude

/-!
The actual K214 source rows 238 through 502 complete the rho8 head from its
partially constructed antecedent. Every primitive binding is proved on the
accepted source array. Composition with AXPrelude retains the old D parameter,
the original quantified head, the saved top and the arbitrary lower stack.
-/

@[expose] public section
namespace K214.Source
open M6.Source

/-- Exact fifteen operations finishing the rho8 head after both operand reads. -/
def axRho8Program : List AXMacro.Op :=
  [.push, .copyD, .cons, .push, .copyD, .push, .copyH, .cons,
   .push, .copyA, .push, .copyH, .cons, .cons, .cons]

theorem ax_rho8_push_238_bound : AXPushParam.Bound Program.sites 213 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_rho8_push_238 : AXMacro.Realizes Program.sites .push 238 257 :=
  AXMacro.push_realizes ax_rho8_push_238_bound

theorem ax_rho8_copyD_257_bound : CopyToT.Bound Program.sites 4 257 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_rho8_copyD_257 : AXMacro.Realizes Program.sites .copyD 257 264 :=
  AXMacro.copyD_realizes ax_rho8_copyD_257_bound

theorem ax_rho8_cons_264_unpair_bound : UnpairPartial.Bound Program.sites 264 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_rho8_cons_264_pair_bound : AXPair.Bound Program.sites 244 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_rho8_cons_264_times4_bound : AXTimes4.Bound Program.sites 285 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_rho8_cons_264 : AXMacro.Realizes Program.sites .cons 264 291 :=
  AXMacro.cons_realizes ax_rho8_cons_264_unpair_bound ax_rho8_cons_264_pair_bound
    ax_rho8_cons_264_times4_bound

theorem ax_rho8_push_291_bound : AXPushParam.Bound Program.sites 266 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_rho8_push_291 : AXMacro.Realizes Program.sites .push 291 310 :=
  AXMacro.push_realizes ax_rho8_push_291_bound

theorem ax_rho8_copyD_310_bound : CopyToT.Bound Program.sites 4 310 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_rho8_copyD_310 : AXMacro.Realizes Program.sites .copyD 310 317 :=
  AXMacro.copyD_realizes ax_rho8_copyD_310_bound

theorem ax_rho8_push_317_bound : AXPushParam.Bound Program.sites 292 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_rho8_push_317 : AXMacro.Realizes Program.sites .push 317 336 :=
  AXMacro.push_realizes ax_rho8_push_317_bound

theorem ax_rho8_copyH_336_bound : CopyToT.Bound Program.sites 5 336 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_rho8_copyH_336 : AXMacro.Realizes Program.sites .copyH 336 343 :=
  AXMacro.copyH_realizes ax_rho8_copyH_336_bound

theorem ax_rho8_cons_343_unpair_bound : UnpairPartial.Bound Program.sites 343 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_rho8_cons_343_pair_bound : AXPair.Bound Program.sites 323 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_rho8_cons_343_times4_bound : AXTimes4.Bound Program.sites 364 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_rho8_cons_343 : AXMacro.Realizes Program.sites .cons 343 370 :=
  AXMacro.cons_realizes ax_rho8_cons_343_unpair_bound ax_rho8_cons_343_pair_bound
    ax_rho8_cons_343_times4_bound

theorem ax_rho8_push_370_bound : AXPushParam.Bound Program.sites 345 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_rho8_push_370 : AXMacro.Realizes Program.sites .push 370 389 :=
  AXMacro.push_realizes ax_rho8_push_370_bound

theorem ax_rho8_copyA_389_bound : CopyToT.Bound Program.sites 3 389 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_rho8_copyA_389 : AXMacro.Realizes Program.sites .copyA 389 396 :=
  AXMacro.copyA_realizes ax_rho8_copyA_389_bound

theorem ax_rho8_push_396_bound : AXPushParam.Bound Program.sites 371 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_rho8_push_396 : AXMacro.Realizes Program.sites .push 396 415 :=
  AXMacro.push_realizes ax_rho8_push_396_bound

theorem ax_rho8_copyH_415_bound : CopyToT.Bound Program.sites 5 415 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_rho8_copyH_415 : AXMacro.Realizes Program.sites .copyH 415 422 :=
  AXMacro.copyH_realizes ax_rho8_copyH_415_bound

theorem ax_rho8_cons_422_unpair_bound : UnpairPartial.Bound Program.sites 422 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_rho8_cons_422_pair_bound : AXPair.Bound Program.sites 402 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_rho8_cons_422_times4_bound : AXTimes4.Bound Program.sites 443 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_rho8_cons_422 : AXMacro.Realizes Program.sites .cons 422 449 :=
  AXMacro.cons_realizes ax_rho8_cons_422_unpair_bound ax_rho8_cons_422_pair_bound
    ax_rho8_cons_422_times4_bound

theorem ax_rho8_cons_449_unpair_bound : UnpairPartial.Bound Program.sites 449 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_rho8_cons_449_pair_bound : AXPair.Bound Program.sites 429 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_rho8_cons_449_times4_bound : AXTimes4.Bound Program.sites 470 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_rho8_cons_449 : AXMacro.Realizes Program.sites .cons 449 476 :=
  AXMacro.cons_realizes ax_rho8_cons_449_unpair_bound ax_rho8_cons_449_pair_bound
    ax_rho8_cons_449_times4_bound

theorem ax_rho8_cons_476_unpair_bound : UnpairPartial.Bound Program.sites 476 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_rho8_cons_476_pair_bound : AXPair.Bound Program.sites 456 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_rho8_cons_476_times4_bound : AXTimes4.Bound Program.sites 497 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_rho8_cons_476 : AXMacro.Realizes Program.sites .cons 476 503 :=
  AXMacro.cons_realizes ax_rho8_cons_476_unpair_bound ax_rho8_cons_476_pair_bound
    ax_rho8_cons_476_times4_bound

/-- The source plan contains only concrete proved primitive intervals. -/
theorem ax_rho8_plan : AXMacro.Plan Program.sites 238 503 axRho8Program := by
  apply AXMacro.Plan.cons ax_rho8_push_238
  apply AXMacro.Plan.cons ax_rho8_copyD_257
  apply AXMacro.Plan.cons ax_rho8_cons_264
  apply AXMacro.Plan.cons ax_rho8_push_291
  apply AXMacro.Plan.cons ax_rho8_copyD_310
  apply AXMacro.Plan.cons ax_rho8_push_317
  apply AXMacro.Plan.cons ax_rho8_copyH_336
  apply AXMacro.Plan.cons ax_rho8_cons_343
  apply AXMacro.Plan.cons ax_rho8_push_370
  apply AXMacro.Plan.cons ax_rho8_copyA_389
  apply AXMacro.Plan.cons ax_rho8_push_396
  apply AXMacro.Plan.cons ax_rho8_copyH_415
  apply AXMacro.Plan.cons ax_rho8_cons_422
  apply AXMacro.Plan.cons ax_rho8_cons_449
  apply AXMacro.Plan.cons ax_rho8_cons_476
  exact .nil 503

/-- The old-role parameter e survives through the exact partial antecedent. -/
theorem ax_rho8_steps (a d h e l bottom : Nat) (stack : List Nat) (frame : Registers) :
    ∃ n, Steps Program.sites n
      (AXMacro.configAt 238 ⟨PA196.Logic.wim h e, a, d, h, l, stack⟩ bottom frame)
      (AXMacro.configAt 503 ⟨PA196.Logic.rho8 d a h e, a, d, h, l, stack⟩ bottom frame) := by
  have he : AXMacro.run axRho8Program ⟨PA196.Logic.wim h e, a, d, h, l, stack⟩ =
      some ⟨PA196.Logic.rho8 d a h e, a, d, h, l, stack⟩ := by
    simp only [axRho8Program, AXMacro.run, AXMacro.exec, Option.bind_some,
      AXCode.wim, Cantor.implication, PA196.Logic.rho8, PA196.Logic.wim, Nat.zero_add]
  exact AXMacro.Plan.sound ax_rho8_plan _ _ he bottom frame

/-- Unconditional AX execution through rho8, composed with the actual entry. -/
theorem ax_through_rho8_steps (t a d h y x tail bottom : Nat)
    (stack : List Nat) (frame : Registers) :
    ∃ n, Steps Program.sites n
      (AXMacro.configAt 50 ⟨t, a, d, h, Cantor.pair y (Cantor.pair x tail), stack⟩ bottom frame)
      (AXMacro.configAt 503
        ⟨PA196.Logic.rho8 (d + x) a (h + y) d, a, d + x, h + y, tail,
          PA196.Logic.wal d h :: t :: stack⟩ bottom frame) := by
  obtain ⟨n, hn⟩ := ax_prelude_steps t a d h y x tail bottom stack frame
  obtain ⟨m, hm⟩ := ax_rho8_steps a (d + x) (h + y) d tail bottom
    (PA196.Logic.wal d h :: t :: stack) frame
  exact ⟨n + m, hn.append hm⟩

end K214.Source
