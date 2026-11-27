module
public import Champion.K214.Source.AXHeads
public import M6.Source.AXGateCompare

/-!
Complete actual K214 AX body. The gate constructor is bound to source rows
2258 through 4208. The collision guard is the exact 551-row relocation of the
verified comparison/drain algorithm, with every K214 row binding reproved.
Both rejected collisions and successful emission preserve the raw stack and
frame, clear the work registers, and return through the actual row 4350.
-/

@[expose] public section
namespace K214.Source
open M6.Source

/-- Exact gate-construction sequence of the accepted source. -/
def axGateProgram : List AXMacro.Op :=
  [.push, .copyH, .push, .copyD, .cons, .incT, .incT, .incT, .push, .copyH, .push, .copyD, .cons, .incT, .incT, .incT, .push, .copyA, .cons, .incT, .incT, .cons, .push, .copyH, .push, .copyD, .cons, .incT, .push, .copyH, .push, .copyD, .cons, .incT, .push, .copyA, .cons, .incT, .incT, .cons, .push, .copyA, .push, .copyD, .cons, .incT, .push, .copyH, .push, .copyA, .cons, .incT, .push, .copyD, .push, .copyA, .cons, .incT, .cons, .push, .copyA, .cons, .incT, .incT, .push, .copyA, .push, .copyD, .cons, .incT, .push, .copyA, .cons, .push, .copyD, .cons, .incT, .incT, .push, .copyA, .cons, .push, .copyD, .cons, .incT, .incT, .cons, .push, .copyH, .cons, .incT, .incT, .push, .copyA, .cons, .push, .copyH, .cons, .incT, .incT, .push, .incT, .cons, .cons, .push, .copyD, .cons, .incT, .incT, .push, .copyA, .push, .copyD, .cons, .incT, .push, .copyA, .cons, .push, .copyD, .cons, .incT, .incT, .push, .copyA, .cons, .push, .copyD, .cons, .incT, .incT, .push, .incT, .cons, .cons, .push, .copyA, .cons, .incT, .incT, .cons, .cons, .push, .incT, .cons]

theorem ax_gate_push_2258_bound : AXPushParam.Bound Program.sites 2233 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_2258 : AXMacro.Realizes Program.sites .push 2258 2277 :=
  AXMacro.push_realizes ax_gate_push_2258_bound

theorem ax_gate_copyH_2277_bound : CopyToT.Bound Program.sites 5 2277 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyH_2277 : AXMacro.Realizes Program.sites .copyH 2277 2284 :=
  AXMacro.copyH_realizes ax_gate_copyH_2277_bound

theorem ax_gate_push_2284_bound : AXPushParam.Bound Program.sites 2259 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_2284 : AXMacro.Realizes Program.sites .push 2284 2303 :=
  AXMacro.push_realizes ax_gate_push_2284_bound

theorem ax_gate_copyD_2303_bound : CopyToT.Bound Program.sites 4 2303 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyD_2303 : AXMacro.Realizes Program.sites .copyD 2303 2310 :=
  AXMacro.copyD_realizes ax_gate_copyD_2303_bound

theorem ax_gate_cons_2310_unpair_bound : UnpairPartial.Bound Program.sites 2310 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2310_pair_bound : AXPair.Bound Program.sites 2290 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2310_times4_bound : AXTimes4.Bound Program.sites 2331 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2310 : AXMacro.Realizes Program.sites .cons 2310 2337 :=
  AXMacro.cons_realizes ax_gate_cons_2310_unpair_bound ax_gate_cons_2310_pair_bound
    ax_gate_cons_2310_times4_bound

theorem ax_gate_inc_2337_bound :
    resolveAt Program.sites 2337 = some (.inc 1 (some 2338)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_2337 : AXMacro.Realizes Program.sites .incT 2337 2338 :=
  AXMacro.inc_realizes ax_gate_inc_2337_bound

theorem ax_gate_inc_2338_bound :
    resolveAt Program.sites 2338 = some (.inc 1 (some 2339)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_2338 : AXMacro.Realizes Program.sites .incT 2338 2339 :=
  AXMacro.inc_realizes ax_gate_inc_2338_bound

theorem ax_gate_inc_2339_bound :
    resolveAt Program.sites 2339 = some (.inc 1 (some 2340)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_2339 : AXMacro.Realizes Program.sites .incT 2339 2340 :=
  AXMacro.inc_realizes ax_gate_inc_2339_bound

theorem ax_gate_push_2340_bound : AXPushParam.Bound Program.sites 2315 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_2340 : AXMacro.Realizes Program.sites .push 2340 2359 :=
  AXMacro.push_realizes ax_gate_push_2340_bound

theorem ax_gate_copyH_2359_bound : CopyToT.Bound Program.sites 5 2359 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyH_2359 : AXMacro.Realizes Program.sites .copyH 2359 2366 :=
  AXMacro.copyH_realizes ax_gate_copyH_2359_bound

theorem ax_gate_push_2366_bound : AXPushParam.Bound Program.sites 2341 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_2366 : AXMacro.Realizes Program.sites .push 2366 2385 :=
  AXMacro.push_realizes ax_gate_push_2366_bound

theorem ax_gate_copyD_2385_bound : CopyToT.Bound Program.sites 4 2385 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyD_2385 : AXMacro.Realizes Program.sites .copyD 2385 2392 :=
  AXMacro.copyD_realizes ax_gate_copyD_2385_bound

theorem ax_gate_cons_2392_unpair_bound : UnpairPartial.Bound Program.sites 2392 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2392_pair_bound : AXPair.Bound Program.sites 2372 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2392_times4_bound : AXTimes4.Bound Program.sites 2413 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2392 : AXMacro.Realizes Program.sites .cons 2392 2419 :=
  AXMacro.cons_realizes ax_gate_cons_2392_unpair_bound ax_gate_cons_2392_pair_bound
    ax_gate_cons_2392_times4_bound

theorem ax_gate_inc_2419_bound :
    resolveAt Program.sites 2419 = some (.inc 1 (some 2420)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_2419 : AXMacro.Realizes Program.sites .incT 2419 2420 :=
  AXMacro.inc_realizes ax_gate_inc_2419_bound

theorem ax_gate_inc_2420_bound :
    resolveAt Program.sites 2420 = some (.inc 1 (some 2421)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_2420 : AXMacro.Realizes Program.sites .incT 2420 2421 :=
  AXMacro.inc_realizes ax_gate_inc_2420_bound

theorem ax_gate_inc_2421_bound :
    resolveAt Program.sites 2421 = some (.inc 1 (some 2422)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_2421 : AXMacro.Realizes Program.sites .incT 2421 2422 :=
  AXMacro.inc_realizes ax_gate_inc_2421_bound

theorem ax_gate_push_2422_bound : AXPushParam.Bound Program.sites 2397 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_2422 : AXMacro.Realizes Program.sites .push 2422 2441 :=
  AXMacro.push_realizes ax_gate_push_2422_bound

theorem ax_gate_copyA_2441_bound : CopyToT.Bound Program.sites 3 2441 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyA_2441 : AXMacro.Realizes Program.sites .copyA 2441 2448 :=
  AXMacro.copyA_realizes ax_gate_copyA_2441_bound

theorem ax_gate_cons_2448_unpair_bound : UnpairPartial.Bound Program.sites 2448 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2448_pair_bound : AXPair.Bound Program.sites 2428 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2448_times4_bound : AXTimes4.Bound Program.sites 2469 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2448 : AXMacro.Realizes Program.sites .cons 2448 2475 :=
  AXMacro.cons_realizes ax_gate_cons_2448_unpair_bound ax_gate_cons_2448_pair_bound
    ax_gate_cons_2448_times4_bound

theorem ax_gate_inc_2475_bound :
    resolveAt Program.sites 2475 = some (.inc 1 (some 2476)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_2475 : AXMacro.Realizes Program.sites .incT 2475 2476 :=
  AXMacro.inc_realizes ax_gate_inc_2475_bound

theorem ax_gate_inc_2476_bound :
    resolveAt Program.sites 2476 = some (.inc 1 (some 2477)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_2476 : AXMacro.Realizes Program.sites .incT 2476 2477 :=
  AXMacro.inc_realizes ax_gate_inc_2476_bound

theorem ax_gate_cons_2477_unpair_bound : UnpairPartial.Bound Program.sites 2477 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2477_pair_bound : AXPair.Bound Program.sites 2457 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2477_times4_bound : AXTimes4.Bound Program.sites 2498 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2477 : AXMacro.Realizes Program.sites .cons 2477 2504 :=
  AXMacro.cons_realizes ax_gate_cons_2477_unpair_bound ax_gate_cons_2477_pair_bound
    ax_gate_cons_2477_times4_bound

theorem ax_gate_push_2504_bound : AXPushParam.Bound Program.sites 2479 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_2504 : AXMacro.Realizes Program.sites .push 2504 2523 :=
  AXMacro.push_realizes ax_gate_push_2504_bound

theorem ax_gate_copyH_2523_bound : CopyToT.Bound Program.sites 5 2523 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyH_2523 : AXMacro.Realizes Program.sites .copyH 2523 2530 :=
  AXMacro.copyH_realizes ax_gate_copyH_2523_bound

theorem ax_gate_push_2530_bound : AXPushParam.Bound Program.sites 2505 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_2530 : AXMacro.Realizes Program.sites .push 2530 2549 :=
  AXMacro.push_realizes ax_gate_push_2530_bound

theorem ax_gate_copyD_2549_bound : CopyToT.Bound Program.sites 4 2549 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyD_2549 : AXMacro.Realizes Program.sites .copyD 2549 2556 :=
  AXMacro.copyD_realizes ax_gate_copyD_2549_bound

theorem ax_gate_cons_2556_unpair_bound : UnpairPartial.Bound Program.sites 2556 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2556_pair_bound : AXPair.Bound Program.sites 2536 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2556_times4_bound : AXTimes4.Bound Program.sites 2577 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2556 : AXMacro.Realizes Program.sites .cons 2556 2583 :=
  AXMacro.cons_realizes ax_gate_cons_2556_unpair_bound ax_gate_cons_2556_pair_bound
    ax_gate_cons_2556_times4_bound

theorem ax_gate_inc_2583_bound :
    resolveAt Program.sites 2583 = some (.inc 1 (some 2584)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_2583 : AXMacro.Realizes Program.sites .incT 2583 2584 :=
  AXMacro.inc_realizes ax_gate_inc_2583_bound

theorem ax_gate_push_2584_bound : AXPushParam.Bound Program.sites 2559 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_2584 : AXMacro.Realizes Program.sites .push 2584 2603 :=
  AXMacro.push_realizes ax_gate_push_2584_bound

theorem ax_gate_copyH_2603_bound : CopyToT.Bound Program.sites 5 2603 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyH_2603 : AXMacro.Realizes Program.sites .copyH 2603 2610 :=
  AXMacro.copyH_realizes ax_gate_copyH_2603_bound

theorem ax_gate_push_2610_bound : AXPushParam.Bound Program.sites 2585 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_2610 : AXMacro.Realizes Program.sites .push 2610 2629 :=
  AXMacro.push_realizes ax_gate_push_2610_bound

theorem ax_gate_copyD_2629_bound : CopyToT.Bound Program.sites 4 2629 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyD_2629 : AXMacro.Realizes Program.sites .copyD 2629 2636 :=
  AXMacro.copyD_realizes ax_gate_copyD_2629_bound

theorem ax_gate_cons_2636_unpair_bound : UnpairPartial.Bound Program.sites 2636 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2636_pair_bound : AXPair.Bound Program.sites 2616 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2636_times4_bound : AXTimes4.Bound Program.sites 2657 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2636 : AXMacro.Realizes Program.sites .cons 2636 2663 :=
  AXMacro.cons_realizes ax_gate_cons_2636_unpair_bound ax_gate_cons_2636_pair_bound
    ax_gate_cons_2636_times4_bound

theorem ax_gate_inc_2663_bound :
    resolveAt Program.sites 2663 = some (.inc 1 (some 2664)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_2663 : AXMacro.Realizes Program.sites .incT 2663 2664 :=
  AXMacro.inc_realizes ax_gate_inc_2663_bound

theorem ax_gate_push_2664_bound : AXPushParam.Bound Program.sites 2639 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_2664 : AXMacro.Realizes Program.sites .push 2664 2683 :=
  AXMacro.push_realizes ax_gate_push_2664_bound

theorem ax_gate_copyA_2683_bound : CopyToT.Bound Program.sites 3 2683 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyA_2683 : AXMacro.Realizes Program.sites .copyA 2683 2690 :=
  AXMacro.copyA_realizes ax_gate_copyA_2683_bound

theorem ax_gate_cons_2690_unpair_bound : UnpairPartial.Bound Program.sites 2690 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2690_pair_bound : AXPair.Bound Program.sites 2670 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2690_times4_bound : AXTimes4.Bound Program.sites 2711 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2690 : AXMacro.Realizes Program.sites .cons 2690 2717 :=
  AXMacro.cons_realizes ax_gate_cons_2690_unpair_bound ax_gate_cons_2690_pair_bound
    ax_gate_cons_2690_times4_bound

theorem ax_gate_inc_2717_bound :
    resolveAt Program.sites 2717 = some (.inc 1 (some 2718)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_2717 : AXMacro.Realizes Program.sites .incT 2717 2718 :=
  AXMacro.inc_realizes ax_gate_inc_2717_bound

theorem ax_gate_inc_2718_bound :
    resolveAt Program.sites 2718 = some (.inc 1 (some 2719)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_2718 : AXMacro.Realizes Program.sites .incT 2718 2719 :=
  AXMacro.inc_realizes ax_gate_inc_2718_bound

theorem ax_gate_cons_2719_unpair_bound : UnpairPartial.Bound Program.sites 2719 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2719_pair_bound : AXPair.Bound Program.sites 2699 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2719_times4_bound : AXTimes4.Bound Program.sites 2740 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2719 : AXMacro.Realizes Program.sites .cons 2719 2746 :=
  AXMacro.cons_realizes ax_gate_cons_2719_unpair_bound ax_gate_cons_2719_pair_bound
    ax_gate_cons_2719_times4_bound

theorem ax_gate_push_2746_bound : AXPushParam.Bound Program.sites 2721 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_2746 : AXMacro.Realizes Program.sites .push 2746 2765 :=
  AXMacro.push_realizes ax_gate_push_2746_bound

theorem ax_gate_copyA_2765_bound : CopyToT.Bound Program.sites 3 2765 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyA_2765 : AXMacro.Realizes Program.sites .copyA 2765 2772 :=
  AXMacro.copyA_realizes ax_gate_copyA_2765_bound

theorem ax_gate_push_2772_bound : AXPushParam.Bound Program.sites 2747 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_2772 : AXMacro.Realizes Program.sites .push 2772 2791 :=
  AXMacro.push_realizes ax_gate_push_2772_bound

theorem ax_gate_copyD_2791_bound : CopyToT.Bound Program.sites 4 2791 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyD_2791 : AXMacro.Realizes Program.sites .copyD 2791 2798 :=
  AXMacro.copyD_realizes ax_gate_copyD_2791_bound

theorem ax_gate_cons_2798_unpair_bound : UnpairPartial.Bound Program.sites 2798 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2798_pair_bound : AXPair.Bound Program.sites 2778 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2798_times4_bound : AXTimes4.Bound Program.sites 2819 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2798 : AXMacro.Realizes Program.sites .cons 2798 2825 :=
  AXMacro.cons_realizes ax_gate_cons_2798_unpair_bound ax_gate_cons_2798_pair_bound
    ax_gate_cons_2798_times4_bound

theorem ax_gate_inc_2825_bound :
    resolveAt Program.sites 2825 = some (.inc 1 (some 2826)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_2825 : AXMacro.Realizes Program.sites .incT 2825 2826 :=
  AXMacro.inc_realizes ax_gate_inc_2825_bound

theorem ax_gate_push_2826_bound : AXPushParam.Bound Program.sites 2801 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_2826 : AXMacro.Realizes Program.sites .push 2826 2845 :=
  AXMacro.push_realizes ax_gate_push_2826_bound

theorem ax_gate_copyH_2845_bound : CopyToT.Bound Program.sites 5 2845 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyH_2845 : AXMacro.Realizes Program.sites .copyH 2845 2852 :=
  AXMacro.copyH_realizes ax_gate_copyH_2845_bound

theorem ax_gate_push_2852_bound : AXPushParam.Bound Program.sites 2827 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_2852 : AXMacro.Realizes Program.sites .push 2852 2871 :=
  AXMacro.push_realizes ax_gate_push_2852_bound

theorem ax_gate_copyA_2871_bound : CopyToT.Bound Program.sites 3 2871 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyA_2871 : AXMacro.Realizes Program.sites .copyA 2871 2878 :=
  AXMacro.copyA_realizes ax_gate_copyA_2871_bound

theorem ax_gate_cons_2878_unpair_bound : UnpairPartial.Bound Program.sites 2878 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2878_pair_bound : AXPair.Bound Program.sites 2858 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2878_times4_bound : AXTimes4.Bound Program.sites 2899 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2878 : AXMacro.Realizes Program.sites .cons 2878 2905 :=
  AXMacro.cons_realizes ax_gate_cons_2878_unpair_bound ax_gate_cons_2878_pair_bound
    ax_gate_cons_2878_times4_bound

theorem ax_gate_inc_2905_bound :
    resolveAt Program.sites 2905 = some (.inc 1 (some 2906)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_2905 : AXMacro.Realizes Program.sites .incT 2905 2906 :=
  AXMacro.inc_realizes ax_gate_inc_2905_bound

theorem ax_gate_push_2906_bound : AXPushParam.Bound Program.sites 2881 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_2906 : AXMacro.Realizes Program.sites .push 2906 2925 :=
  AXMacro.push_realizes ax_gate_push_2906_bound

theorem ax_gate_copyD_2925_bound : CopyToT.Bound Program.sites 4 2925 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyD_2925 : AXMacro.Realizes Program.sites .copyD 2925 2932 :=
  AXMacro.copyD_realizes ax_gate_copyD_2925_bound

theorem ax_gate_push_2932_bound : AXPushParam.Bound Program.sites 2907 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_2932 : AXMacro.Realizes Program.sites .push 2932 2951 :=
  AXMacro.push_realizes ax_gate_push_2932_bound

theorem ax_gate_copyA_2951_bound : CopyToT.Bound Program.sites 3 2951 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyA_2951 : AXMacro.Realizes Program.sites .copyA 2951 2958 :=
  AXMacro.copyA_realizes ax_gate_copyA_2951_bound

theorem ax_gate_cons_2958_unpair_bound : UnpairPartial.Bound Program.sites 2958 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2958_pair_bound : AXPair.Bound Program.sites 2938 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2958_times4_bound : AXTimes4.Bound Program.sites 2979 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2958 : AXMacro.Realizes Program.sites .cons 2958 2985 :=
  AXMacro.cons_realizes ax_gate_cons_2958_unpair_bound ax_gate_cons_2958_pair_bound
    ax_gate_cons_2958_times4_bound

theorem ax_gate_inc_2985_bound :
    resolveAt Program.sites 2985 = some (.inc 1 (some 2986)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_2985 : AXMacro.Realizes Program.sites .incT 2985 2986 :=
  AXMacro.inc_realizes ax_gate_inc_2985_bound

theorem ax_gate_cons_2986_unpair_bound : UnpairPartial.Bound Program.sites 2986 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2986_pair_bound : AXPair.Bound Program.sites 2966 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2986_times4_bound : AXTimes4.Bound Program.sites 3007 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_2986 : AXMacro.Realizes Program.sites .cons 2986 3013 :=
  AXMacro.cons_realizes ax_gate_cons_2986_unpair_bound ax_gate_cons_2986_pair_bound
    ax_gate_cons_2986_times4_bound

theorem ax_gate_push_3013_bound : AXPushParam.Bound Program.sites 2988 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_3013 : AXMacro.Realizes Program.sites .push 3013 3032 :=
  AXMacro.push_realizes ax_gate_push_3013_bound

theorem ax_gate_copyA_3032_bound : CopyToT.Bound Program.sites 3 3032 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyA_3032 : AXMacro.Realizes Program.sites .copyA 3032 3039 :=
  AXMacro.copyA_realizes ax_gate_copyA_3032_bound

theorem ax_gate_cons_3039_unpair_bound : UnpairPartial.Bound Program.sites 3039 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3039_pair_bound : AXPair.Bound Program.sites 3019 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3039_times4_bound : AXTimes4.Bound Program.sites 3060 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3039 : AXMacro.Realizes Program.sites .cons 3039 3066 :=
  AXMacro.cons_realizes ax_gate_cons_3039_unpair_bound ax_gate_cons_3039_pair_bound
    ax_gate_cons_3039_times4_bound

theorem ax_gate_inc_3066_bound :
    resolveAt Program.sites 3066 = some (.inc 1 (some 3067)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_3066 : AXMacro.Realizes Program.sites .incT 3066 3067 :=
  AXMacro.inc_realizes ax_gate_inc_3066_bound

theorem ax_gate_inc_3067_bound :
    resolveAt Program.sites 3067 = some (.inc 1 (some 3068)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_3067 : AXMacro.Realizes Program.sites .incT 3067 3068 :=
  AXMacro.inc_realizes ax_gate_inc_3067_bound

theorem ax_gate_push_3068_bound : AXPushParam.Bound Program.sites 3043 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_3068 : AXMacro.Realizes Program.sites .push 3068 3087 :=
  AXMacro.push_realizes ax_gate_push_3068_bound

theorem ax_gate_copyA_3087_bound : CopyToT.Bound Program.sites 3 3087 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyA_3087 : AXMacro.Realizes Program.sites .copyA 3087 3094 :=
  AXMacro.copyA_realizes ax_gate_copyA_3087_bound

theorem ax_gate_push_3094_bound : AXPushParam.Bound Program.sites 3069 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_3094 : AXMacro.Realizes Program.sites .push 3094 3113 :=
  AXMacro.push_realizes ax_gate_push_3094_bound

theorem ax_gate_copyD_3113_bound : CopyToT.Bound Program.sites 4 3113 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyD_3113 : AXMacro.Realizes Program.sites .copyD 3113 3120 :=
  AXMacro.copyD_realizes ax_gate_copyD_3113_bound

theorem ax_gate_cons_3120_unpair_bound : UnpairPartial.Bound Program.sites 3120 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3120_pair_bound : AXPair.Bound Program.sites 3100 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3120_times4_bound : AXTimes4.Bound Program.sites 3141 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3120 : AXMacro.Realizes Program.sites .cons 3120 3147 :=
  AXMacro.cons_realizes ax_gate_cons_3120_unpair_bound ax_gate_cons_3120_pair_bound
    ax_gate_cons_3120_times4_bound

theorem ax_gate_inc_3147_bound :
    resolveAt Program.sites 3147 = some (.inc 1 (some 3148)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_3147 : AXMacro.Realizes Program.sites .incT 3147 3148 :=
  AXMacro.inc_realizes ax_gate_inc_3147_bound

theorem ax_gate_push_3148_bound : AXPushParam.Bound Program.sites 3123 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_3148 : AXMacro.Realizes Program.sites .push 3148 3167 :=
  AXMacro.push_realizes ax_gate_push_3148_bound

theorem ax_gate_copyA_3167_bound : CopyToT.Bound Program.sites 3 3167 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyA_3167 : AXMacro.Realizes Program.sites .copyA 3167 3174 :=
  AXMacro.copyA_realizes ax_gate_copyA_3167_bound

theorem ax_gate_cons_3174_unpair_bound : UnpairPartial.Bound Program.sites 3174 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3174_pair_bound : AXPair.Bound Program.sites 3154 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3174_times4_bound : AXTimes4.Bound Program.sites 3195 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3174 : AXMacro.Realizes Program.sites .cons 3174 3201 :=
  AXMacro.cons_realizes ax_gate_cons_3174_unpair_bound ax_gate_cons_3174_pair_bound
    ax_gate_cons_3174_times4_bound

theorem ax_gate_push_3201_bound : AXPushParam.Bound Program.sites 3176 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_3201 : AXMacro.Realizes Program.sites .push 3201 3220 :=
  AXMacro.push_realizes ax_gate_push_3201_bound

theorem ax_gate_copyD_3220_bound : CopyToT.Bound Program.sites 4 3220 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyD_3220 : AXMacro.Realizes Program.sites .copyD 3220 3227 :=
  AXMacro.copyD_realizes ax_gate_copyD_3220_bound

theorem ax_gate_cons_3227_unpair_bound : UnpairPartial.Bound Program.sites 3227 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3227_pair_bound : AXPair.Bound Program.sites 3207 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3227_times4_bound : AXTimes4.Bound Program.sites 3248 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3227 : AXMacro.Realizes Program.sites .cons 3227 3254 :=
  AXMacro.cons_realizes ax_gate_cons_3227_unpair_bound ax_gate_cons_3227_pair_bound
    ax_gate_cons_3227_times4_bound

theorem ax_gate_inc_3254_bound :
    resolveAt Program.sites 3254 = some (.inc 1 (some 3255)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_3254 : AXMacro.Realizes Program.sites .incT 3254 3255 :=
  AXMacro.inc_realizes ax_gate_inc_3254_bound

theorem ax_gate_inc_3255_bound :
    resolveAt Program.sites 3255 = some (.inc 1 (some 3256)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_3255 : AXMacro.Realizes Program.sites .incT 3255 3256 :=
  AXMacro.inc_realizes ax_gate_inc_3255_bound

theorem ax_gate_push_3256_bound : AXPushParam.Bound Program.sites 3231 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_3256 : AXMacro.Realizes Program.sites .push 3256 3275 :=
  AXMacro.push_realizes ax_gate_push_3256_bound

theorem ax_gate_copyA_3275_bound : CopyToT.Bound Program.sites 3 3275 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyA_3275 : AXMacro.Realizes Program.sites .copyA 3275 3282 :=
  AXMacro.copyA_realizes ax_gate_copyA_3275_bound

theorem ax_gate_cons_3282_unpair_bound : UnpairPartial.Bound Program.sites 3282 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3282_pair_bound : AXPair.Bound Program.sites 3262 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3282_times4_bound : AXTimes4.Bound Program.sites 3303 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3282 : AXMacro.Realizes Program.sites .cons 3282 3309 :=
  AXMacro.cons_realizes ax_gate_cons_3282_unpair_bound ax_gate_cons_3282_pair_bound
    ax_gate_cons_3282_times4_bound

theorem ax_gate_push_3309_bound : AXPushParam.Bound Program.sites 3284 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_3309 : AXMacro.Realizes Program.sites .push 3309 3328 :=
  AXMacro.push_realizes ax_gate_push_3309_bound

theorem ax_gate_copyD_3328_bound : CopyToT.Bound Program.sites 4 3328 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyD_3328 : AXMacro.Realizes Program.sites .copyD 3328 3335 :=
  AXMacro.copyD_realizes ax_gate_copyD_3328_bound

theorem ax_gate_cons_3335_unpair_bound : UnpairPartial.Bound Program.sites 3335 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3335_pair_bound : AXPair.Bound Program.sites 3315 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3335_times4_bound : AXTimes4.Bound Program.sites 3356 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3335 : AXMacro.Realizes Program.sites .cons 3335 3362 :=
  AXMacro.cons_realizes ax_gate_cons_3335_unpair_bound ax_gate_cons_3335_pair_bound
    ax_gate_cons_3335_times4_bound

theorem ax_gate_inc_3362_bound :
    resolveAt Program.sites 3362 = some (.inc 1 (some 3363)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_3362 : AXMacro.Realizes Program.sites .incT 3362 3363 :=
  AXMacro.inc_realizes ax_gate_inc_3362_bound

theorem ax_gate_inc_3363_bound :
    resolveAt Program.sites 3363 = some (.inc 1 (some 3364)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_3363 : AXMacro.Realizes Program.sites .incT 3363 3364 :=
  AXMacro.inc_realizes ax_gate_inc_3363_bound

theorem ax_gate_cons_3364_unpair_bound : UnpairPartial.Bound Program.sites 3364 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3364_pair_bound : AXPair.Bound Program.sites 3344 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3364_times4_bound : AXTimes4.Bound Program.sites 3385 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3364 : AXMacro.Realizes Program.sites .cons 3364 3391 :=
  AXMacro.cons_realizes ax_gate_cons_3364_unpair_bound ax_gate_cons_3364_pair_bound
    ax_gate_cons_3364_times4_bound

theorem ax_gate_push_3391_bound : AXPushParam.Bound Program.sites 3366 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_3391 : AXMacro.Realizes Program.sites .push 3391 3410 :=
  AXMacro.push_realizes ax_gate_push_3391_bound

theorem ax_gate_copyH_3410_bound : CopyToT.Bound Program.sites 5 3410 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyH_3410 : AXMacro.Realizes Program.sites .copyH 3410 3417 :=
  AXMacro.copyH_realizes ax_gate_copyH_3410_bound

theorem ax_gate_cons_3417_unpair_bound : UnpairPartial.Bound Program.sites 3417 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3417_pair_bound : AXPair.Bound Program.sites 3397 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3417_times4_bound : AXTimes4.Bound Program.sites 3438 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3417 : AXMacro.Realizes Program.sites .cons 3417 3444 :=
  AXMacro.cons_realizes ax_gate_cons_3417_unpair_bound ax_gate_cons_3417_pair_bound
    ax_gate_cons_3417_times4_bound

theorem ax_gate_inc_3444_bound :
    resolveAt Program.sites 3444 = some (.inc 1 (some 3445)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_3444 : AXMacro.Realizes Program.sites .incT 3444 3445 :=
  AXMacro.inc_realizes ax_gate_inc_3444_bound

theorem ax_gate_inc_3445_bound :
    resolveAt Program.sites 3445 = some (.inc 1 (some 3446)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_3445 : AXMacro.Realizes Program.sites .incT 3445 3446 :=
  AXMacro.inc_realizes ax_gate_inc_3445_bound

theorem ax_gate_push_3446_bound : AXPushParam.Bound Program.sites 3421 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_3446 : AXMacro.Realizes Program.sites .push 3446 3465 :=
  AXMacro.push_realizes ax_gate_push_3446_bound

theorem ax_gate_copyA_3465_bound : CopyToT.Bound Program.sites 3 3465 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyA_3465 : AXMacro.Realizes Program.sites .copyA 3465 3472 :=
  AXMacro.copyA_realizes ax_gate_copyA_3465_bound

theorem ax_gate_cons_3472_unpair_bound : UnpairPartial.Bound Program.sites 3472 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3472_pair_bound : AXPair.Bound Program.sites 3452 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3472_times4_bound : AXTimes4.Bound Program.sites 3493 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3472 : AXMacro.Realizes Program.sites .cons 3472 3499 :=
  AXMacro.cons_realizes ax_gate_cons_3472_unpair_bound ax_gate_cons_3472_pair_bound
    ax_gate_cons_3472_times4_bound

theorem ax_gate_push_3499_bound : AXPushParam.Bound Program.sites 3474 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_3499 : AXMacro.Realizes Program.sites .push 3499 3518 :=
  AXMacro.push_realizes ax_gate_push_3499_bound

theorem ax_gate_copyH_3518_bound : CopyToT.Bound Program.sites 5 3518 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyH_3518 : AXMacro.Realizes Program.sites .copyH 3518 3525 :=
  AXMacro.copyH_realizes ax_gate_copyH_3518_bound

theorem ax_gate_cons_3525_unpair_bound : UnpairPartial.Bound Program.sites 3525 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3525_pair_bound : AXPair.Bound Program.sites 3505 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3525_times4_bound : AXTimes4.Bound Program.sites 3546 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3525 : AXMacro.Realizes Program.sites .cons 3525 3552 :=
  AXMacro.cons_realizes ax_gate_cons_3525_unpair_bound ax_gate_cons_3525_pair_bound
    ax_gate_cons_3525_times4_bound

theorem ax_gate_inc_3552_bound :
    resolveAt Program.sites 3552 = some (.inc 1 (some 3553)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_3552 : AXMacro.Realizes Program.sites .incT 3552 3553 :=
  AXMacro.inc_realizes ax_gate_inc_3552_bound

theorem ax_gate_inc_3553_bound :
    resolveAt Program.sites 3553 = some (.inc 1 (some 3554)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_3553 : AXMacro.Realizes Program.sites .incT 3553 3554 :=
  AXMacro.inc_realizes ax_gate_inc_3553_bound

theorem ax_gate_push_3554_bound : AXPushParam.Bound Program.sites 3529 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_3554 : AXMacro.Realizes Program.sites .push 3554 3573 :=
  AXMacro.push_realizes ax_gate_push_3554_bound

theorem ax_gate_inc_3573_bound :
    resolveAt Program.sites 3573 = some (.inc 1 (some 3574)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_3573 : AXMacro.Realizes Program.sites .incT 3573 3574 :=
  AXMacro.inc_realizes ax_gate_inc_3573_bound

theorem ax_gate_cons_3574_unpair_bound : UnpairPartial.Bound Program.sites 3574 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3574_pair_bound : AXPair.Bound Program.sites 3554 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3574_times4_bound : AXTimes4.Bound Program.sites 3595 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3574 : AXMacro.Realizes Program.sites .cons 3574 3601 :=
  AXMacro.cons_realizes ax_gate_cons_3574_unpair_bound ax_gate_cons_3574_pair_bound
    ax_gate_cons_3574_times4_bound

theorem ax_gate_cons_3601_unpair_bound : UnpairPartial.Bound Program.sites 3601 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3601_pair_bound : AXPair.Bound Program.sites 3581 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3601_times4_bound : AXTimes4.Bound Program.sites 3622 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3601 : AXMacro.Realizes Program.sites .cons 3601 3628 :=
  AXMacro.cons_realizes ax_gate_cons_3601_unpair_bound ax_gate_cons_3601_pair_bound
    ax_gate_cons_3601_times4_bound

theorem ax_gate_push_3628_bound : AXPushParam.Bound Program.sites 3603 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_3628 : AXMacro.Realizes Program.sites .push 3628 3647 :=
  AXMacro.push_realizes ax_gate_push_3628_bound

theorem ax_gate_copyD_3647_bound : CopyToT.Bound Program.sites 4 3647 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyD_3647 : AXMacro.Realizes Program.sites .copyD 3647 3654 :=
  AXMacro.copyD_realizes ax_gate_copyD_3647_bound

theorem ax_gate_cons_3654_unpair_bound : UnpairPartial.Bound Program.sites 3654 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3654_pair_bound : AXPair.Bound Program.sites 3634 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3654_times4_bound : AXTimes4.Bound Program.sites 3675 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3654 : AXMacro.Realizes Program.sites .cons 3654 3681 :=
  AXMacro.cons_realizes ax_gate_cons_3654_unpair_bound ax_gate_cons_3654_pair_bound
    ax_gate_cons_3654_times4_bound

theorem ax_gate_inc_3681_bound :
    resolveAt Program.sites 3681 = some (.inc 1 (some 3682)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_3681 : AXMacro.Realizes Program.sites .incT 3681 3682 :=
  AXMacro.inc_realizes ax_gate_inc_3681_bound

theorem ax_gate_inc_3682_bound :
    resolveAt Program.sites 3682 = some (.inc 1 (some 3683)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_3682 : AXMacro.Realizes Program.sites .incT 3682 3683 :=
  AXMacro.inc_realizes ax_gate_inc_3682_bound

theorem ax_gate_push_3683_bound : AXPushParam.Bound Program.sites 3658 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_3683 : AXMacro.Realizes Program.sites .push 3683 3702 :=
  AXMacro.push_realizes ax_gate_push_3683_bound

theorem ax_gate_copyA_3702_bound : CopyToT.Bound Program.sites 3 3702 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyA_3702 : AXMacro.Realizes Program.sites .copyA 3702 3709 :=
  AXMacro.copyA_realizes ax_gate_copyA_3702_bound

theorem ax_gate_push_3709_bound : AXPushParam.Bound Program.sites 3684 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_3709 : AXMacro.Realizes Program.sites .push 3709 3728 :=
  AXMacro.push_realizes ax_gate_push_3709_bound

theorem ax_gate_copyD_3728_bound : CopyToT.Bound Program.sites 4 3728 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyD_3728 : AXMacro.Realizes Program.sites .copyD 3728 3735 :=
  AXMacro.copyD_realizes ax_gate_copyD_3728_bound

theorem ax_gate_cons_3735_unpair_bound : UnpairPartial.Bound Program.sites 3735 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3735_pair_bound : AXPair.Bound Program.sites 3715 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3735_times4_bound : AXTimes4.Bound Program.sites 3756 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3735 : AXMacro.Realizes Program.sites .cons 3735 3762 :=
  AXMacro.cons_realizes ax_gate_cons_3735_unpair_bound ax_gate_cons_3735_pair_bound
    ax_gate_cons_3735_times4_bound

theorem ax_gate_inc_3762_bound :
    resolveAt Program.sites 3762 = some (.inc 1 (some 3763)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_3762 : AXMacro.Realizes Program.sites .incT 3762 3763 :=
  AXMacro.inc_realizes ax_gate_inc_3762_bound

theorem ax_gate_push_3763_bound : AXPushParam.Bound Program.sites 3738 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_3763 : AXMacro.Realizes Program.sites .push 3763 3782 :=
  AXMacro.push_realizes ax_gate_push_3763_bound

theorem ax_gate_copyA_3782_bound : CopyToT.Bound Program.sites 3 3782 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyA_3782 : AXMacro.Realizes Program.sites .copyA 3782 3789 :=
  AXMacro.copyA_realizes ax_gate_copyA_3782_bound

theorem ax_gate_cons_3789_unpair_bound : UnpairPartial.Bound Program.sites 3789 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3789_pair_bound : AXPair.Bound Program.sites 3769 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3789_times4_bound : AXTimes4.Bound Program.sites 3810 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3789 : AXMacro.Realizes Program.sites .cons 3789 3816 :=
  AXMacro.cons_realizes ax_gate_cons_3789_unpair_bound ax_gate_cons_3789_pair_bound
    ax_gate_cons_3789_times4_bound

theorem ax_gate_push_3816_bound : AXPushParam.Bound Program.sites 3791 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_3816 : AXMacro.Realizes Program.sites .push 3816 3835 :=
  AXMacro.push_realizes ax_gate_push_3816_bound

theorem ax_gate_copyD_3835_bound : CopyToT.Bound Program.sites 4 3835 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyD_3835 : AXMacro.Realizes Program.sites .copyD 3835 3842 :=
  AXMacro.copyD_realizes ax_gate_copyD_3835_bound

theorem ax_gate_cons_3842_unpair_bound : UnpairPartial.Bound Program.sites 3842 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3842_pair_bound : AXPair.Bound Program.sites 3822 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3842_times4_bound : AXTimes4.Bound Program.sites 3863 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3842 : AXMacro.Realizes Program.sites .cons 3842 3869 :=
  AXMacro.cons_realizes ax_gate_cons_3842_unpair_bound ax_gate_cons_3842_pair_bound
    ax_gate_cons_3842_times4_bound

theorem ax_gate_inc_3869_bound :
    resolveAt Program.sites 3869 = some (.inc 1 (some 3870)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_3869 : AXMacro.Realizes Program.sites .incT 3869 3870 :=
  AXMacro.inc_realizes ax_gate_inc_3869_bound

theorem ax_gate_inc_3870_bound :
    resolveAt Program.sites 3870 = some (.inc 1 (some 3871)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_3870 : AXMacro.Realizes Program.sites .incT 3870 3871 :=
  AXMacro.inc_realizes ax_gate_inc_3870_bound

theorem ax_gate_push_3871_bound : AXPushParam.Bound Program.sites 3846 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_3871 : AXMacro.Realizes Program.sites .push 3871 3890 :=
  AXMacro.push_realizes ax_gate_push_3871_bound

theorem ax_gate_copyA_3890_bound : CopyToT.Bound Program.sites 3 3890 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyA_3890 : AXMacro.Realizes Program.sites .copyA 3890 3897 :=
  AXMacro.copyA_realizes ax_gate_copyA_3890_bound

theorem ax_gate_cons_3897_unpair_bound : UnpairPartial.Bound Program.sites 3897 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3897_pair_bound : AXPair.Bound Program.sites 3877 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3897_times4_bound : AXTimes4.Bound Program.sites 3918 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3897 : AXMacro.Realizes Program.sites .cons 3897 3924 :=
  AXMacro.cons_realizes ax_gate_cons_3897_unpair_bound ax_gate_cons_3897_pair_bound
    ax_gate_cons_3897_times4_bound

theorem ax_gate_push_3924_bound : AXPushParam.Bound Program.sites 3899 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_3924 : AXMacro.Realizes Program.sites .push 3924 3943 :=
  AXMacro.push_realizes ax_gate_push_3924_bound

theorem ax_gate_copyD_3943_bound : CopyToT.Bound Program.sites 4 3943 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyD_3943 : AXMacro.Realizes Program.sites .copyD 3943 3950 :=
  AXMacro.copyD_realizes ax_gate_copyD_3943_bound

theorem ax_gate_cons_3950_unpair_bound : UnpairPartial.Bound Program.sites 3950 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3950_pair_bound : AXPair.Bound Program.sites 3930 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3950_times4_bound : AXTimes4.Bound Program.sites 3971 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3950 : AXMacro.Realizes Program.sites .cons 3950 3977 :=
  AXMacro.cons_realizes ax_gate_cons_3950_unpair_bound ax_gate_cons_3950_pair_bound
    ax_gate_cons_3950_times4_bound

theorem ax_gate_inc_3977_bound :
    resolveAt Program.sites 3977 = some (.inc 1 (some 3978)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_3977 : AXMacro.Realizes Program.sites .incT 3977 3978 :=
  AXMacro.inc_realizes ax_gate_inc_3977_bound

theorem ax_gate_inc_3978_bound :
    resolveAt Program.sites 3978 = some (.inc 1 (some 3979)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_3978 : AXMacro.Realizes Program.sites .incT 3978 3979 :=
  AXMacro.inc_realizes ax_gate_inc_3978_bound

theorem ax_gate_push_3979_bound : AXPushParam.Bound Program.sites 3954 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_3979 : AXMacro.Realizes Program.sites .push 3979 3998 :=
  AXMacro.push_realizes ax_gate_push_3979_bound

theorem ax_gate_inc_3998_bound :
    resolveAt Program.sites 3998 = some (.inc 1 (some 3999)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_3998 : AXMacro.Realizes Program.sites .incT 3998 3999 :=
  AXMacro.inc_realizes ax_gate_inc_3998_bound

theorem ax_gate_cons_3999_unpair_bound : UnpairPartial.Bound Program.sites 3999 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3999_pair_bound : AXPair.Bound Program.sites 3979 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3999_times4_bound : AXTimes4.Bound Program.sites 4020 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_3999 : AXMacro.Realizes Program.sites .cons 3999 4026 :=
  AXMacro.cons_realizes ax_gate_cons_3999_unpair_bound ax_gate_cons_3999_pair_bound
    ax_gate_cons_3999_times4_bound

theorem ax_gate_cons_4026_unpair_bound : UnpairPartial.Bound Program.sites 4026 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_4026_pair_bound : AXPair.Bound Program.sites 4006 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_4026_times4_bound : AXTimes4.Bound Program.sites 4047 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_4026 : AXMacro.Realizes Program.sites .cons 4026 4053 :=
  AXMacro.cons_realizes ax_gate_cons_4026_unpair_bound ax_gate_cons_4026_pair_bound
    ax_gate_cons_4026_times4_bound

theorem ax_gate_push_4053_bound : AXPushParam.Bound Program.sites 4028 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_4053 : AXMacro.Realizes Program.sites .push 4053 4072 :=
  AXMacro.push_realizes ax_gate_push_4053_bound

theorem ax_gate_copyA_4072_bound : CopyToT.Bound Program.sites 3 4072 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_copyA_4072 : AXMacro.Realizes Program.sites .copyA 4072 4079 :=
  AXMacro.copyA_realizes ax_gate_copyA_4072_bound

theorem ax_gate_cons_4079_unpair_bound : UnpairPartial.Bound Program.sites 4079 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_4079_pair_bound : AXPair.Bound Program.sites 4059 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_4079_times4_bound : AXTimes4.Bound Program.sites 4100 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_4079 : AXMacro.Realizes Program.sites .cons 4079 4106 :=
  AXMacro.cons_realizes ax_gate_cons_4079_unpair_bound ax_gate_cons_4079_pair_bound
    ax_gate_cons_4079_times4_bound

theorem ax_gate_inc_4106_bound :
    resolveAt Program.sites 4106 = some (.inc 1 (some 4107)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_4106 : AXMacro.Realizes Program.sites .incT 4106 4107 :=
  AXMacro.inc_realizes ax_gate_inc_4106_bound

theorem ax_gate_inc_4107_bound :
    resolveAt Program.sites 4107 = some (.inc 1 (some 4108)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_4107 : AXMacro.Realizes Program.sites .incT 4107 4108 :=
  AXMacro.inc_realizes ax_gate_inc_4107_bound

theorem ax_gate_cons_4108_unpair_bound : UnpairPartial.Bound Program.sites 4108 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_4108_pair_bound : AXPair.Bound Program.sites 4088 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_4108_times4_bound : AXTimes4.Bound Program.sites 4129 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_4108 : AXMacro.Realizes Program.sites .cons 4108 4135 :=
  AXMacro.cons_realizes ax_gate_cons_4108_unpair_bound ax_gate_cons_4108_pair_bound
    ax_gate_cons_4108_times4_bound

theorem ax_gate_cons_4135_unpair_bound : UnpairPartial.Bound Program.sites 4135 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_4135_pair_bound : AXPair.Bound Program.sites 4115 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_4135_times4_bound : AXTimes4.Bound Program.sites 4156 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_4135 : AXMacro.Realizes Program.sites .cons 4135 4162 :=
  AXMacro.cons_realizes ax_gate_cons_4135_unpair_bound ax_gate_cons_4135_pair_bound
    ax_gate_cons_4135_times4_bound

theorem ax_gate_push_4162_bound : AXPushParam.Bound Program.sites 4137 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_push_4162 : AXMacro.Realizes Program.sites .push 4162 4181 :=
  AXMacro.push_realizes ax_gate_push_4162_bound

theorem ax_gate_inc_4181_bound :
    resolveAt Program.sites 4181 = some (.inc 1 (some 4182)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_gate_inc_4181 : AXMacro.Realizes Program.sites .incT 4181 4182 :=
  AXMacro.inc_realizes ax_gate_inc_4181_bound

theorem ax_gate_cons_4182_unpair_bound : UnpairPartial.Bound Program.sites 4182 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_4182_pair_bound : AXPair.Bound Program.sites 4162 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_4182_times4_bound : AXTimes4.Bound Program.sites 4203 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_gate_cons_4182 : AXMacro.Realizes Program.sites .cons 4182 4209 :=
  AXMacro.cons_realizes ax_gate_cons_4182_unpair_bound ax_gate_cons_4182_pair_bound
    ax_gate_cons_4182_times4_bound

theorem ax_gate_plan : AXMacro.Plan Program.sites 2258 4209 axGateProgram := by
  apply AXMacro.Plan.cons ax_gate_push_2258
  apply AXMacro.Plan.cons ax_gate_copyH_2277
  apply AXMacro.Plan.cons ax_gate_push_2284
  apply AXMacro.Plan.cons ax_gate_copyD_2303
  apply AXMacro.Plan.cons ax_gate_cons_2310
  apply AXMacro.Plan.cons ax_gate_inc_2337
  apply AXMacro.Plan.cons ax_gate_inc_2338
  apply AXMacro.Plan.cons ax_gate_inc_2339
  apply AXMacro.Plan.cons ax_gate_push_2340
  apply AXMacro.Plan.cons ax_gate_copyH_2359
  apply AXMacro.Plan.cons ax_gate_push_2366
  apply AXMacro.Plan.cons ax_gate_copyD_2385
  apply AXMacro.Plan.cons ax_gate_cons_2392
  apply AXMacro.Plan.cons ax_gate_inc_2419
  apply AXMacro.Plan.cons ax_gate_inc_2420
  apply AXMacro.Plan.cons ax_gate_inc_2421
  apply AXMacro.Plan.cons ax_gate_push_2422
  apply AXMacro.Plan.cons ax_gate_copyA_2441
  apply AXMacro.Plan.cons ax_gate_cons_2448
  apply AXMacro.Plan.cons ax_gate_inc_2475
  apply AXMacro.Plan.cons ax_gate_inc_2476
  apply AXMacro.Plan.cons ax_gate_cons_2477
  apply AXMacro.Plan.cons ax_gate_push_2504
  apply AXMacro.Plan.cons ax_gate_copyH_2523
  apply AXMacro.Plan.cons ax_gate_push_2530
  apply AXMacro.Plan.cons ax_gate_copyD_2549
  apply AXMacro.Plan.cons ax_gate_cons_2556
  apply AXMacro.Plan.cons ax_gate_inc_2583
  apply AXMacro.Plan.cons ax_gate_push_2584
  apply AXMacro.Plan.cons ax_gate_copyH_2603
  apply AXMacro.Plan.cons ax_gate_push_2610
  apply AXMacro.Plan.cons ax_gate_copyD_2629
  apply AXMacro.Plan.cons ax_gate_cons_2636
  apply AXMacro.Plan.cons ax_gate_inc_2663
  apply AXMacro.Plan.cons ax_gate_push_2664
  apply AXMacro.Plan.cons ax_gate_copyA_2683
  apply AXMacro.Plan.cons ax_gate_cons_2690
  apply AXMacro.Plan.cons ax_gate_inc_2717
  apply AXMacro.Plan.cons ax_gate_inc_2718
  apply AXMacro.Plan.cons ax_gate_cons_2719
  apply AXMacro.Plan.cons ax_gate_push_2746
  apply AXMacro.Plan.cons ax_gate_copyA_2765
  apply AXMacro.Plan.cons ax_gate_push_2772
  apply AXMacro.Plan.cons ax_gate_copyD_2791
  apply AXMacro.Plan.cons ax_gate_cons_2798
  apply AXMacro.Plan.cons ax_gate_inc_2825
  apply AXMacro.Plan.cons ax_gate_push_2826
  apply AXMacro.Plan.cons ax_gate_copyH_2845
  apply AXMacro.Plan.cons ax_gate_push_2852
  apply AXMacro.Plan.cons ax_gate_copyA_2871
  apply AXMacro.Plan.cons ax_gate_cons_2878
  apply AXMacro.Plan.cons ax_gate_inc_2905
  apply AXMacro.Plan.cons ax_gate_push_2906
  apply AXMacro.Plan.cons ax_gate_copyD_2925
  apply AXMacro.Plan.cons ax_gate_push_2932
  apply AXMacro.Plan.cons ax_gate_copyA_2951
  apply AXMacro.Plan.cons ax_gate_cons_2958
  apply AXMacro.Plan.cons ax_gate_inc_2985
  apply AXMacro.Plan.cons ax_gate_cons_2986
  apply AXMacro.Plan.cons ax_gate_push_3013
  apply AXMacro.Plan.cons ax_gate_copyA_3032
  apply AXMacro.Plan.cons ax_gate_cons_3039
  apply AXMacro.Plan.cons ax_gate_inc_3066
  apply AXMacro.Plan.cons ax_gate_inc_3067
  apply AXMacro.Plan.cons ax_gate_push_3068
  apply AXMacro.Plan.cons ax_gate_copyA_3087
  apply AXMacro.Plan.cons ax_gate_push_3094
  apply AXMacro.Plan.cons ax_gate_copyD_3113
  apply AXMacro.Plan.cons ax_gate_cons_3120
  apply AXMacro.Plan.cons ax_gate_inc_3147
  apply AXMacro.Plan.cons ax_gate_push_3148
  apply AXMacro.Plan.cons ax_gate_copyA_3167
  apply AXMacro.Plan.cons ax_gate_cons_3174
  apply AXMacro.Plan.cons ax_gate_push_3201
  apply AXMacro.Plan.cons ax_gate_copyD_3220
  apply AXMacro.Plan.cons ax_gate_cons_3227
  apply AXMacro.Plan.cons ax_gate_inc_3254
  apply AXMacro.Plan.cons ax_gate_inc_3255
  apply AXMacro.Plan.cons ax_gate_push_3256
  apply AXMacro.Plan.cons ax_gate_copyA_3275
  apply AXMacro.Plan.cons ax_gate_cons_3282
  apply AXMacro.Plan.cons ax_gate_push_3309
  apply AXMacro.Plan.cons ax_gate_copyD_3328
  apply AXMacro.Plan.cons ax_gate_cons_3335
  apply AXMacro.Plan.cons ax_gate_inc_3362
  apply AXMacro.Plan.cons ax_gate_inc_3363
  apply AXMacro.Plan.cons ax_gate_cons_3364
  apply AXMacro.Plan.cons ax_gate_push_3391
  apply AXMacro.Plan.cons ax_gate_copyH_3410
  apply AXMacro.Plan.cons ax_gate_cons_3417
  apply AXMacro.Plan.cons ax_gate_inc_3444
  apply AXMacro.Plan.cons ax_gate_inc_3445
  apply AXMacro.Plan.cons ax_gate_push_3446
  apply AXMacro.Plan.cons ax_gate_copyA_3465
  apply AXMacro.Plan.cons ax_gate_cons_3472
  apply AXMacro.Plan.cons ax_gate_push_3499
  apply AXMacro.Plan.cons ax_gate_copyH_3518
  apply AXMacro.Plan.cons ax_gate_cons_3525
  apply AXMacro.Plan.cons ax_gate_inc_3552
  apply AXMacro.Plan.cons ax_gate_inc_3553
  apply AXMacro.Plan.cons ax_gate_push_3554
  apply AXMacro.Plan.cons ax_gate_inc_3573
  apply AXMacro.Plan.cons ax_gate_cons_3574
  apply AXMacro.Plan.cons ax_gate_cons_3601
  apply AXMacro.Plan.cons ax_gate_push_3628
  apply AXMacro.Plan.cons ax_gate_copyD_3647
  apply AXMacro.Plan.cons ax_gate_cons_3654
  apply AXMacro.Plan.cons ax_gate_inc_3681
  apply AXMacro.Plan.cons ax_gate_inc_3682
  apply AXMacro.Plan.cons ax_gate_push_3683
  apply AXMacro.Plan.cons ax_gate_copyA_3702
  apply AXMacro.Plan.cons ax_gate_push_3709
  apply AXMacro.Plan.cons ax_gate_copyD_3728
  apply AXMacro.Plan.cons ax_gate_cons_3735
  apply AXMacro.Plan.cons ax_gate_inc_3762
  apply AXMacro.Plan.cons ax_gate_push_3763
  apply AXMacro.Plan.cons ax_gate_copyA_3782
  apply AXMacro.Plan.cons ax_gate_cons_3789
  apply AXMacro.Plan.cons ax_gate_push_3816
  apply AXMacro.Plan.cons ax_gate_copyD_3835
  apply AXMacro.Plan.cons ax_gate_cons_3842
  apply AXMacro.Plan.cons ax_gate_inc_3869
  apply AXMacro.Plan.cons ax_gate_inc_3870
  apply AXMacro.Plan.cons ax_gate_push_3871
  apply AXMacro.Plan.cons ax_gate_copyA_3890
  apply AXMacro.Plan.cons ax_gate_cons_3897
  apply AXMacro.Plan.cons ax_gate_push_3924
  apply AXMacro.Plan.cons ax_gate_copyD_3943
  apply AXMacro.Plan.cons ax_gate_cons_3950
  apply AXMacro.Plan.cons ax_gate_inc_3977
  apply AXMacro.Plan.cons ax_gate_inc_3978
  apply AXMacro.Plan.cons ax_gate_push_3979
  apply AXMacro.Plan.cons ax_gate_inc_3998
  apply AXMacro.Plan.cons ax_gate_cons_3999
  apply AXMacro.Plan.cons ax_gate_cons_4026
  apply AXMacro.Plan.cons ax_gate_push_4053
  apply AXMacro.Plan.cons ax_gate_copyA_4072
  apply AXMacro.Plan.cons ax_gate_cons_4079
  apply AXMacro.Plan.cons ax_gate_inc_4106
  apply AXMacro.Plan.cons ax_gate_inc_4107
  apply AXMacro.Plan.cons ax_gate_cons_4108
  apply AXMacro.Plan.cons ax_gate_cons_4135
  apply AXMacro.Plan.cons ax_gate_push_4162
  apply AXMacro.Plan.cons ax_gate_inc_4181
  apply AXMacro.Plan.cons ax_gate_cons_4182
  exact .nil 4209

/-- The raw gate is constructed for all codes, before collision testing. -/
theorem ax_gate_code_steps (s : AXMacro.Store) (bottom : Nat) (frame : Registers) :
    ∃ n, Steps Program.sites n (AXMacro.configAt 2258 s bottom frame)
      (AXMacro.configAt 4209
        {s with t := K214.Numeric.gateCode s.h s.d s.a, stack := s.t :: s.stack}
        bottom frame) := by
  have he : AXMacro.run axGateProgram s =
      some {s with t := K214.Numeric.gateCode s.h s.d s.a, stack := s.t :: s.stack} := by
    set_option maxRecDepth 2048 in
      simp only [axGateProgram, AXMacro.run, AXMacro.exec, Option.bind_some,
        AXCode.wim, Cantor.implication, K214.Numeric.gateCode, K214.Numeric.coreCode,
        K214.Numeric.closureCode, K214.Numeric.responseCode, K214.Numeric.subCode,
        K214.Numeric.requestCode, PA196.Logic.eqVac, PA196.Logic.memVac,
        PA196.Logic.wim, PA196.Logic.wel, PA196.Logic.weq, PA196.Logic.wal,
        PA196.Logic.wn, Nat.zero_add, Nat.add_assoc]
  exact AXMacro.Plan.sound ax_gate_plan s
    {s with t := K214.Numeric.gateCode s.h s.d s.a, stack := s.t :: s.stack}
    he bottom frame

end K214.Source

namespace K214.Source.AXCollision
open M6.Source
structure Store where
  t : Nat
  a : Nat
  d : Nat
  h : Nat
  x : Nat
  y : Nat
  frame : Registers
def registers (s : Store) : Registers := fun r =>
  if r = 1 then s.t else if r = 3 then s.a else if r = 4 then s.d else if r = 5 then s.h else if r = 6 then s.x else if r = 7 then s.y else s.frame r
def configAt (pc : Nat) (s : Store) : Configuration := ⟨.at pc,registers s⟩
private theorem write_t (s : Store) (v : Nat) :
    write (registers s) 1 v = registers {s with t := v} := by
  funext r
  by_cases h1 : r = 1 <;> by_cases h3 : r = 3 <;> by_cases h4 : r = 4 <;> by_cases h5 : r = 5 <;> by_cases h6 : r = 6 <;> by_cases h7 : r = 7 <;>
    simp_all [write,registers]
private theorem write_a (s : Store) (v : Nat) :
    write (registers s) 3 v = registers {s with a := v} := by
  funext r
  by_cases h1 : r = 1 <;> by_cases h3 : r = 3 <;> by_cases h4 : r = 4 <;> by_cases h5 : r = 5 <;> by_cases h6 : r = 6 <;> by_cases h7 : r = 7 <;>
    simp_all [write,registers]
private theorem write_d (s : Store) (v : Nat) :
    write (registers s) 4 v = registers {s with d := v} := by
  funext r
  by_cases h1 : r = 1 <;> by_cases h3 : r = 3 <;> by_cases h4 : r = 4 <;> by_cases h5 : r = 5 <;> by_cases h6 : r = 6 <;> by_cases h7 : r = 7 <;>
    simp_all [write,registers]
private theorem write_h (s : Store) (v : Nat) :
    write (registers s) 5 v = registers {s with h := v} := by
  funext r
  by_cases h1 : r = 1 <;> by_cases h3 : r = 3 <;> by_cases h4 : r = 4 <;> by_cases h5 : r = 5 <;> by_cases h6 : r = 6 <;> by_cases h7 : r = 7 <;>
    simp_all [write,registers]
private theorem write_x (s : Store) (v : Nat) :
    write (registers s) 6 v = registers {s with x := v} := by
  funext r
  by_cases h1 : r = 1 <;> by_cases h3 : r = 3 <;> by_cases h4 : r = 4 <;> by_cases h5 : r = 5 <;> by_cases h6 : r = 6 <;> by_cases h7 : r = 7 <;>
    simp_all [write,registers]
private theorem write_y (s : Store) (v : Nat) :
    write (registers s) 7 v = registers {s with y := v} := by
  funext r
  by_cases h1 : r = 1 <;> by_cases h3 : r = 3 <;> by_cases h4 : r = 4 <;> by_cases h5 : r = 5 <;> by_cases h6 : r = 6 <;> by_cases h7 : r = 7 <;>
    simp_all [write,registers]
private theorem row4209 : resolveAt Program.sites 4209 = some (.dec 3 (some 4213) (some 4210)) := by
  rw [Program.resolve_tree]
  decide +kernel
theorem step_4209 (s : Store) : step Program.sites (configAt 4209 s) = if s.a=0 then configAt 4213 s else configAt 4210 {s with a := s.a-1} := by
  change step Program.sites ⟨.at 4209,registers s⟩ = _
  rw [step_of_resolved row4209]
  by_cases hz : s.a = 0
  all_goals simp_all [execute,destination,configAt,write_t,write_a,write_d,write_h,write_x,write_y,registers]
private theorem row4210 : resolveAt Program.sites 4210 = some (.inc 7 (some 4211)) := by
  rw [Program.resolve_tree]
  decide +kernel
theorem step_4210 (s : Store) : step Program.sites (configAt 4210 s) = configAt 4211 {s with y := s.y+1} := by
  change step Program.sites ⟨.at 4210,registers s⟩ = _
  rw [step_of_resolved row4210]
  all_goals simp_all [execute,destination,configAt,write_t,write_a,write_d,write_h,write_x,write_y,registers]
private theorem row4211 : resolveAt Program.sites 4211 = some (.inc 6 (some 4212)) := by
  rw [Program.resolve_tree]
  decide +kernel
theorem step_4211 (s : Store) : step Program.sites (configAt 4211 s) = configAt 4212 {s with x := s.x+1} := by
  change step Program.sites ⟨.at 4211,registers s⟩ = _
  rw [step_of_resolved row4211]
  all_goals simp_all [execute,destination,configAt,write_t,write_a,write_d,write_h,write_x,write_y,registers]
private theorem row4212 : resolveAt Program.sites 4212 = some (.jump (some 4209)) := by
  rw [Program.resolve_tree]
  decide +kernel
theorem step_4212 (s : Store) : step Program.sites (configAt 4212 s) = configAt 4209 s := by
  change step Program.sites ⟨.at 4212,registers s⟩ = _
  rw [step_of_resolved row4212]
  all_goals simp_all [execute,destination,configAt,write_t,write_a,write_d,write_h,write_x,write_y,registers]
private theorem row4225 : resolveAt Program.sites 4225 = some (.dec 7 (some 4228) (some 4226)) := by
  rw [Program.resolve_tree]
  decide +kernel
theorem step_4225 (s : Store) : step Program.sites (configAt 4225 s) = if s.y=0 then configAt 4228 s else configAt 4226 {s with y := s.y-1} := by
  change step Program.sites ⟨.at 4225,registers s⟩ = _
  rw [step_of_resolved row4225]
  by_cases hz : s.y = 0
  all_goals simp_all [execute,destination,configAt,write_t,write_a,write_d,write_h,write_x,write_y,registers]
private theorem row4226 : resolveAt Program.sites 4226 = some (.inc 6 (some 4227)) := by
  rw [Program.resolve_tree]
  decide +kernel
theorem step_4226 (s : Store) : step Program.sites (configAt 4226 s) = configAt 4227 {s with x := s.x+1} := by
  change step Program.sites ⟨.at 4226,registers s⟩ = _
  rw [step_of_resolved row4226]
  all_goals simp_all [execute,destination,configAt,write_t,write_a,write_d,write_h,write_x,write_y,registers]
private theorem row4227 : resolveAt Program.sites 4227 = some (.jump (some 4225)) := by
  rw [Program.resolve_tree]
  decide +kernel
theorem step_4227 (s : Store) : step Program.sites (configAt 4227 s) = configAt 4225 s := by
  change step Program.sites ⟨.at 4227,registers s⟩ = _
  rw [step_of_resolved row4227]
  all_goals simp_all [execute,destination,configAt,write_t,write_a,write_d,write_h,write_x,write_y,registers]
private theorem row4228 : resolveAt Program.sites 4228 = some (.dec 4 (some 4231) (some 4229)) := by
  rw [Program.resolve_tree]
  decide +kernel
theorem step_4228 (s : Store) : step Program.sites (configAt 4228 s) = if s.d=0 then configAt 4231 s else configAt 4229 {s with d := s.d-1} := by
  change step Program.sites ⟨.at 4228,registers s⟩ = _
  rw [step_of_resolved row4228]
  by_cases hz : s.d = 0
  all_goals simp_all [execute,destination,configAt,write_t,write_a,write_d,write_h,write_x,write_y,registers]
private theorem row4229 : resolveAt Program.sites 4229 = some (.inc 5 (some 4230)) := by
  rw [Program.resolve_tree]
  decide +kernel
theorem step_4229 (s : Store) : step Program.sites (configAt 4229 s) = configAt 4230 {s with h := s.h+1} := by
  change step Program.sites ⟨.at 4229,registers s⟩ = _
  rw [step_of_resolved row4229]
  all_goals simp_all [execute,destination,configAt,write_t,write_a,write_d,write_h,write_x,write_y,registers]
private theorem row4230 : resolveAt Program.sites 4230 = some (.jump (some 4228)) := by
  rw [Program.resolve_tree]
  decide +kernel
theorem step_4230 (s : Store) : step Program.sites (configAt 4230 s) = configAt 4228 s := by
  change step Program.sites ⟨.at 4230,registers s⟩ = _
  rw [step_of_resolved row4230]
  all_goals simp_all [execute,destination,configAt,write_t,write_a,write_d,write_h,write_x,write_y,registers]
private theorem row4243 : resolveAt Program.sites 4243 = some (.jump (some 4350)) := by
  rw [Program.resolve_tree]
  decide +kernel
theorem step_4243 (s : Store) : step Program.sites (configAt 4243 s) = configAt 4350 s := by
  change step Program.sites ⟨.at 4243,registers s⟩ = _
  rw [step_of_resolved row4243]
  all_goals simp_all [execute,destination,configAt,write_t,write_a,write_d,write_h,write_x,write_y,registers]

theorem comparison_first_bound : M6.Source.AXGateCompare.Bound Program.sites 4213 := by
  unfold M6.Source.AXGateCompare.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem comparison_second_bound : M6.Source.AXGateCompare.Bound Program.sites 4231 := by
  unfold M6.Source.AXGateCompare.Bound
  simp only [Program.resolve_tree]
  decide +kernel

open M6.Source

theorem copy_a (t a d h x y : Nat) (f : Registers) :
    Steps Program.sites (4*a+1) (configAt 4209 ⟨t,a,d,h,x,y,f⟩)
      (configAt 4213 ⟨t,0,d,h,x+a,y+a,f⟩) := by
  induction a generalizing x y with
  | zero =>
    apply Steps.cons
    rw [step_4209]
    simp only [↓reduceIte,Nat.add_zero]
    exact Steps.refl _
  | succ a ih =>
    have he : 4*(a+1)+1 = (4*a+1)+1+1+1+1 := by omega
    rw [he]
    apply Steps.cons
    rw [step_4209]
    simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
    apply Steps.cons
    rw [step_4210]
    apply Steps.cons
    rw [step_4211]
    apply Steps.cons
    rw [step_4212]
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (x+1) (y+1)

theorem y_to_x (t a d h x y : Nat) (f : Registers) :
    Steps Program.sites (3*y+1) (configAt 4225 ⟨t,a,d,h,x,y,f⟩)
      (configAt 4228 ⟨t,a,d,h,x+y,0,f⟩) := by
  induction y generalizing x with
  | zero =>
    apply Steps.cons
    rw [step_4225]
    simp only [↓reduceIte,Nat.add_zero]
    exact Steps.refl _
  | succ y ih =>
    have he : 3*(y+1)+1 = (3*y+1)+1+1+1 := by omega
    rw [he]
    apply Steps.cons
    rw [step_4225]
    simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
    apply Steps.cons
    rw [step_4226]
    apply Steps.cons
    rw [step_4227]
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (x+1)

theorem d_to_h (t a d h x y : Nat) (f : Registers) :
    Steps Program.sites (3*d+1) (configAt 4228 ⟨t,a,d,h,x,y,f⟩)
      (configAt 4231 ⟨t,a,0,h+d,x,y,f⟩) := by
  induction d generalizing h with
  | zero =>
    apply Steps.cons
    rw [step_4228]
    simp only [↓reduceIte,Nat.add_zero]
    exact Steps.refl _
  | succ d ih =>
    have he : 3*(d+1)+1 = (3*d+1)+1+1+1 := by omega
    rw [he]
    apply Steps.cons
    rw [step_4228]
    simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
    apply Steps.cons
    rw [step_4229]
    apply Steps.cons
    rw [step_4230]
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (h+1)

private theorem compare_registers (t a d h x y t' h' x' : Nat) (f : Registers) :
    M6.Source.AXGateCompare.registers ⟨t',h',x',registers ⟨t,a,d,h,x,y,f⟩⟩ =
      registers ⟨t',a,d,h',x',y,f⟩ := by
  funext r
  by_cases h1 : r = 1 <;> by_cases h3 : r = 3 <;> by_cases h4 : r = 4 <;>
    by_cases h5 : r = 5 <;> by_cases h6 : r = 6 <;> by_cases h7 : r = 7 <;>
    simp_all [registers,M6.Source.AXGateCompare.registers]

theorem comparison {base : Nat} (hb : M6.Source.AXGateCompare.Bound Program.sites base)
    (t a d h x y : Nat) (f : Registers) :
    ∃ n, 0 < n ∧ Steps Program.sites n (configAt base ⟨t,a,d,h,x,y,f⟩)
      (configAt (base+12) ⟨if h=x then 0 else t,a,d,0,0,y,f⟩) := by
  obtain ⟨n,hn,hs⟩ := M6.Source.AXGateCompare.compare hb t h x (registers ⟨t,a,d,h,x,y,f⟩)
  refine ⟨n,hn,?_⟩
  simpa only [M6.Source.AXGateCompare.configAt,compare_registers,configAt,Nat.add_zero] using hs

/-- The actual final AX gate clears all five work registers. It preserves the
formula stack W and every unrelated register, and sets T to zero when either
comparison matches the original A; otherwise it preserves T. -/
theorem gate (t a d h : Nat) (f : Registers) :
    ∃ n, 0 < n ∧ Steps Program.sites n (configAt 4209 ⟨t,a,d,h,0,0,f⟩)
      (configAt 4350 ⟨if d=a ∨ h=a then 0 else t,0,0,0,0,0,f⟩) := by
  have first : Steps Program.sites (4*a+1) (configAt 4209 ⟨t,a,d,h,0,0,f⟩)
      (configAt 4213 ⟨t,0,d,h,a,a,f⟩) := by
    simpa only [Nat.zero_add] using copy_a t a d h 0 0 f
  obtain ⟨n,hn,second⟩ := comparison comparison_first_bound t 0 d h a a f
  have third := y_to_x (if h=a then 0 else t) 0 d 0 0 a f
  have fourth := d_to_h (if h=a then 0 else t) 0 d 0 a 0 f
  obtain ⟨m,hm,fifth⟩ := comparison comparison_second_bound (if h=a then 0 else t) 0 0 d a 0 f
  have sixth : Steps Program.sites 1
      (configAt 4243 ⟨if d=a then 0 else if h=a then 0 else t,0,0,0,0,0,f⟩)
      (configAt 4350 ⟨if d=a then 0 else if h=a then 0 else t,0,0,0,0,0,f⟩) := by
    apply Steps.cons
    rw [step_4243]
    exact Steps.refl _
  have third' := third
  have fourth' := fourth
  simp only [Nat.zero_add] at third' fourth'
  have all := ((((first.append second).append third').append fourth').append fifth).append sixth
  refine ⟨(4*a+1)+n+(3*a+1)+(3*d+1)+m+1,by omega,?_⟩
  by_cases hd : d=a <;> by_cases hh : h=a <;> simpa only [hd,hh,↓reduceIte,or_self,or_false,false_or] using all

end K214.Source.AXCollision

namespace K214.Source
open M6.Source

private theorem collision_registers (s : AXMacro.Store) (t a d h bottom : Nat)
    (frame : Registers) :
    AXCollision.registers ⟨t, a, d, h, 0, 0, AXMacro.registers s bottom frame⟩ =
      AXMacro.registers {s with t := t, a := a, d := d, h := h} bottom frame := by
  funext r
  by_cases h1 : r = 1 <;> by_cases h2 : r = 2 <;> by_cases h3 : r = 3 <;>
    by_cases h4 : r = 4 <;> by_cases h5 : r = 5 <;> by_cases h6 : r = 6 <;>
    by_cases h7 : r = 7 <;> by_cases h8 : r = 8 <;>
    simp_all [AXCollision.registers, AXMacro.registers]

/-- Both collision cases and the noncollision case clear the same work registers. -/
theorem ax_collision_steps (s : AXMacro.Store) (bottom : Nat) (frame : Registers) :
    ∃ n, 0 < n ∧ Steps Program.sites n (AXMacro.configAt 4209 s bottom frame)
      (AXMacro.configAt 4350
        {s with t := (if s.d = s.a ∨ s.h = s.a then 0 else s.t), a := 0, d := 0, h := 0}
        bottom frame) := by
  obtain ⟨n, hn, hs⟩ := AXCollision.gate s.t s.a s.d s.h (AXMacro.registers s bottom frame)
  exact ⟨n, hn, by
    simpa only [AXCollision.configAt, collision_registers, AXMacro.configAt] using hs⟩

/-- The complete AX body, including rejected collisions and all register resets. -/
theorem ax_full_steps (t a d h y x tail bottom : Nat)
    (stack : List Nat) (frame : Registers) :
    ∃ n, 0 < n ∧ Steps Program.sites n
      (AXMacro.configAt 50 ⟨t, a, d, h, Cantor.pair y (Cantor.pair x tail), stack⟩ bottom frame)
      (AXMacro.configAt 4350
        ⟨K214.Numeric.gateValue (h + y) (d + x) a, 0, 0, 0, tail,
          K214.Numeric.nativeHeads (d + x) (h + y) a d h ++ t :: stack⟩ bottom frame) := by
  let s : AXMacro.Store :=
    ⟨PA196.Logic.head6 (d + x) a (h + y), a, d + x, h + y, tail,
      K214.Numeric.nativeHead5 (d + x) (h + y) ::
      PA196.Logic.head4 (h + y) (d + x) a ::
      PA196.Logic.head3 (h + y) (d + x) a ::
      PA196.Logic.head2 (d + x) a (h + y) ::
      PA196.Logic.head1 (d + x) (h + y) ::
      PA196.Logic.rho8 (d + x) a (h + y) d :: PA196.Logic.wal d h :: t :: stack⟩
  let gateStore : AXMacro.Store :=
    {s with t := K214.Numeric.gateCode s.h s.d s.a, stack := s.t :: s.stack}
  obtain ⟨n, hn⟩ := ax_heads_steps t a d h y x tail bottom stack frame
  obtain ⟨m, hm⟩ := ax_gate_code_steps s bottom frame
  obtain ⟨k, hk, hp⟩ := ax_collision_steps gateStore bottom frame
  refine ⟨n + m + k, by omega, ?_⟩
  simpa only [s, gateStore, K214.Numeric.nativeHeads, List.cons_append, List.nil_append,
    K214.Numeric.gateValue, eq_comm, or_comm] using (hn.append hm).append hp

theorem ax_return_bound : resolveAt Program.sites 4350 = some (.jump (some 25)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_return_step (s : AXMacro.Store) (bottom : Nat) (frame : Registers) :
    Steps Program.sites 1 (AXMacro.configAt 4350 s bottom frame)
      (AXMacro.configAt 25 s bottom frame) := by
  apply Steps.cons
  change Steps Program.sites 0 (step Program.sites ⟨.at 4350, AXMacro.registers s bottom frame⟩) _
  rw [step_of_resolved ax_return_bound]
  exact Steps.refl _

/-- Entry-to-return AX execution; fetch/dispatch before row50 remains separate. -/
theorem ax_return_steps (t a d h y x tail bottom : Nat)
    (stack : List Nat) (frame : Registers) :
    ∃ n, 0 < n ∧ Steps Program.sites n
      (AXMacro.configAt 50 ⟨t, a, d, h, Cantor.pair y (Cantor.pair x tail), stack⟩ bottom frame)
      (AXMacro.configAt 25
        ⟨K214.Numeric.gateValue (h + y) (d + x) a, 0, 0, 0, tail,
          K214.Numeric.nativeHeads (d + x) (h + y) a d h ++ t :: stack⟩ bottom frame) := by
  obtain ⟨n, hn, hs⟩ := ax_full_steps t a d h y x tail bottom stack frame
  exact ⟨n + 1, by omega, hs.append (ax_return_step _ bottom frame)⟩

end K214.Source
