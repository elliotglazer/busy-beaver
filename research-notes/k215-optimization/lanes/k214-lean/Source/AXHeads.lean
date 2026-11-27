module
public import Champion.K214.Source.AXRho8
public import Champion.K214.Source.Head5

/-!
The remaining ordinary K214 AX heads on their exact source intervals. This
module binds heads 1 through 4 and head 6. It reuses the already checked changed
H5 segment and composes all heads with the checked operand/rho8 prefix. The gate
starts at 2258 and is outside this theorem.
-/

@[expose] public section
namespace K214.Source
open M6.Source

/-- Exact source operation sequence for head 1. -/
def axHead1Program : List AXMacro.Op :=
  [.push, .copyH, .push, .copyD, .cons, .incT, .incT, .push, .incT, .cons, .push, .copyD, .cons, .incT, .incT, .push, .incT, .cons, .push, .copyH, .cons]

theorem ax_head1_push_503_bound : AXPushParam.Bound Program.sites 478 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head1_push_503 : AXMacro.Realizes Program.sites .push 503 522 :=
  AXMacro.push_realizes ax_head1_push_503_bound

theorem ax_head1_copyH_522_bound : CopyToT.Bound Program.sites 5 522 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head1_copyH_522 : AXMacro.Realizes Program.sites .copyH 522 529 :=
  AXMacro.copyH_realizes ax_head1_copyH_522_bound

theorem ax_head1_push_529_bound : AXPushParam.Bound Program.sites 504 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head1_push_529 : AXMacro.Realizes Program.sites .push 529 548 :=
  AXMacro.push_realizes ax_head1_push_529_bound

theorem ax_head1_copyD_548_bound : CopyToT.Bound Program.sites 4 548 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head1_copyD_548 : AXMacro.Realizes Program.sites .copyD 548 555 :=
  AXMacro.copyD_realizes ax_head1_copyD_548_bound

theorem ax_head1_cons_555_unpair_bound : UnpairPartial.Bound Program.sites 555 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head1_cons_555_pair_bound : AXPair.Bound Program.sites 535 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head1_cons_555_times4_bound : AXTimes4.Bound Program.sites 576 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head1_cons_555 : AXMacro.Realizes Program.sites .cons 555 582 :=
  AXMacro.cons_realizes ax_head1_cons_555_unpair_bound ax_head1_cons_555_pair_bound
    ax_head1_cons_555_times4_bound

theorem ax_head1_inc_582_bound :
    resolveAt Program.sites 582 = some (.inc 1 (some 583)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_head1_inc_582 : AXMacro.Realizes Program.sites .incT 582 583 :=
  AXMacro.inc_realizes ax_head1_inc_582_bound

theorem ax_head1_inc_583_bound :
    resolveAt Program.sites 583 = some (.inc 1 (some 584)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_head1_inc_583 : AXMacro.Realizes Program.sites .incT 583 584 :=
  AXMacro.inc_realizes ax_head1_inc_583_bound

theorem ax_head1_push_584_bound : AXPushParam.Bound Program.sites 559 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head1_push_584 : AXMacro.Realizes Program.sites .push 584 603 :=
  AXMacro.push_realizes ax_head1_push_584_bound

theorem ax_head1_inc_603_bound :
    resolveAt Program.sites 603 = some (.inc 1 (some 604)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_head1_inc_603 : AXMacro.Realizes Program.sites .incT 603 604 :=
  AXMacro.inc_realizes ax_head1_inc_603_bound

theorem ax_head1_cons_604_unpair_bound : UnpairPartial.Bound Program.sites 604 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head1_cons_604_pair_bound : AXPair.Bound Program.sites 584 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head1_cons_604_times4_bound : AXTimes4.Bound Program.sites 625 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head1_cons_604 : AXMacro.Realizes Program.sites .cons 604 631 :=
  AXMacro.cons_realizes ax_head1_cons_604_unpair_bound ax_head1_cons_604_pair_bound
    ax_head1_cons_604_times4_bound

theorem ax_head1_push_631_bound : AXPushParam.Bound Program.sites 606 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head1_push_631 : AXMacro.Realizes Program.sites .push 631 650 :=
  AXMacro.push_realizes ax_head1_push_631_bound

theorem ax_head1_copyD_650_bound : CopyToT.Bound Program.sites 4 650 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head1_copyD_650 : AXMacro.Realizes Program.sites .copyD 650 657 :=
  AXMacro.copyD_realizes ax_head1_copyD_650_bound

theorem ax_head1_cons_657_unpair_bound : UnpairPartial.Bound Program.sites 657 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head1_cons_657_pair_bound : AXPair.Bound Program.sites 637 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head1_cons_657_times4_bound : AXTimes4.Bound Program.sites 678 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head1_cons_657 : AXMacro.Realizes Program.sites .cons 657 684 :=
  AXMacro.cons_realizes ax_head1_cons_657_unpair_bound ax_head1_cons_657_pair_bound
    ax_head1_cons_657_times4_bound

theorem ax_head1_inc_684_bound :
    resolveAt Program.sites 684 = some (.inc 1 (some 685)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_head1_inc_684 : AXMacro.Realizes Program.sites .incT 684 685 :=
  AXMacro.inc_realizes ax_head1_inc_684_bound

theorem ax_head1_inc_685_bound :
    resolveAt Program.sites 685 = some (.inc 1 (some 686)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_head1_inc_685 : AXMacro.Realizes Program.sites .incT 685 686 :=
  AXMacro.inc_realizes ax_head1_inc_685_bound

theorem ax_head1_push_686_bound : AXPushParam.Bound Program.sites 661 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head1_push_686 : AXMacro.Realizes Program.sites .push 686 705 :=
  AXMacro.push_realizes ax_head1_push_686_bound

theorem ax_head1_inc_705_bound :
    resolveAt Program.sites 705 = some (.inc 1 (some 706)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_head1_inc_705 : AXMacro.Realizes Program.sites .incT 705 706 :=
  AXMacro.inc_realizes ax_head1_inc_705_bound

theorem ax_head1_cons_706_unpair_bound : UnpairPartial.Bound Program.sites 706 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head1_cons_706_pair_bound : AXPair.Bound Program.sites 686 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head1_cons_706_times4_bound : AXTimes4.Bound Program.sites 727 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head1_cons_706 : AXMacro.Realizes Program.sites .cons 706 733 :=
  AXMacro.cons_realizes ax_head1_cons_706_unpair_bound ax_head1_cons_706_pair_bound
    ax_head1_cons_706_times4_bound

theorem ax_head1_push_733_bound : AXPushParam.Bound Program.sites 708 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head1_push_733 : AXMacro.Realizes Program.sites .push 733 752 :=
  AXMacro.push_realizes ax_head1_push_733_bound

theorem ax_head1_copyH_752_bound : CopyToT.Bound Program.sites 5 752 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head1_copyH_752 : AXMacro.Realizes Program.sites .copyH 752 759 :=
  AXMacro.copyH_realizes ax_head1_copyH_752_bound

theorem ax_head1_cons_759_unpair_bound : UnpairPartial.Bound Program.sites 759 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head1_cons_759_pair_bound : AXPair.Bound Program.sites 739 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head1_cons_759_times4_bound : AXTimes4.Bound Program.sites 780 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head1_cons_759 : AXMacro.Realizes Program.sites .cons 759 786 :=
  AXMacro.cons_realizes ax_head1_cons_759_unpair_bound ax_head1_cons_759_pair_bound
    ax_head1_cons_759_times4_bound

theorem ax_head1_plan : AXMacro.Plan Program.sites 503 786 axHead1Program := by
  apply AXMacro.Plan.cons ax_head1_push_503
  apply AXMacro.Plan.cons ax_head1_copyH_522
  apply AXMacro.Plan.cons ax_head1_push_529
  apply AXMacro.Plan.cons ax_head1_copyD_548
  apply AXMacro.Plan.cons ax_head1_cons_555
  apply AXMacro.Plan.cons ax_head1_inc_582
  apply AXMacro.Plan.cons ax_head1_inc_583
  apply AXMacro.Plan.cons ax_head1_push_584
  apply AXMacro.Plan.cons ax_head1_inc_603
  apply AXMacro.Plan.cons ax_head1_cons_604
  apply AXMacro.Plan.cons ax_head1_push_631
  apply AXMacro.Plan.cons ax_head1_copyD_650
  apply AXMacro.Plan.cons ax_head1_cons_657
  apply AXMacro.Plan.cons ax_head1_inc_684
  apply AXMacro.Plan.cons ax_head1_inc_685
  apply AXMacro.Plan.cons ax_head1_push_686
  apply AXMacro.Plan.cons ax_head1_inc_705
  apply AXMacro.Plan.cons ax_head1_cons_706
  apply AXMacro.Plan.cons ax_head1_push_733
  apply AXMacro.Plan.cons ax_head1_copyH_752
  apply AXMacro.Plan.cons ax_head1_cons_759
  exact .nil 786

/-- Exact head 1, saving the previous top and preserving every other field. -/
theorem ax_head1_steps (s : AXMacro.Store) (bottom : Nat) (frame : Registers) :
    ∃ n, Steps Program.sites n (AXMacro.configAt 503 s bottom frame)
      (AXMacro.configAt 786 {s with t := PA196.Logic.head1 s.d s.h, stack := s.t :: s.stack}
        bottom frame) := by
  have he : AXMacro.run axHead1Program s =
      some {s with t := PA196.Logic.head1 s.d s.h, stack := s.t :: s.stack} := by
    simp only [axHead1Program, AXMacro.run, AXMacro.exec, Option.bind_some,
      AXCode.wim, Cantor.implication, PA196.Logic.head1,
      PA196.Logic.wex, PA196.Logic.wn, PA196.Logic.wal, PA196.Logic.wim, Nat.zero_add, Nat.add_assoc]
  exact AXMacro.Plan.sound ax_head1_plan s
    {s with t := PA196.Logic.head1 s.d s.h, stack := s.t :: s.stack} he bottom frame

/-- Exact source operation sequence for head 2. -/
def axHead2Program : List AXMacro.Op :=
  [.push, .copyH, .push, .copyA, .cons, .incT, .incT, .push, .copyD, .cons, .incT, .incT, .push, .copyH, .push, .copyD, .cons, .incT, .incT, .push, .copyA, .cons, .incT, .incT, .cons]

theorem ax_head2_push_786_bound : AXPushParam.Bound Program.sites 761 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head2_push_786 : AXMacro.Realizes Program.sites .push 786 805 :=
  AXMacro.push_realizes ax_head2_push_786_bound

theorem ax_head2_copyH_805_bound : CopyToT.Bound Program.sites 5 805 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head2_copyH_805 : AXMacro.Realizes Program.sites .copyH 805 812 :=
  AXMacro.copyH_realizes ax_head2_copyH_805_bound

theorem ax_head2_push_812_bound : AXPushParam.Bound Program.sites 787 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head2_push_812 : AXMacro.Realizes Program.sites .push 812 831 :=
  AXMacro.push_realizes ax_head2_push_812_bound

theorem ax_head2_copyA_831_bound : CopyToT.Bound Program.sites 3 831 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head2_copyA_831 : AXMacro.Realizes Program.sites .copyA 831 838 :=
  AXMacro.copyA_realizes ax_head2_copyA_831_bound

theorem ax_head2_cons_838_unpair_bound : UnpairPartial.Bound Program.sites 838 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head2_cons_838_pair_bound : AXPair.Bound Program.sites 818 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head2_cons_838_times4_bound : AXTimes4.Bound Program.sites 859 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head2_cons_838 : AXMacro.Realizes Program.sites .cons 838 865 :=
  AXMacro.cons_realizes ax_head2_cons_838_unpair_bound ax_head2_cons_838_pair_bound
    ax_head2_cons_838_times4_bound

theorem ax_head2_inc_865_bound :
    resolveAt Program.sites 865 = some (.inc 1 (some 866)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_head2_inc_865 : AXMacro.Realizes Program.sites .incT 865 866 :=
  AXMacro.inc_realizes ax_head2_inc_865_bound

theorem ax_head2_inc_866_bound :
    resolveAt Program.sites 866 = some (.inc 1 (some 867)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_head2_inc_866 : AXMacro.Realizes Program.sites .incT 866 867 :=
  AXMacro.inc_realizes ax_head2_inc_866_bound

theorem ax_head2_push_867_bound : AXPushParam.Bound Program.sites 842 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head2_push_867 : AXMacro.Realizes Program.sites .push 867 886 :=
  AXMacro.push_realizes ax_head2_push_867_bound

theorem ax_head2_copyD_886_bound : CopyToT.Bound Program.sites 4 886 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head2_copyD_886 : AXMacro.Realizes Program.sites .copyD 886 893 :=
  AXMacro.copyD_realizes ax_head2_copyD_886_bound

theorem ax_head2_cons_893_unpair_bound : UnpairPartial.Bound Program.sites 893 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head2_cons_893_pair_bound : AXPair.Bound Program.sites 873 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head2_cons_893_times4_bound : AXTimes4.Bound Program.sites 914 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head2_cons_893 : AXMacro.Realizes Program.sites .cons 893 920 :=
  AXMacro.cons_realizes ax_head2_cons_893_unpair_bound ax_head2_cons_893_pair_bound
    ax_head2_cons_893_times4_bound

theorem ax_head2_inc_920_bound :
    resolveAt Program.sites 920 = some (.inc 1 (some 921)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_head2_inc_920 : AXMacro.Realizes Program.sites .incT 920 921 :=
  AXMacro.inc_realizes ax_head2_inc_920_bound

theorem ax_head2_inc_921_bound :
    resolveAt Program.sites 921 = some (.inc 1 (some 922)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_head2_inc_921 : AXMacro.Realizes Program.sites .incT 921 922 :=
  AXMacro.inc_realizes ax_head2_inc_921_bound

theorem ax_head2_push_922_bound : AXPushParam.Bound Program.sites 897 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head2_push_922 : AXMacro.Realizes Program.sites .push 922 941 :=
  AXMacro.push_realizes ax_head2_push_922_bound

theorem ax_head2_copyH_941_bound : CopyToT.Bound Program.sites 5 941 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head2_copyH_941 : AXMacro.Realizes Program.sites .copyH 941 948 :=
  AXMacro.copyH_realizes ax_head2_copyH_941_bound

theorem ax_head2_push_948_bound : AXPushParam.Bound Program.sites 923 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head2_push_948 : AXMacro.Realizes Program.sites .push 948 967 :=
  AXMacro.push_realizes ax_head2_push_948_bound

theorem ax_head2_copyD_967_bound : CopyToT.Bound Program.sites 4 967 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head2_copyD_967 : AXMacro.Realizes Program.sites .copyD 967 974 :=
  AXMacro.copyD_realizes ax_head2_copyD_967_bound

theorem ax_head2_cons_974_unpair_bound : UnpairPartial.Bound Program.sites 974 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head2_cons_974_pair_bound : AXPair.Bound Program.sites 954 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head2_cons_974_times4_bound : AXTimes4.Bound Program.sites 995 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head2_cons_974 : AXMacro.Realizes Program.sites .cons 974 1001 :=
  AXMacro.cons_realizes ax_head2_cons_974_unpair_bound ax_head2_cons_974_pair_bound
    ax_head2_cons_974_times4_bound

theorem ax_head2_inc_1001_bound :
    resolveAt Program.sites 1001 = some (.inc 1 (some 1002)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_head2_inc_1001 : AXMacro.Realizes Program.sites .incT 1001 1002 :=
  AXMacro.inc_realizes ax_head2_inc_1001_bound

theorem ax_head2_inc_1002_bound :
    resolveAt Program.sites 1002 = some (.inc 1 (some 1003)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_head2_inc_1002 : AXMacro.Realizes Program.sites .incT 1002 1003 :=
  AXMacro.inc_realizes ax_head2_inc_1002_bound

theorem ax_head2_push_1003_bound : AXPushParam.Bound Program.sites 978 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head2_push_1003 : AXMacro.Realizes Program.sites .push 1003 1022 :=
  AXMacro.push_realizes ax_head2_push_1003_bound

theorem ax_head2_copyA_1022_bound : CopyToT.Bound Program.sites 3 1022 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head2_copyA_1022 : AXMacro.Realizes Program.sites .copyA 1022 1029 :=
  AXMacro.copyA_realizes ax_head2_copyA_1022_bound

theorem ax_head2_cons_1029_unpair_bound : UnpairPartial.Bound Program.sites 1029 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head2_cons_1029_pair_bound : AXPair.Bound Program.sites 1009 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head2_cons_1029_times4_bound : AXTimes4.Bound Program.sites 1050 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head2_cons_1029 : AXMacro.Realizes Program.sites .cons 1029 1056 :=
  AXMacro.cons_realizes ax_head2_cons_1029_unpair_bound ax_head2_cons_1029_pair_bound
    ax_head2_cons_1029_times4_bound

theorem ax_head2_inc_1056_bound :
    resolveAt Program.sites 1056 = some (.inc 1 (some 1057)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_head2_inc_1056 : AXMacro.Realizes Program.sites .incT 1056 1057 :=
  AXMacro.inc_realizes ax_head2_inc_1056_bound

theorem ax_head2_inc_1057_bound :
    resolveAt Program.sites 1057 = some (.inc 1 (some 1058)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_head2_inc_1057 : AXMacro.Realizes Program.sites .incT 1057 1058 :=
  AXMacro.inc_realizes ax_head2_inc_1057_bound

theorem ax_head2_cons_1058_unpair_bound : UnpairPartial.Bound Program.sites 1058 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head2_cons_1058_pair_bound : AXPair.Bound Program.sites 1038 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head2_cons_1058_times4_bound : AXTimes4.Bound Program.sites 1079 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head2_cons_1058 : AXMacro.Realizes Program.sites .cons 1058 1085 :=
  AXMacro.cons_realizes ax_head2_cons_1058_unpair_bound ax_head2_cons_1058_pair_bound
    ax_head2_cons_1058_times4_bound

theorem ax_head2_plan : AXMacro.Plan Program.sites 786 1085 axHead2Program := by
  apply AXMacro.Plan.cons ax_head2_push_786
  apply AXMacro.Plan.cons ax_head2_copyH_805
  apply AXMacro.Plan.cons ax_head2_push_812
  apply AXMacro.Plan.cons ax_head2_copyA_831
  apply AXMacro.Plan.cons ax_head2_cons_838
  apply AXMacro.Plan.cons ax_head2_inc_865
  apply AXMacro.Plan.cons ax_head2_inc_866
  apply AXMacro.Plan.cons ax_head2_push_867
  apply AXMacro.Plan.cons ax_head2_copyD_886
  apply AXMacro.Plan.cons ax_head2_cons_893
  apply AXMacro.Plan.cons ax_head2_inc_920
  apply AXMacro.Plan.cons ax_head2_inc_921
  apply AXMacro.Plan.cons ax_head2_push_922
  apply AXMacro.Plan.cons ax_head2_copyH_941
  apply AXMacro.Plan.cons ax_head2_push_948
  apply AXMacro.Plan.cons ax_head2_copyD_967
  apply AXMacro.Plan.cons ax_head2_cons_974
  apply AXMacro.Plan.cons ax_head2_inc_1001
  apply AXMacro.Plan.cons ax_head2_inc_1002
  apply AXMacro.Plan.cons ax_head2_push_1003
  apply AXMacro.Plan.cons ax_head2_copyA_1022
  apply AXMacro.Plan.cons ax_head2_cons_1029
  apply AXMacro.Plan.cons ax_head2_inc_1056
  apply AXMacro.Plan.cons ax_head2_inc_1057
  apply AXMacro.Plan.cons ax_head2_cons_1058
  exact .nil 1085

/-- Exact head 2, saving the previous top and preserving every other field. -/
theorem ax_head2_steps (s : AXMacro.Store) (bottom : Nat) (frame : Registers) :
    ∃ n, Steps Program.sites n (AXMacro.configAt 786 s bottom frame)
      (AXMacro.configAt 1085 {s with t := PA196.Logic.head2 s.d s.a s.h, stack := s.t :: s.stack}
        bottom frame) := by
  have he : AXMacro.run axHead2Program s =
      some {s with t := PA196.Logic.head2 s.d s.a s.h, stack := s.t :: s.stack} := by
    simp only [axHead2Program, AXMacro.run, AXMacro.exec, Option.bind_some,
      AXCode.wim, Cantor.implication, PA196.Logic.head2,
      PA196.Logic.wal, PA196.Logic.wim, Nat.zero_add, Nat.add_assoc]
  exact AXMacro.Plan.sound ax_head2_plan s
    {s with t := PA196.Logic.head2 s.d s.a s.h, stack := s.t :: s.stack} he bottom frame

/-- Exact source operation sequence for head 3. -/
def axHead3Program : List AXMacro.Op :=
  [.push, .copyH, .push, .copyD, .cons, .incT, .push, .copyH, .push, .copyA, .cons, .incT, .incT, .incT, .push, .copyA, .push, .copyD, .cons, .incT, .cons, .cons]

theorem ax_head3_push_1085_bound : AXPushParam.Bound Program.sites 1060 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head3_push_1085 : AXMacro.Realizes Program.sites .push 1085 1104 :=
  AXMacro.push_realizes ax_head3_push_1085_bound

theorem ax_head3_copyH_1104_bound : CopyToT.Bound Program.sites 5 1104 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head3_copyH_1104 : AXMacro.Realizes Program.sites .copyH 1104 1111 :=
  AXMacro.copyH_realizes ax_head3_copyH_1104_bound

theorem ax_head3_push_1111_bound : AXPushParam.Bound Program.sites 1086 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head3_push_1111 : AXMacro.Realizes Program.sites .push 1111 1130 :=
  AXMacro.push_realizes ax_head3_push_1111_bound

theorem ax_head3_copyD_1130_bound : CopyToT.Bound Program.sites 4 1130 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head3_copyD_1130 : AXMacro.Realizes Program.sites .copyD 1130 1137 :=
  AXMacro.copyD_realizes ax_head3_copyD_1130_bound

theorem ax_head3_cons_1137_unpair_bound : UnpairPartial.Bound Program.sites 1137 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head3_cons_1137_pair_bound : AXPair.Bound Program.sites 1117 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head3_cons_1137_times4_bound : AXTimes4.Bound Program.sites 1158 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head3_cons_1137 : AXMacro.Realizes Program.sites .cons 1137 1164 :=
  AXMacro.cons_realizes ax_head3_cons_1137_unpair_bound ax_head3_cons_1137_pair_bound
    ax_head3_cons_1137_times4_bound

theorem ax_head3_inc_1164_bound :
    resolveAt Program.sites 1164 = some (.inc 1 (some 1165)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_head3_inc_1164 : AXMacro.Realizes Program.sites .incT 1164 1165 :=
  AXMacro.inc_realizes ax_head3_inc_1164_bound

theorem ax_head3_push_1165_bound : AXPushParam.Bound Program.sites 1140 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head3_push_1165 : AXMacro.Realizes Program.sites .push 1165 1184 :=
  AXMacro.push_realizes ax_head3_push_1165_bound

theorem ax_head3_copyH_1184_bound : CopyToT.Bound Program.sites 5 1184 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head3_copyH_1184 : AXMacro.Realizes Program.sites .copyH 1184 1191 :=
  AXMacro.copyH_realizes ax_head3_copyH_1184_bound

theorem ax_head3_push_1191_bound : AXPushParam.Bound Program.sites 1166 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head3_push_1191 : AXMacro.Realizes Program.sites .push 1191 1210 :=
  AXMacro.push_realizes ax_head3_push_1191_bound

theorem ax_head3_copyA_1210_bound : CopyToT.Bound Program.sites 3 1210 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head3_copyA_1210 : AXMacro.Realizes Program.sites .copyA 1210 1217 :=
  AXMacro.copyA_realizes ax_head3_copyA_1210_bound

theorem ax_head3_cons_1217_unpair_bound : UnpairPartial.Bound Program.sites 1217 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head3_cons_1217_pair_bound : AXPair.Bound Program.sites 1197 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head3_cons_1217_times4_bound : AXTimes4.Bound Program.sites 1238 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head3_cons_1217 : AXMacro.Realizes Program.sites .cons 1217 1244 :=
  AXMacro.cons_realizes ax_head3_cons_1217_unpair_bound ax_head3_cons_1217_pair_bound
    ax_head3_cons_1217_times4_bound

theorem ax_head3_inc_1244_bound :
    resolveAt Program.sites 1244 = some (.inc 1 (some 1245)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_head3_inc_1244 : AXMacro.Realizes Program.sites .incT 1244 1245 :=
  AXMacro.inc_realizes ax_head3_inc_1244_bound

theorem ax_head3_inc_1245_bound :
    resolveAt Program.sites 1245 = some (.inc 1 (some 1246)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_head3_inc_1245 : AXMacro.Realizes Program.sites .incT 1245 1246 :=
  AXMacro.inc_realizes ax_head3_inc_1245_bound

theorem ax_head3_inc_1246_bound :
    resolveAt Program.sites 1246 = some (.inc 1 (some 1247)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_head3_inc_1246 : AXMacro.Realizes Program.sites .incT 1246 1247 :=
  AXMacro.inc_realizes ax_head3_inc_1246_bound

theorem ax_head3_push_1247_bound : AXPushParam.Bound Program.sites 1222 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head3_push_1247 : AXMacro.Realizes Program.sites .push 1247 1266 :=
  AXMacro.push_realizes ax_head3_push_1247_bound

theorem ax_head3_copyA_1266_bound : CopyToT.Bound Program.sites 3 1266 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head3_copyA_1266 : AXMacro.Realizes Program.sites .copyA 1266 1273 :=
  AXMacro.copyA_realizes ax_head3_copyA_1266_bound

theorem ax_head3_push_1273_bound : AXPushParam.Bound Program.sites 1248 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head3_push_1273 : AXMacro.Realizes Program.sites .push 1273 1292 :=
  AXMacro.push_realizes ax_head3_push_1273_bound

theorem ax_head3_copyD_1292_bound : CopyToT.Bound Program.sites 4 1292 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head3_copyD_1292 : AXMacro.Realizes Program.sites .copyD 1292 1299 :=
  AXMacro.copyD_realizes ax_head3_copyD_1292_bound

theorem ax_head3_cons_1299_unpair_bound : UnpairPartial.Bound Program.sites 1299 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head3_cons_1299_pair_bound : AXPair.Bound Program.sites 1279 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head3_cons_1299_times4_bound : AXTimes4.Bound Program.sites 1320 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head3_cons_1299 : AXMacro.Realizes Program.sites .cons 1299 1326 :=
  AXMacro.cons_realizes ax_head3_cons_1299_unpair_bound ax_head3_cons_1299_pair_bound
    ax_head3_cons_1299_times4_bound

theorem ax_head3_inc_1326_bound :
    resolveAt Program.sites 1326 = some (.inc 1 (some 1327)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_head3_inc_1326 : AXMacro.Realizes Program.sites .incT 1326 1327 :=
  AXMacro.inc_realizes ax_head3_inc_1326_bound

theorem ax_head3_cons_1327_unpair_bound : UnpairPartial.Bound Program.sites 1327 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head3_cons_1327_pair_bound : AXPair.Bound Program.sites 1307 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head3_cons_1327_times4_bound : AXTimes4.Bound Program.sites 1348 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head3_cons_1327 : AXMacro.Realizes Program.sites .cons 1327 1354 :=
  AXMacro.cons_realizes ax_head3_cons_1327_unpair_bound ax_head3_cons_1327_pair_bound
    ax_head3_cons_1327_times4_bound

theorem ax_head3_cons_1354_unpair_bound : UnpairPartial.Bound Program.sites 1354 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head3_cons_1354_pair_bound : AXPair.Bound Program.sites 1334 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head3_cons_1354_times4_bound : AXTimes4.Bound Program.sites 1375 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head3_cons_1354 : AXMacro.Realizes Program.sites .cons 1354 1381 :=
  AXMacro.cons_realizes ax_head3_cons_1354_unpair_bound ax_head3_cons_1354_pair_bound
    ax_head3_cons_1354_times4_bound

theorem ax_head3_plan : AXMacro.Plan Program.sites 1085 1381 axHead3Program := by
  apply AXMacro.Plan.cons ax_head3_push_1085
  apply AXMacro.Plan.cons ax_head3_copyH_1104
  apply AXMacro.Plan.cons ax_head3_push_1111
  apply AXMacro.Plan.cons ax_head3_copyD_1130
  apply AXMacro.Plan.cons ax_head3_cons_1137
  apply AXMacro.Plan.cons ax_head3_inc_1164
  apply AXMacro.Plan.cons ax_head3_push_1165
  apply AXMacro.Plan.cons ax_head3_copyH_1184
  apply AXMacro.Plan.cons ax_head3_push_1191
  apply AXMacro.Plan.cons ax_head3_copyA_1210
  apply AXMacro.Plan.cons ax_head3_cons_1217
  apply AXMacro.Plan.cons ax_head3_inc_1244
  apply AXMacro.Plan.cons ax_head3_inc_1245
  apply AXMacro.Plan.cons ax_head3_inc_1246
  apply AXMacro.Plan.cons ax_head3_push_1247
  apply AXMacro.Plan.cons ax_head3_copyA_1266
  apply AXMacro.Plan.cons ax_head3_push_1273
  apply AXMacro.Plan.cons ax_head3_copyD_1292
  apply AXMacro.Plan.cons ax_head3_cons_1299
  apply AXMacro.Plan.cons ax_head3_inc_1326
  apply AXMacro.Plan.cons ax_head3_cons_1327
  apply AXMacro.Plan.cons ax_head3_cons_1354
  exact .nil 1381

/-- Exact head 3, saving the previous top and preserving every other field. -/
theorem ax_head3_steps (s : AXMacro.Store) (bottom : Nat) (frame : Registers) :
    ∃ n, Steps Program.sites n (AXMacro.configAt 1085 s bottom frame)
      (AXMacro.configAt 1381 {s with t := PA196.Logic.head3 s.h s.d s.a, stack := s.t :: s.stack}
        bottom frame) := by
  have he : AXMacro.run axHead3Program s =
      some {s with t := PA196.Logic.head3 s.h s.d s.a, stack := s.t :: s.stack} := by
    simp only [axHead3Program, AXMacro.run, AXMacro.exec, Option.bind_some,
      AXCode.wim, Cantor.implication, PA196.Logic.head3,
      PA196.Logic.wel, PA196.Logic.weq, PA196.Logic.wim, Nat.zero_add, Nat.add_assoc]
  exact AXMacro.Plan.sound ax_head3_plan s
    {s with t := PA196.Logic.head3 s.h s.d s.a, stack := s.t :: s.stack} he bottom frame

/-- Exact source operation sequence for head 4. -/
def axHead4Program : List AXMacro.Op :=
  [.push, .copyH, .push, .copyD, .cons, .incT, .incT, .incT, .push, .copyA, .push, .copyH, .cons, .incT, .push, .copyA, .push, .copyD, .cons, .incT, .cons, .cons]

theorem ax_head4_push_1381_bound : AXPushParam.Bound Program.sites 1356 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head4_push_1381 : AXMacro.Realizes Program.sites .push 1381 1400 :=
  AXMacro.push_realizes ax_head4_push_1381_bound

theorem ax_head4_copyH_1400_bound : CopyToT.Bound Program.sites 5 1400 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head4_copyH_1400 : AXMacro.Realizes Program.sites .copyH 1400 1407 :=
  AXMacro.copyH_realizes ax_head4_copyH_1400_bound

theorem ax_head4_push_1407_bound : AXPushParam.Bound Program.sites 1382 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head4_push_1407 : AXMacro.Realizes Program.sites .push 1407 1426 :=
  AXMacro.push_realizes ax_head4_push_1407_bound

theorem ax_head4_copyD_1426_bound : CopyToT.Bound Program.sites 4 1426 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head4_copyD_1426 : AXMacro.Realizes Program.sites .copyD 1426 1433 :=
  AXMacro.copyD_realizes ax_head4_copyD_1426_bound

theorem ax_head4_cons_1433_unpair_bound : UnpairPartial.Bound Program.sites 1433 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head4_cons_1433_pair_bound : AXPair.Bound Program.sites 1413 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head4_cons_1433_times4_bound : AXTimes4.Bound Program.sites 1454 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head4_cons_1433 : AXMacro.Realizes Program.sites .cons 1433 1460 :=
  AXMacro.cons_realizes ax_head4_cons_1433_unpair_bound ax_head4_cons_1433_pair_bound
    ax_head4_cons_1433_times4_bound

theorem ax_head4_inc_1460_bound :
    resolveAt Program.sites 1460 = some (.inc 1 (some 1461)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_head4_inc_1460 : AXMacro.Realizes Program.sites .incT 1460 1461 :=
  AXMacro.inc_realizes ax_head4_inc_1460_bound

theorem ax_head4_inc_1461_bound :
    resolveAt Program.sites 1461 = some (.inc 1 (some 1462)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_head4_inc_1461 : AXMacro.Realizes Program.sites .incT 1461 1462 :=
  AXMacro.inc_realizes ax_head4_inc_1461_bound

theorem ax_head4_inc_1462_bound :
    resolveAt Program.sites 1462 = some (.inc 1 (some 1463)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_head4_inc_1462 : AXMacro.Realizes Program.sites .incT 1462 1463 :=
  AXMacro.inc_realizes ax_head4_inc_1462_bound

theorem ax_head4_push_1463_bound : AXPushParam.Bound Program.sites 1438 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head4_push_1463 : AXMacro.Realizes Program.sites .push 1463 1482 :=
  AXMacro.push_realizes ax_head4_push_1463_bound

theorem ax_head4_copyA_1482_bound : CopyToT.Bound Program.sites 3 1482 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head4_copyA_1482 : AXMacro.Realizes Program.sites .copyA 1482 1489 :=
  AXMacro.copyA_realizes ax_head4_copyA_1482_bound

theorem ax_head4_push_1489_bound : AXPushParam.Bound Program.sites 1464 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head4_push_1489 : AXMacro.Realizes Program.sites .push 1489 1508 :=
  AXMacro.push_realizes ax_head4_push_1489_bound

theorem ax_head4_copyH_1508_bound : CopyToT.Bound Program.sites 5 1508 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head4_copyH_1508 : AXMacro.Realizes Program.sites .copyH 1508 1515 :=
  AXMacro.copyH_realizes ax_head4_copyH_1508_bound

theorem ax_head4_cons_1515_unpair_bound : UnpairPartial.Bound Program.sites 1515 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head4_cons_1515_pair_bound : AXPair.Bound Program.sites 1495 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head4_cons_1515_times4_bound : AXTimes4.Bound Program.sites 1536 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head4_cons_1515 : AXMacro.Realizes Program.sites .cons 1515 1542 :=
  AXMacro.cons_realizes ax_head4_cons_1515_unpair_bound ax_head4_cons_1515_pair_bound
    ax_head4_cons_1515_times4_bound

theorem ax_head4_inc_1542_bound :
    resolveAt Program.sites 1542 = some (.inc 1 (some 1543)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_head4_inc_1542 : AXMacro.Realizes Program.sites .incT 1542 1543 :=
  AXMacro.inc_realizes ax_head4_inc_1542_bound

theorem ax_head4_push_1543_bound : AXPushParam.Bound Program.sites 1518 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head4_push_1543 : AXMacro.Realizes Program.sites .push 1543 1562 :=
  AXMacro.push_realizes ax_head4_push_1543_bound

theorem ax_head4_copyA_1562_bound : CopyToT.Bound Program.sites 3 1562 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head4_copyA_1562 : AXMacro.Realizes Program.sites .copyA 1562 1569 :=
  AXMacro.copyA_realizes ax_head4_copyA_1562_bound

theorem ax_head4_push_1569_bound : AXPushParam.Bound Program.sites 1544 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head4_push_1569 : AXMacro.Realizes Program.sites .push 1569 1588 :=
  AXMacro.push_realizes ax_head4_push_1569_bound

theorem ax_head4_copyD_1588_bound : CopyToT.Bound Program.sites 4 1588 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head4_copyD_1588 : AXMacro.Realizes Program.sites .copyD 1588 1595 :=
  AXMacro.copyD_realizes ax_head4_copyD_1588_bound

theorem ax_head4_cons_1595_unpair_bound : UnpairPartial.Bound Program.sites 1595 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head4_cons_1595_pair_bound : AXPair.Bound Program.sites 1575 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head4_cons_1595_times4_bound : AXTimes4.Bound Program.sites 1616 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head4_cons_1595 : AXMacro.Realizes Program.sites .cons 1595 1622 :=
  AXMacro.cons_realizes ax_head4_cons_1595_unpair_bound ax_head4_cons_1595_pair_bound
    ax_head4_cons_1595_times4_bound

theorem ax_head4_inc_1622_bound :
    resolveAt Program.sites 1622 = some (.inc 1 (some 1623)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_head4_inc_1622 : AXMacro.Realizes Program.sites .incT 1622 1623 :=
  AXMacro.inc_realizes ax_head4_inc_1622_bound

theorem ax_head4_cons_1623_unpair_bound : UnpairPartial.Bound Program.sites 1623 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head4_cons_1623_pair_bound : AXPair.Bound Program.sites 1603 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head4_cons_1623_times4_bound : AXTimes4.Bound Program.sites 1644 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head4_cons_1623 : AXMacro.Realizes Program.sites .cons 1623 1650 :=
  AXMacro.cons_realizes ax_head4_cons_1623_unpair_bound ax_head4_cons_1623_pair_bound
    ax_head4_cons_1623_times4_bound

theorem ax_head4_cons_1650_unpair_bound : UnpairPartial.Bound Program.sites 1650 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head4_cons_1650_pair_bound : AXPair.Bound Program.sites 1630 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head4_cons_1650_times4_bound : AXTimes4.Bound Program.sites 1671 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head4_cons_1650 : AXMacro.Realizes Program.sites .cons 1650 1677 :=
  AXMacro.cons_realizes ax_head4_cons_1650_unpair_bound ax_head4_cons_1650_pair_bound
    ax_head4_cons_1650_times4_bound

theorem ax_head4_plan : AXMacro.Plan Program.sites 1381 1677 axHead4Program := by
  apply AXMacro.Plan.cons ax_head4_push_1381
  apply AXMacro.Plan.cons ax_head4_copyH_1400
  apply AXMacro.Plan.cons ax_head4_push_1407
  apply AXMacro.Plan.cons ax_head4_copyD_1426
  apply AXMacro.Plan.cons ax_head4_cons_1433
  apply AXMacro.Plan.cons ax_head4_inc_1460
  apply AXMacro.Plan.cons ax_head4_inc_1461
  apply AXMacro.Plan.cons ax_head4_inc_1462
  apply AXMacro.Plan.cons ax_head4_push_1463
  apply AXMacro.Plan.cons ax_head4_copyA_1482
  apply AXMacro.Plan.cons ax_head4_push_1489
  apply AXMacro.Plan.cons ax_head4_copyH_1508
  apply AXMacro.Plan.cons ax_head4_cons_1515
  apply AXMacro.Plan.cons ax_head4_inc_1542
  apply AXMacro.Plan.cons ax_head4_push_1543
  apply AXMacro.Plan.cons ax_head4_copyA_1562
  apply AXMacro.Plan.cons ax_head4_push_1569
  apply AXMacro.Plan.cons ax_head4_copyD_1588
  apply AXMacro.Plan.cons ax_head4_cons_1595
  apply AXMacro.Plan.cons ax_head4_inc_1622
  apply AXMacro.Plan.cons ax_head4_cons_1623
  apply AXMacro.Plan.cons ax_head4_cons_1650
  exact .nil 1677

/-- Exact head 4, saving the previous top and preserving every other field. -/
theorem ax_head4_steps (s : AXMacro.Store) (bottom : Nat) (frame : Registers) :
    ∃ n, Steps Program.sites n (AXMacro.configAt 1381 s bottom frame)
      (AXMacro.configAt 1677 {s with t := PA196.Logic.head4 s.h s.d s.a, stack := s.t :: s.stack}
        bottom frame) := by
  have he : AXMacro.run axHead4Program s =
      some {s with t := PA196.Logic.head4 s.h s.d s.a, stack := s.t :: s.stack} := by
    simp only [axHead4Program, AXMacro.run, AXMacro.exec, Option.bind_some,
      AXCode.wim, Cantor.implication, PA196.Logic.head4,
      PA196.Logic.weq, PA196.Logic.wel, PA196.Logic.wim, Nat.zero_add, Nat.add_assoc]
  exact AXMacro.Plan.sound ax_head4_plan s
    {s with t := PA196.Logic.head4 s.h s.d s.a, stack := s.t :: s.stack} he bottom frame

/-- Exact source operation sequence for head 6. -/
def axHead6Program : List AXMacro.Op :=
  [.push, .copyA, .push, .copyD, .cons, .incT, .incT, .push, .copyA, .push, .copyH, .cons, .push, .copyD, .cons, .incT, .incT, .push, .copyH, .push, .copyD, .cons, .incT, .incT, .cons, .cons]

theorem ax_head6_push_1908_bound : AXPushParam.Bound Program.sites 1883 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head6_push_1908 : AXMacro.Realizes Program.sites .push 1908 1927 :=
  AXMacro.push_realizes ax_head6_push_1908_bound

theorem ax_head6_copyA_1927_bound : CopyToT.Bound Program.sites 3 1927 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head6_copyA_1927 : AXMacro.Realizes Program.sites .copyA 1927 1934 :=
  AXMacro.copyA_realizes ax_head6_copyA_1927_bound

theorem ax_head6_push_1934_bound : AXPushParam.Bound Program.sites 1909 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head6_push_1934 : AXMacro.Realizes Program.sites .push 1934 1953 :=
  AXMacro.push_realizes ax_head6_push_1934_bound

theorem ax_head6_copyD_1953_bound : CopyToT.Bound Program.sites 4 1953 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head6_copyD_1953 : AXMacro.Realizes Program.sites .copyD 1953 1960 :=
  AXMacro.copyD_realizes ax_head6_copyD_1953_bound

theorem ax_head6_cons_1960_unpair_bound : UnpairPartial.Bound Program.sites 1960 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head6_cons_1960_pair_bound : AXPair.Bound Program.sites 1940 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head6_cons_1960_times4_bound : AXTimes4.Bound Program.sites 1981 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head6_cons_1960 : AXMacro.Realizes Program.sites .cons 1960 1987 :=
  AXMacro.cons_realizes ax_head6_cons_1960_unpair_bound ax_head6_cons_1960_pair_bound
    ax_head6_cons_1960_times4_bound

theorem ax_head6_inc_1987_bound :
    resolveAt Program.sites 1987 = some (.inc 1 (some 1988)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_head6_inc_1987 : AXMacro.Realizes Program.sites .incT 1987 1988 :=
  AXMacro.inc_realizes ax_head6_inc_1987_bound

theorem ax_head6_inc_1988_bound :
    resolveAt Program.sites 1988 = some (.inc 1 (some 1989)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_head6_inc_1988 : AXMacro.Realizes Program.sites .incT 1988 1989 :=
  AXMacro.inc_realizes ax_head6_inc_1988_bound

theorem ax_head6_push_1989_bound : AXPushParam.Bound Program.sites 1964 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head6_push_1989 : AXMacro.Realizes Program.sites .push 1989 2008 :=
  AXMacro.push_realizes ax_head6_push_1989_bound

theorem ax_head6_copyA_2008_bound : CopyToT.Bound Program.sites 3 2008 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head6_copyA_2008 : AXMacro.Realizes Program.sites .copyA 2008 2015 :=
  AXMacro.copyA_realizes ax_head6_copyA_2008_bound

theorem ax_head6_push_2015_bound : AXPushParam.Bound Program.sites 1990 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head6_push_2015 : AXMacro.Realizes Program.sites .push 2015 2034 :=
  AXMacro.push_realizes ax_head6_push_2015_bound

theorem ax_head6_copyH_2034_bound : CopyToT.Bound Program.sites 5 2034 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head6_copyH_2034 : AXMacro.Realizes Program.sites .copyH 2034 2041 :=
  AXMacro.copyH_realizes ax_head6_copyH_2034_bound

theorem ax_head6_cons_2041_unpair_bound : UnpairPartial.Bound Program.sites 2041 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head6_cons_2041_pair_bound : AXPair.Bound Program.sites 2021 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head6_cons_2041_times4_bound : AXTimes4.Bound Program.sites 2062 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head6_cons_2041 : AXMacro.Realizes Program.sites .cons 2041 2068 :=
  AXMacro.cons_realizes ax_head6_cons_2041_unpair_bound ax_head6_cons_2041_pair_bound
    ax_head6_cons_2041_times4_bound

theorem ax_head6_push_2068_bound : AXPushParam.Bound Program.sites 2043 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head6_push_2068 : AXMacro.Realizes Program.sites .push 2068 2087 :=
  AXMacro.push_realizes ax_head6_push_2068_bound

theorem ax_head6_copyD_2087_bound : CopyToT.Bound Program.sites 4 2087 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head6_copyD_2087 : AXMacro.Realizes Program.sites .copyD 2087 2094 :=
  AXMacro.copyD_realizes ax_head6_copyD_2087_bound

theorem ax_head6_cons_2094_unpair_bound : UnpairPartial.Bound Program.sites 2094 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head6_cons_2094_pair_bound : AXPair.Bound Program.sites 2074 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head6_cons_2094_times4_bound : AXTimes4.Bound Program.sites 2115 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head6_cons_2094 : AXMacro.Realizes Program.sites .cons 2094 2121 :=
  AXMacro.cons_realizes ax_head6_cons_2094_unpair_bound ax_head6_cons_2094_pair_bound
    ax_head6_cons_2094_times4_bound

theorem ax_head6_inc_2121_bound :
    resolveAt Program.sites 2121 = some (.inc 1 (some 2122)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_head6_inc_2121 : AXMacro.Realizes Program.sites .incT 2121 2122 :=
  AXMacro.inc_realizes ax_head6_inc_2121_bound

theorem ax_head6_inc_2122_bound :
    resolveAt Program.sites 2122 = some (.inc 1 (some 2123)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_head6_inc_2122 : AXMacro.Realizes Program.sites .incT 2122 2123 :=
  AXMacro.inc_realizes ax_head6_inc_2122_bound

theorem ax_head6_push_2123_bound : AXPushParam.Bound Program.sites 2098 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head6_push_2123 : AXMacro.Realizes Program.sites .push 2123 2142 :=
  AXMacro.push_realizes ax_head6_push_2123_bound

theorem ax_head6_copyH_2142_bound : CopyToT.Bound Program.sites 5 2142 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head6_copyH_2142 : AXMacro.Realizes Program.sites .copyH 2142 2149 :=
  AXMacro.copyH_realizes ax_head6_copyH_2142_bound

theorem ax_head6_push_2149_bound : AXPushParam.Bound Program.sites 2124 := by
  unfold AXPushParam.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head6_push_2149 : AXMacro.Realizes Program.sites .push 2149 2168 :=
  AXMacro.push_realizes ax_head6_push_2149_bound

theorem ax_head6_copyD_2168_bound : CopyToT.Bound Program.sites 4 2168 := by
  unfold CopyToT.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head6_copyD_2168 : AXMacro.Realizes Program.sites .copyD 2168 2175 :=
  AXMacro.copyD_realizes ax_head6_copyD_2168_bound

theorem ax_head6_cons_2175_unpair_bound : UnpairPartial.Bound Program.sites 2175 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head6_cons_2175_pair_bound : AXPair.Bound Program.sites 2155 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head6_cons_2175_times4_bound : AXTimes4.Bound Program.sites 2196 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head6_cons_2175 : AXMacro.Realizes Program.sites .cons 2175 2202 :=
  AXMacro.cons_realizes ax_head6_cons_2175_unpair_bound ax_head6_cons_2175_pair_bound
    ax_head6_cons_2175_times4_bound

theorem ax_head6_inc_2202_bound :
    resolveAt Program.sites 2202 = some (.inc 1 (some 2203)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_head6_inc_2202 : AXMacro.Realizes Program.sites .incT 2202 2203 :=
  AXMacro.inc_realizes ax_head6_inc_2202_bound

theorem ax_head6_inc_2203_bound :
    resolveAt Program.sites 2203 = some (.inc 1 (some 2204)) := by
  rw [Program.resolve_tree]
  decide +kernel

theorem ax_head6_inc_2203 : AXMacro.Realizes Program.sites .incT 2203 2204 :=
  AXMacro.inc_realizes ax_head6_inc_2203_bound

theorem ax_head6_cons_2204_unpair_bound : UnpairPartial.Bound Program.sites 2204 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head6_cons_2204_pair_bound : AXPair.Bound Program.sites 2184 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head6_cons_2204_times4_bound : AXTimes4.Bound Program.sites 2225 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head6_cons_2204 : AXMacro.Realizes Program.sites .cons 2204 2231 :=
  AXMacro.cons_realizes ax_head6_cons_2204_unpair_bound ax_head6_cons_2204_pair_bound
    ax_head6_cons_2204_times4_bound

theorem ax_head6_cons_2231_unpair_bound : UnpairPartial.Bound Program.sites 2231 := by
  unfold UnpairPartial.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head6_cons_2231_pair_bound : AXPair.Bound Program.sites 2211 := by
  unfold AXPair.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head6_cons_2231_times4_bound : AXTimes4.Bound Program.sites 2252 := by
  unfold AXTimes4.Bound
  simp only [Program.resolve_tree]
  decide +kernel

theorem ax_head6_cons_2231 : AXMacro.Realizes Program.sites .cons 2231 2258 :=
  AXMacro.cons_realizes ax_head6_cons_2231_unpair_bound ax_head6_cons_2231_pair_bound
    ax_head6_cons_2231_times4_bound

theorem ax_head6_plan : AXMacro.Plan Program.sites 1908 2258 axHead6Program := by
  apply AXMacro.Plan.cons ax_head6_push_1908
  apply AXMacro.Plan.cons ax_head6_copyA_1927
  apply AXMacro.Plan.cons ax_head6_push_1934
  apply AXMacro.Plan.cons ax_head6_copyD_1953
  apply AXMacro.Plan.cons ax_head6_cons_1960
  apply AXMacro.Plan.cons ax_head6_inc_1987
  apply AXMacro.Plan.cons ax_head6_inc_1988
  apply AXMacro.Plan.cons ax_head6_push_1989
  apply AXMacro.Plan.cons ax_head6_copyA_2008
  apply AXMacro.Plan.cons ax_head6_push_2015
  apply AXMacro.Plan.cons ax_head6_copyH_2034
  apply AXMacro.Plan.cons ax_head6_cons_2041
  apply AXMacro.Plan.cons ax_head6_push_2068
  apply AXMacro.Plan.cons ax_head6_copyD_2087
  apply AXMacro.Plan.cons ax_head6_cons_2094
  apply AXMacro.Plan.cons ax_head6_inc_2121
  apply AXMacro.Plan.cons ax_head6_inc_2122
  apply AXMacro.Plan.cons ax_head6_push_2123
  apply AXMacro.Plan.cons ax_head6_copyH_2142
  apply AXMacro.Plan.cons ax_head6_push_2149
  apply AXMacro.Plan.cons ax_head6_copyD_2168
  apply AXMacro.Plan.cons ax_head6_cons_2175
  apply AXMacro.Plan.cons ax_head6_inc_2202
  apply AXMacro.Plan.cons ax_head6_inc_2203
  apply AXMacro.Plan.cons ax_head6_cons_2204
  apply AXMacro.Plan.cons ax_head6_cons_2231
  exact .nil 2258

/-- Exact head 6, saving the previous top and preserving every other field. -/
theorem ax_head6_steps (s : AXMacro.Store) (bottom : Nat) (frame : Registers) :
    ∃ n, Steps Program.sites n (AXMacro.configAt 1908 s bottom frame)
      (AXMacro.configAt 2258 {s with t := PA196.Logic.head6 s.d s.a s.h, stack := s.t :: s.stack}
        bottom frame) := by
  have he : AXMacro.run axHead6Program s =
      some {s with t := PA196.Logic.head6 s.d s.a s.h, stack := s.t :: s.stack} := by
    simp only [axHead6Program, AXMacro.run, AXMacro.exec, Option.bind_some,
      AXCode.wim, Cantor.implication, PA196.Logic.head6,
      PA196.Logic.wal, PA196.Logic.wim, Nat.zero_add, Nat.add_assoc]
  exact AXMacro.Plan.sound ax_head6_plan s
    {s with t := PA196.Logic.head6 s.d s.a s.h, stack := s.t :: s.stack} he bottom frame

/-- AX execution through all eight actual heads, immediately before the gate. -/
theorem ax_heads_steps (t a d h y x tail bottom : Nat)
    (stack : List Nat) (frame : Registers) :
    ∃ n, Steps Program.sites n
      (AXMacro.configAt 50 ⟨t, a, d, h, Cantor.pair y (Cantor.pair x tail), stack⟩ bottom frame)
      (AXMacro.configAt 2258
        ⟨PA196.Logic.head6 (d + x) a (h + y), a, d + x, h + y, tail,
          K214.Numeric.nativeHead5 (d + x) (h + y) ::
          PA196.Logic.head4 (h + y) (d + x) a ::
          PA196.Logic.head3 (h + y) (d + x) a ::
          PA196.Logic.head2 (d + x) a (h + y) ::
          PA196.Logic.head1 (d + x) (h + y) ::
          PA196.Logic.rho8 (d + x) a (h + y) d ::
          PA196.Logic.wal d h :: t :: stack⟩ bottom frame) := by
  let s0 : AXMacro.Store :=
    ⟨PA196.Logic.rho8 (d + x) a (h + y) d, a, d + x, h + y, tail,
      PA196.Logic.wal d h :: t :: stack⟩
  let s1 : AXMacro.Store := {s0 with t := PA196.Logic.head1 s0.d s0.h, stack := s0.t :: s0.stack}
  let s2 : AXMacro.Store := {s1 with t := PA196.Logic.head2 s1.d s1.a s1.h, stack := s1.t :: s1.stack}
  let s3 : AXMacro.Store := {s2 with t := PA196.Logic.head3 s2.h s2.d s2.a, stack := s2.t :: s2.stack}
  let s4 : AXMacro.Store := {s3 with t := PA196.Logic.head4 s3.h s3.d s3.a, stack := s3.t :: s3.stack}
  let s5 : AXMacro.Store := {s4 with t := K214.Numeric.nativeHead5 s4.d s4.h, stack := s4.t :: s4.stack}
  obtain ⟨n0, p0⟩ := ax_through_rho8_steps t a d h y x tail bottom stack frame
  obtain ⟨n1, p1⟩ := ax_head1_steps s0 bottom frame
  obtain ⟨n2, p2⟩ := ax_head2_steps s1 bottom frame
  obtain ⟨n3, p3⟩ := ax_head3_steps s2 bottom frame
  obtain ⟨n4, p4⟩ := ax_head4_steps s3 bottom frame
  obtain ⟨n5, p5⟩ := head5_steps s4 bottom frame
  obtain ⟨n6, p6⟩ := ax_head6_steps s5 bottom frame
  exact ⟨n0 + n1 + n2 + n3 + n4 + n5 + n6,
    (((((p0.append p1).append p2).append p3).append p4).append p5).append p6⟩

end K214.Source
