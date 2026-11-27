module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified672 : checkRange 672 2 = true := rfl
private theorem half672 : P199PureRanges.Between (fun i => check i = true) 672 674 := fun _ hl hu => checked_in_range verified672 hl hu
private theorem verified674 : checkRange 674 2 = true := rfl
private theorem half674 : P199PureRanges.Between (fun i => check i = true) 674 676 := fun _ hl hu => checked_in_range verified674 hl hu
private theorem verified676 : checkRange 676 2 = true := rfl
private theorem half676 : P199PureRanges.Between (fun i => check i = true) 676 678 := fun _ hl hu => checked_in_range verified676 hl hu
private theorem verified678 : checkRange 678 2 = true := rfl
private theorem half678 : P199PureRanges.Between (fun i => check i = true) 678 680 := fun _ hl hu => checked_in_range verified678 hl hu
private theorem verified680 : checkRange 680 2 = true := rfl
private theorem half680 : P199PureRanges.Between (fun i => check i = true) 680 682 := fun _ hl hu => checked_in_range verified680 hl hu
private theorem verified682 : checkRange 682 2 = true := rfl
private theorem half682 : P199PureRanges.Between (fun i => check i = true) 682 684 := fun _ hl hu => checked_in_range verified682 hl hu
private theorem verified684 : checkRange 684 2 = true := rfl
private theorem half684 : P199PureRanges.Between (fun i => check i = true) 684 686 := fun _ hl hu => checked_in_range verified684 hl hu
private theorem verified686 : checkRange 686 2 = true := rfl
private theorem half686 : P199PureRanges.Between (fun i => check i = true) 686 688 := fun _ hl hu => checked_in_range verified686 hl hu
private theorem verified688 : checkRange 688 2 = true := rfl
private theorem half688 : P199PureRanges.Between (fun i => check i = true) 688 690 := fun _ hl hu => checked_in_range verified688 hl hu
private theorem verified690 : checkRange 690 2 = true := rfl
private theorem half690 : P199PureRanges.Between (fun i => check i = true) 690 692 := fun _ hl hu => checked_in_range verified690 hl hu
private theorem verified692 : checkRange 692 2 = true := rfl
private theorem half692 : P199PureRanges.Between (fun i => check i = true) 692 694 := fun _ hl hu => checked_in_range verified692 hl hu
private theorem verified694 : checkRange 694 2 = true := rfl
private theorem half694 : P199PureRanges.Between (fun i => check i = true) 694 696 := fun _ hl hu => checked_in_range verified694 hl hu
private theorem verified696 : checkRange 696 2 = true := rfl
private theorem half696 : P199PureRanges.Between (fun i => check i = true) 696 698 := fun _ hl hu => checked_in_range verified696 hl hu
private theorem verified698 : checkRange 698 2 = true := rfl
private theorem half698 : P199PureRanges.Between (fun i => check i = true) 698 700 := fun _ hl hu => checked_in_range verified698 hl hu
private theorem verified700 : checkRange 700 2 = true := rfl
private theorem half700 : P199PureRanges.Between (fun i => check i = true) 700 702 := fun _ hl hu => checked_in_range verified700 hl hu
private theorem verified702 : checkRange 702 2 = true := rfl
private theorem half702 : P199PureRanges.Between (fun i => check i = true) 702 704 := fun _ hl hu => checked_in_range verified702 hl hu
private theorem verified704 : checkRange 704 2 = true := rfl
private theorem half704 : P199PureRanges.Between (fun i => check i = true) 704 706 := fun _ hl hu => checked_in_range verified704 hl hu
private theorem verified706 : checkRange 706 2 = true := rfl
private theorem half706 : P199PureRanges.Between (fun i => check i = true) 706 708 := fun _ hl hu => checked_in_range verified706 hl hu
private theorem verified708 : checkRange 708 2 = true := rfl
private theorem half708 : P199PureRanges.Between (fun i => check i = true) 708 710 := fun _ hl hu => checked_in_range verified708 hl hu
private theorem verified710 : checkRange 710 2 = true := rfl
private theorem half710 : P199PureRanges.Between (fun i => check i = true) 710 712 := fun _ hl hu => checked_in_range verified710 hl hu
private theorem verified712 : checkRange 712 2 = true := rfl
private theorem half712 : P199PureRanges.Between (fun i => check i = true) 712 714 := fun _ hl hu => checked_in_range verified712 hl hu
private theorem verified714 : checkRange 714 2 = true := rfl
private theorem half714 : P199PureRanges.Between (fun i => check i = true) 714 716 := fun _ hl hu => checked_in_range verified714 hl hu
private theorem verified716 : checkRange 716 2 = true := rfl
private theorem half716 : P199PureRanges.Between (fun i => check i = true) 716 718 := fun _ hl hu => checked_in_range verified716 hl hu
private theorem verified718 : checkRange 718 2 = true := rfl
private theorem half718 : P199PureRanges.Between (fun i => check i = true) 718 720 := fun _ hl hu => checked_in_range verified718 hl hu
theorem block672 : P199PureRanges.Between (fun i => check i = true) 672 720 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half672 (P199PureRanges.join half674 half676)) (P199PureRanges.join half678 (P199PureRanges.join half680 half682))) (P199PureRanges.join (P199PureRanges.join half684 (P199PureRanges.join half686 half688)) (P199PureRanges.join half690 (P199PureRanges.join half692 half694)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half696 (P199PureRanges.join half698 half700)) (P199PureRanges.join half702 (P199PureRanges.join half704 half706))) (P199PureRanges.join (P199PureRanges.join half708 (P199PureRanges.join half710 half712)) (P199PureRanges.join half714 (P199PureRanges.join half716 half718)))))
end P199.FiniteCarry.Pure
