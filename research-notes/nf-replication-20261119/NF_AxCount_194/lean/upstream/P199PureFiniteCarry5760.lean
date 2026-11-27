module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified5760 : checkRange 5760 2 = true := rfl
private theorem half5760 : P199PureRanges.Between (fun i => check i = true) 5760 5762 := fun _ hl hu => checked_in_range verified5760 hl hu
private theorem verified5762 : checkRange 5762 2 = true := rfl
private theorem half5762 : P199PureRanges.Between (fun i => check i = true) 5762 5764 := fun _ hl hu => checked_in_range verified5762 hl hu
private theorem verified5764 : checkRange 5764 2 = true := rfl
private theorem half5764 : P199PureRanges.Between (fun i => check i = true) 5764 5766 := fun _ hl hu => checked_in_range verified5764 hl hu
private theorem verified5766 : checkRange 5766 2 = true := rfl
private theorem half5766 : P199PureRanges.Between (fun i => check i = true) 5766 5768 := fun _ hl hu => checked_in_range verified5766 hl hu
private theorem verified5768 : checkRange 5768 2 = true := rfl
private theorem half5768 : P199PureRanges.Between (fun i => check i = true) 5768 5770 := fun _ hl hu => checked_in_range verified5768 hl hu
private theorem verified5770 : checkRange 5770 2 = true := rfl
private theorem half5770 : P199PureRanges.Between (fun i => check i = true) 5770 5772 := fun _ hl hu => checked_in_range verified5770 hl hu
private theorem verified5772 : checkRange 5772 2 = true := rfl
private theorem half5772 : P199PureRanges.Between (fun i => check i = true) 5772 5774 := fun _ hl hu => checked_in_range verified5772 hl hu
private theorem verified5774 : checkRange 5774 2 = true := rfl
private theorem half5774 : P199PureRanges.Between (fun i => check i = true) 5774 5776 := fun _ hl hu => checked_in_range verified5774 hl hu
private theorem verified5776 : checkRange 5776 2 = true := rfl
private theorem half5776 : P199PureRanges.Between (fun i => check i = true) 5776 5778 := fun _ hl hu => checked_in_range verified5776 hl hu
private theorem verified5778 : checkRange 5778 2 = true := rfl
private theorem half5778 : P199PureRanges.Between (fun i => check i = true) 5778 5780 := fun _ hl hu => checked_in_range verified5778 hl hu
private theorem verified5780 : checkRange 5780 2 = true := rfl
private theorem half5780 : P199PureRanges.Between (fun i => check i = true) 5780 5782 := fun _ hl hu => checked_in_range verified5780 hl hu
private theorem verified5782 : checkRange 5782 2 = true := rfl
private theorem half5782 : P199PureRanges.Between (fun i => check i = true) 5782 5784 := fun _ hl hu => checked_in_range verified5782 hl hu
private theorem verified5784 : checkRange 5784 2 = true := rfl
private theorem half5784 : P199PureRanges.Between (fun i => check i = true) 5784 5786 := fun _ hl hu => checked_in_range verified5784 hl hu
private theorem verified5786 : checkRange 5786 2 = true := rfl
private theorem half5786 : P199PureRanges.Between (fun i => check i = true) 5786 5788 := fun _ hl hu => checked_in_range verified5786 hl hu
private theorem verified5788 : checkRange 5788 2 = true := rfl
private theorem half5788 : P199PureRanges.Between (fun i => check i = true) 5788 5790 := fun _ hl hu => checked_in_range verified5788 hl hu
private theorem verified5790 : checkRange 5790 2 = true := rfl
private theorem half5790 : P199PureRanges.Between (fun i => check i = true) 5790 5792 := fun _ hl hu => checked_in_range verified5790 hl hu
private theorem verified5792 : checkRange 5792 2 = true := rfl
private theorem half5792 : P199PureRanges.Between (fun i => check i = true) 5792 5794 := fun _ hl hu => checked_in_range verified5792 hl hu
private theorem verified5794 : checkRange 5794 2 = true := rfl
private theorem half5794 : P199PureRanges.Between (fun i => check i = true) 5794 5796 := fun _ hl hu => checked_in_range verified5794 hl hu
private theorem verified5796 : checkRange 5796 2 = true := rfl
private theorem half5796 : P199PureRanges.Between (fun i => check i = true) 5796 5798 := fun _ hl hu => checked_in_range verified5796 hl hu
private theorem verified5798 : checkRange 5798 2 = true := rfl
private theorem half5798 : P199PureRanges.Between (fun i => check i = true) 5798 5800 := fun _ hl hu => checked_in_range verified5798 hl hu
private theorem verified5800 : checkRange 5800 2 = true := rfl
private theorem half5800 : P199PureRanges.Between (fun i => check i = true) 5800 5802 := fun _ hl hu => checked_in_range verified5800 hl hu
private theorem verified5802 : checkRange 5802 2 = true := rfl
private theorem half5802 : P199PureRanges.Between (fun i => check i = true) 5802 5804 := fun _ hl hu => checked_in_range verified5802 hl hu
private theorem verified5804 : checkRange 5804 2 = true := rfl
private theorem half5804 : P199PureRanges.Between (fun i => check i = true) 5804 5806 := fun _ hl hu => checked_in_range verified5804 hl hu
private theorem verified5806 : checkRange 5806 2 = true := rfl
private theorem half5806 : P199PureRanges.Between (fun i => check i = true) 5806 5808 := fun _ hl hu => checked_in_range verified5806 hl hu
theorem block5760 : P199PureRanges.Between (fun i => check i = true) 5760 5808 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half5760 (P199PureRanges.join half5762 half5764)) (P199PureRanges.join half5766 (P199PureRanges.join half5768 half5770))) (P199PureRanges.join (P199PureRanges.join half5772 (P199PureRanges.join half5774 half5776)) (P199PureRanges.join half5778 (P199PureRanges.join half5780 half5782)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half5784 (P199PureRanges.join half5786 half5788)) (P199PureRanges.join half5790 (P199PureRanges.join half5792 half5794))) (P199PureRanges.join (P199PureRanges.join half5796 (P199PureRanges.join half5798 half5800)) (P199PureRanges.join half5802 (P199PureRanges.join half5804 half5806)))))
end P199.FiniteCarry.Pure
