module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified4800 : checkRange 4800 2 = true := rfl
private theorem half4800 : P199PureRanges.Between (fun i => check i = true) 4800 4802 := fun _ hl hu => checked_in_range verified4800 hl hu
private theorem verified4802 : checkRange 4802 2 = true := rfl
private theorem half4802 : P199PureRanges.Between (fun i => check i = true) 4802 4804 := fun _ hl hu => checked_in_range verified4802 hl hu
private theorem verified4804 : checkRange 4804 2 = true := rfl
private theorem half4804 : P199PureRanges.Between (fun i => check i = true) 4804 4806 := fun _ hl hu => checked_in_range verified4804 hl hu
private theorem verified4806 : checkRange 4806 2 = true := rfl
private theorem half4806 : P199PureRanges.Between (fun i => check i = true) 4806 4808 := fun _ hl hu => checked_in_range verified4806 hl hu
private theorem verified4808 : checkRange 4808 2 = true := rfl
private theorem half4808 : P199PureRanges.Between (fun i => check i = true) 4808 4810 := fun _ hl hu => checked_in_range verified4808 hl hu
private theorem verified4810 : checkRange 4810 2 = true := rfl
private theorem half4810 : P199PureRanges.Between (fun i => check i = true) 4810 4812 := fun _ hl hu => checked_in_range verified4810 hl hu
private theorem verified4812 : checkRange 4812 2 = true := rfl
private theorem half4812 : P199PureRanges.Between (fun i => check i = true) 4812 4814 := fun _ hl hu => checked_in_range verified4812 hl hu
private theorem verified4814 : checkRange 4814 2 = true := rfl
private theorem half4814 : P199PureRanges.Between (fun i => check i = true) 4814 4816 := fun _ hl hu => checked_in_range verified4814 hl hu
private theorem verified4816 : checkRange 4816 2 = true := rfl
private theorem half4816 : P199PureRanges.Between (fun i => check i = true) 4816 4818 := fun _ hl hu => checked_in_range verified4816 hl hu
private theorem verified4818 : checkRange 4818 2 = true := rfl
private theorem half4818 : P199PureRanges.Between (fun i => check i = true) 4818 4820 := fun _ hl hu => checked_in_range verified4818 hl hu
private theorem verified4820 : checkRange 4820 2 = true := rfl
private theorem half4820 : P199PureRanges.Between (fun i => check i = true) 4820 4822 := fun _ hl hu => checked_in_range verified4820 hl hu
private theorem verified4822 : checkRange 4822 2 = true := rfl
private theorem half4822 : P199PureRanges.Between (fun i => check i = true) 4822 4824 := fun _ hl hu => checked_in_range verified4822 hl hu
private theorem verified4824 : checkRange 4824 2 = true := rfl
private theorem half4824 : P199PureRanges.Between (fun i => check i = true) 4824 4826 := fun _ hl hu => checked_in_range verified4824 hl hu
private theorem verified4826 : checkRange 4826 2 = true := rfl
private theorem half4826 : P199PureRanges.Between (fun i => check i = true) 4826 4828 := fun _ hl hu => checked_in_range verified4826 hl hu
private theorem verified4828 : checkRange 4828 2 = true := rfl
private theorem half4828 : P199PureRanges.Between (fun i => check i = true) 4828 4830 := fun _ hl hu => checked_in_range verified4828 hl hu
private theorem verified4830 : checkRange 4830 2 = true := rfl
private theorem half4830 : P199PureRanges.Between (fun i => check i = true) 4830 4832 := fun _ hl hu => checked_in_range verified4830 hl hu
private theorem verified4832 : checkRange 4832 2 = true := rfl
private theorem half4832 : P199PureRanges.Between (fun i => check i = true) 4832 4834 := fun _ hl hu => checked_in_range verified4832 hl hu
private theorem verified4834 : checkRange 4834 2 = true := rfl
private theorem half4834 : P199PureRanges.Between (fun i => check i = true) 4834 4836 := fun _ hl hu => checked_in_range verified4834 hl hu
private theorem verified4836 : checkRange 4836 2 = true := rfl
private theorem half4836 : P199PureRanges.Between (fun i => check i = true) 4836 4838 := fun _ hl hu => checked_in_range verified4836 hl hu
private theorem verified4838 : checkRange 4838 2 = true := rfl
private theorem half4838 : P199PureRanges.Between (fun i => check i = true) 4838 4840 := fun _ hl hu => checked_in_range verified4838 hl hu
private theorem verified4840 : checkRange 4840 2 = true := rfl
private theorem half4840 : P199PureRanges.Between (fun i => check i = true) 4840 4842 := fun _ hl hu => checked_in_range verified4840 hl hu
private theorem verified4842 : checkRange 4842 2 = true := rfl
private theorem half4842 : P199PureRanges.Between (fun i => check i = true) 4842 4844 := fun _ hl hu => checked_in_range verified4842 hl hu
private theorem verified4844 : checkRange 4844 2 = true := rfl
private theorem half4844 : P199PureRanges.Between (fun i => check i = true) 4844 4846 := fun _ hl hu => checked_in_range verified4844 hl hu
private theorem verified4846 : checkRange 4846 2 = true := rfl
private theorem half4846 : P199PureRanges.Between (fun i => check i = true) 4846 4848 := fun _ hl hu => checked_in_range verified4846 hl hu
theorem block4800 : P199PureRanges.Between (fun i => check i = true) 4800 4848 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half4800 (P199PureRanges.join half4802 half4804)) (P199PureRanges.join half4806 (P199PureRanges.join half4808 half4810))) (P199PureRanges.join (P199PureRanges.join half4812 (P199PureRanges.join half4814 half4816)) (P199PureRanges.join half4818 (P199PureRanges.join half4820 half4822)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half4824 (P199PureRanges.join half4826 half4828)) (P199PureRanges.join half4830 (P199PureRanges.join half4832 half4834))) (P199PureRanges.join (P199PureRanges.join half4836 (P199PureRanges.join half4838 half4840)) (P199PureRanges.join half4842 (P199PureRanges.join half4844 half4846)))))
end P199.FiniteCarry.Pure
