module
public import P200PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P200.ArithmeticReturn.Pure
private theorem verified2832 : checkRange 2832 4 = true := rfl
private theorem half2832 : P200PureRanges.Between (fun i => check i = true) 2832 2836 := fun _ hl hu => checked_in_range verified2832 hl hu
private theorem verified2836 : checkRange 2836 4 = true := rfl
private theorem half2836 : P200PureRanges.Between (fun i => check i = true) 2836 2840 := fun _ hl hu => checked_in_range verified2836 hl hu
private theorem verified2840 : checkRange 2840 4 = true := rfl
private theorem half2840 : P200PureRanges.Between (fun i => check i = true) 2840 2844 := fun _ hl hu => checked_in_range verified2840 hl hu
private theorem verified2844 : checkRange 2844 4 = true := rfl
private theorem half2844 : P200PureRanges.Between (fun i => check i = true) 2844 2848 := fun _ hl hu => checked_in_range verified2844 hl hu
private theorem verified2848 : checkRange 2848 4 = true := rfl
private theorem half2848 : P200PureRanges.Between (fun i => check i = true) 2848 2852 := fun _ hl hu => checked_in_range verified2848 hl hu
private theorem verified2852 : checkRange 2852 4 = true := rfl
private theorem half2852 : P200PureRanges.Between (fun i => check i = true) 2852 2856 := fun _ hl hu => checked_in_range verified2852 hl hu
private theorem verified2856 : checkRange 2856 4 = true := rfl
private theorem half2856 : P200PureRanges.Between (fun i => check i = true) 2856 2860 := fun _ hl hu => checked_in_range verified2856 hl hu
private theorem verified2860 : checkRange 2860 4 = true := rfl
private theorem half2860 : P200PureRanges.Between (fun i => check i = true) 2860 2864 := fun _ hl hu => checked_in_range verified2860 hl hu
private theorem verified2864 : checkRange 2864 4 = true := rfl
private theorem half2864 : P200PureRanges.Between (fun i => check i = true) 2864 2868 := fun _ hl hu => checked_in_range verified2864 hl hu
private theorem verified2868 : checkRange 2868 4 = true := rfl
private theorem half2868 : P200PureRanges.Between (fun i => check i = true) 2868 2872 := fun _ hl hu => checked_in_range verified2868 hl hu
private theorem verified2872 : checkRange 2872 4 = true := rfl
private theorem half2872 : P200PureRanges.Between (fun i => check i = true) 2872 2876 := fun _ hl hu => checked_in_range verified2872 hl hu
private theorem verified2876 : checkRange 2876 4 = true := rfl
private theorem half2876 : P200PureRanges.Between (fun i => check i = true) 2876 2880 := fun _ hl hu => checked_in_range verified2876 hl hu
theorem block2832 : P200PureRanges.Between (fun i => check i = true) 2832 2880 := (P200PureRanges.join (P200PureRanges.join (P200PureRanges.join half2832 (P200PureRanges.join half2836 half2840)) (P200PureRanges.join half2844 (P200PureRanges.join half2848 half2852))) (P200PureRanges.join (P200PureRanges.join half2856 (P200PureRanges.join half2860 half2864)) (P200PureRanges.join half2868 (P200PureRanges.join half2872 half2876))))
end P200.ArithmeticReturn.Pure
