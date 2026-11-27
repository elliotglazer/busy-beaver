module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified2784 : checkRange 2784 4 = true := rfl
private theorem half2784 : P199PureRanges.Between (fun i => check i = true) 2784 2788 := fun _ hl hu => checked_in_range verified2784 hl hu
private theorem verified2788 : checkRange 2788 4 = true := rfl
private theorem half2788 : P199PureRanges.Between (fun i => check i = true) 2788 2792 := fun _ hl hu => checked_in_range verified2788 hl hu
private theorem verified2792 : checkRange 2792 4 = true := rfl
private theorem half2792 : P199PureRanges.Between (fun i => check i = true) 2792 2796 := fun _ hl hu => checked_in_range verified2792 hl hu
private theorem verified2796 : checkRange 2796 4 = true := rfl
private theorem half2796 : P199PureRanges.Between (fun i => check i = true) 2796 2800 := fun _ hl hu => checked_in_range verified2796 hl hu
private theorem verified2800 : checkRange 2800 4 = true := rfl
private theorem half2800 : P199PureRanges.Between (fun i => check i = true) 2800 2804 := fun _ hl hu => checked_in_range verified2800 hl hu
private theorem verified2804 : checkRange 2804 4 = true := rfl
private theorem half2804 : P199PureRanges.Between (fun i => check i = true) 2804 2808 := fun _ hl hu => checked_in_range verified2804 hl hu
private theorem verified2808 : checkRange 2808 4 = true := rfl
private theorem half2808 : P199PureRanges.Between (fun i => check i = true) 2808 2812 := fun _ hl hu => checked_in_range verified2808 hl hu
private theorem verified2812 : checkRange 2812 4 = true := rfl
private theorem half2812 : P199PureRanges.Between (fun i => check i = true) 2812 2816 := fun _ hl hu => checked_in_range verified2812 hl hu
private theorem verified2816 : checkRange 2816 4 = true := rfl
private theorem half2816 : P199PureRanges.Between (fun i => check i = true) 2816 2820 := fun _ hl hu => checked_in_range verified2816 hl hu
private theorem verified2820 : checkRange 2820 4 = true := rfl
private theorem half2820 : P199PureRanges.Between (fun i => check i = true) 2820 2824 := fun _ hl hu => checked_in_range verified2820 hl hu
private theorem verified2824 : checkRange 2824 4 = true := rfl
private theorem half2824 : P199PureRanges.Between (fun i => check i = true) 2824 2828 := fun _ hl hu => checked_in_range verified2824 hl hu
private theorem verified2828 : checkRange 2828 4 = true := rfl
private theorem half2828 : P199PureRanges.Between (fun i => check i = true) 2828 2832 := fun _ hl hu => checked_in_range verified2828 hl hu
theorem block2784 : P199PureRanges.Between (fun i => check i = true) 2784 2832 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2784 (P199PureRanges.join half2788 half2792)) (P199PureRanges.join half2796 (P199PureRanges.join half2800 half2804))) (P199PureRanges.join (P199PureRanges.join half2808 (P199PureRanges.join half2812 half2816)) (P199PureRanges.join half2820 (P199PureRanges.join half2824 half2828))))
end P199.ArithmeticReturn.Pure
