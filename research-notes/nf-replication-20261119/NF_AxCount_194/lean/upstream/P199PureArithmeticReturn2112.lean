module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified2112 : checkRange 2112 4 = true := rfl
private theorem half2112 : P199PureRanges.Between (fun i => check i = true) 2112 2116 := fun _ hl hu => checked_in_range verified2112 hl hu
private theorem verified2116 : checkRange 2116 4 = true := rfl
private theorem half2116 : P199PureRanges.Between (fun i => check i = true) 2116 2120 := fun _ hl hu => checked_in_range verified2116 hl hu
private theorem verified2120 : checkRange 2120 4 = true := rfl
private theorem half2120 : P199PureRanges.Between (fun i => check i = true) 2120 2124 := fun _ hl hu => checked_in_range verified2120 hl hu
private theorem verified2124 : checkRange 2124 4 = true := rfl
private theorem half2124 : P199PureRanges.Between (fun i => check i = true) 2124 2128 := fun _ hl hu => checked_in_range verified2124 hl hu
private theorem verified2128 : checkRange 2128 4 = true := rfl
private theorem half2128 : P199PureRanges.Between (fun i => check i = true) 2128 2132 := fun _ hl hu => checked_in_range verified2128 hl hu
private theorem verified2132 : checkRange 2132 4 = true := rfl
private theorem half2132 : P199PureRanges.Between (fun i => check i = true) 2132 2136 := fun _ hl hu => checked_in_range verified2132 hl hu
private theorem verified2136 : checkRange 2136 4 = true := rfl
private theorem half2136 : P199PureRanges.Between (fun i => check i = true) 2136 2140 := fun _ hl hu => checked_in_range verified2136 hl hu
private theorem verified2140 : checkRange 2140 4 = true := rfl
private theorem half2140 : P199PureRanges.Between (fun i => check i = true) 2140 2144 := fun _ hl hu => checked_in_range verified2140 hl hu
private theorem verified2144 : checkRange 2144 4 = true := rfl
private theorem half2144 : P199PureRanges.Between (fun i => check i = true) 2144 2148 := fun _ hl hu => checked_in_range verified2144 hl hu
private theorem verified2148 : checkRange 2148 4 = true := rfl
private theorem half2148 : P199PureRanges.Between (fun i => check i = true) 2148 2152 := fun _ hl hu => checked_in_range verified2148 hl hu
private theorem verified2152 : checkRange 2152 4 = true := rfl
private theorem half2152 : P199PureRanges.Between (fun i => check i = true) 2152 2156 := fun _ hl hu => checked_in_range verified2152 hl hu
private theorem verified2156 : checkRange 2156 4 = true := rfl
private theorem half2156 : P199PureRanges.Between (fun i => check i = true) 2156 2160 := fun _ hl hu => checked_in_range verified2156 hl hu
theorem block2112 : P199PureRanges.Between (fun i => check i = true) 2112 2160 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2112 (P199PureRanges.join half2116 half2120)) (P199PureRanges.join half2124 (P199PureRanges.join half2128 half2132))) (P199PureRanges.join (P199PureRanges.join half2136 (P199PureRanges.join half2140 half2144)) (P199PureRanges.join half2148 (P199PureRanges.join half2152 half2156))))
end P199.ArithmeticReturn.Pure
