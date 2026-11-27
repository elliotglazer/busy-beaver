module
public import P200PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P200.ArithmeticReturn.Pure
private theorem verified2160 : checkRange 2160 4 = true := rfl
private theorem half2160 : P200PureRanges.Between (fun i => check i = true) 2160 2164 := fun _ hl hu => checked_in_range verified2160 hl hu
private theorem verified2164 : checkRange 2164 4 = true := rfl
private theorem half2164 : P200PureRanges.Between (fun i => check i = true) 2164 2168 := fun _ hl hu => checked_in_range verified2164 hl hu
private theorem verified2168 : checkRange 2168 4 = true := rfl
private theorem half2168 : P200PureRanges.Between (fun i => check i = true) 2168 2172 := fun _ hl hu => checked_in_range verified2168 hl hu
private theorem verified2172 : checkRange 2172 4 = true := rfl
private theorem half2172 : P200PureRanges.Between (fun i => check i = true) 2172 2176 := fun _ hl hu => checked_in_range verified2172 hl hu
private theorem verified2176 : checkRange 2176 4 = true := rfl
private theorem half2176 : P200PureRanges.Between (fun i => check i = true) 2176 2180 := fun _ hl hu => checked_in_range verified2176 hl hu
private theorem verified2180 : checkRange 2180 4 = true := rfl
private theorem half2180 : P200PureRanges.Between (fun i => check i = true) 2180 2184 := fun _ hl hu => checked_in_range verified2180 hl hu
private theorem verified2184 : checkRange 2184 4 = true := rfl
private theorem half2184 : P200PureRanges.Between (fun i => check i = true) 2184 2188 := fun _ hl hu => checked_in_range verified2184 hl hu
private theorem verified2188 : checkRange 2188 4 = true := rfl
private theorem half2188 : P200PureRanges.Between (fun i => check i = true) 2188 2192 := fun _ hl hu => checked_in_range verified2188 hl hu
private theorem verified2192 : checkRange 2192 4 = true := rfl
private theorem half2192 : P200PureRanges.Between (fun i => check i = true) 2192 2196 := fun _ hl hu => checked_in_range verified2192 hl hu
private theorem verified2196 : checkRange 2196 4 = true := rfl
private theorem half2196 : P200PureRanges.Between (fun i => check i = true) 2196 2200 := fun _ hl hu => checked_in_range verified2196 hl hu
private theorem verified2200 : checkRange 2200 4 = true := rfl
private theorem half2200 : P200PureRanges.Between (fun i => check i = true) 2200 2204 := fun _ hl hu => checked_in_range verified2200 hl hu
private theorem verified2204 : checkRange 2204 4 = true := rfl
private theorem half2204 : P200PureRanges.Between (fun i => check i = true) 2204 2208 := fun _ hl hu => checked_in_range verified2204 hl hu
theorem block2160 : P200PureRanges.Between (fun i => check i = true) 2160 2208 := (P200PureRanges.join (P200PureRanges.join (P200PureRanges.join half2160 (P200PureRanges.join half2164 half2168)) (P200PureRanges.join half2172 (P200PureRanges.join half2176 half2180))) (P200PureRanges.join (P200PureRanges.join half2184 (P200PureRanges.join half2188 half2192)) (P200PureRanges.join half2196 (P200PureRanges.join half2200 half2204))))
end P200.ArithmeticReturn.Pure
