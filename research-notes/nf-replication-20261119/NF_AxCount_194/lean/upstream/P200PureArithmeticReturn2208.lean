module
public import P200PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P200.ArithmeticReturn.Pure
private theorem verified2208 : checkRange 2208 4 = true := rfl
private theorem half2208 : P200PureRanges.Between (fun i => check i = true) 2208 2212 := fun _ hl hu => checked_in_range verified2208 hl hu
private theorem verified2212 : checkRange 2212 4 = true := rfl
private theorem half2212 : P200PureRanges.Between (fun i => check i = true) 2212 2216 := fun _ hl hu => checked_in_range verified2212 hl hu
private theorem verified2216 : checkRange 2216 4 = true := rfl
private theorem half2216 : P200PureRanges.Between (fun i => check i = true) 2216 2220 := fun _ hl hu => checked_in_range verified2216 hl hu
private theorem verified2220 : checkRange 2220 4 = true := rfl
private theorem half2220 : P200PureRanges.Between (fun i => check i = true) 2220 2224 := fun _ hl hu => checked_in_range verified2220 hl hu
private theorem verified2224 : checkRange 2224 4 = true := rfl
private theorem half2224 : P200PureRanges.Between (fun i => check i = true) 2224 2228 := fun _ hl hu => checked_in_range verified2224 hl hu
private theorem verified2228 : checkRange 2228 4 = true := rfl
private theorem half2228 : P200PureRanges.Between (fun i => check i = true) 2228 2232 := fun _ hl hu => checked_in_range verified2228 hl hu
private theorem verified2232 : checkRange 2232 4 = true := rfl
private theorem half2232 : P200PureRanges.Between (fun i => check i = true) 2232 2236 := fun _ hl hu => checked_in_range verified2232 hl hu
private theorem verified2236 : checkRange 2236 4 = true := rfl
private theorem half2236 : P200PureRanges.Between (fun i => check i = true) 2236 2240 := fun _ hl hu => checked_in_range verified2236 hl hu
private theorem verified2240 : checkRange 2240 4 = true := rfl
private theorem half2240 : P200PureRanges.Between (fun i => check i = true) 2240 2244 := fun _ hl hu => checked_in_range verified2240 hl hu
private theorem verified2244 : checkRange 2244 4 = true := rfl
private theorem half2244 : P200PureRanges.Between (fun i => check i = true) 2244 2248 := fun _ hl hu => checked_in_range verified2244 hl hu
private theorem verified2248 : checkRange 2248 4 = true := rfl
private theorem half2248 : P200PureRanges.Between (fun i => check i = true) 2248 2252 := fun _ hl hu => checked_in_range verified2248 hl hu
private theorem verified2252 : checkRange 2252 4 = true := rfl
private theorem half2252 : P200PureRanges.Between (fun i => check i = true) 2252 2256 := fun _ hl hu => checked_in_range verified2252 hl hu
theorem block2208 : P200PureRanges.Between (fun i => check i = true) 2208 2256 := (P200PureRanges.join (P200PureRanges.join (P200PureRanges.join half2208 (P200PureRanges.join half2212 half2216)) (P200PureRanges.join half2220 (P200PureRanges.join half2224 half2228))) (P200PureRanges.join (P200PureRanges.join half2232 (P200PureRanges.join half2236 half2240)) (P200PureRanges.join half2244 (P200PureRanges.join half2248 half2252))))
end P200.ArithmeticReturn.Pure
