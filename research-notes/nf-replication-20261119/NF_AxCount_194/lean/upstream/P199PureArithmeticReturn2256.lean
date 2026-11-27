module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified2256 : checkRange 2256 4 = true := rfl
private theorem half2256 : P199PureRanges.Between (fun i => check i = true) 2256 2260 := fun _ hl hu => checked_in_range verified2256 hl hu
private theorem verified2260 : checkRange 2260 4 = true := rfl
private theorem half2260 : P199PureRanges.Between (fun i => check i = true) 2260 2264 := fun _ hl hu => checked_in_range verified2260 hl hu
private theorem verified2264 : checkRange 2264 4 = true := rfl
private theorem half2264 : P199PureRanges.Between (fun i => check i = true) 2264 2268 := fun _ hl hu => checked_in_range verified2264 hl hu
private theorem verified2268 : checkRange 2268 4 = true := rfl
private theorem half2268 : P199PureRanges.Between (fun i => check i = true) 2268 2272 := fun _ hl hu => checked_in_range verified2268 hl hu
private theorem verified2272 : checkRange 2272 4 = true := rfl
private theorem half2272 : P199PureRanges.Between (fun i => check i = true) 2272 2276 := fun _ hl hu => checked_in_range verified2272 hl hu
private theorem verified2276 : checkRange 2276 4 = true := rfl
private theorem half2276 : P199PureRanges.Between (fun i => check i = true) 2276 2280 := fun _ hl hu => checked_in_range verified2276 hl hu
private theorem verified2280 : checkRange 2280 4 = true := rfl
private theorem half2280 : P199PureRanges.Between (fun i => check i = true) 2280 2284 := fun _ hl hu => checked_in_range verified2280 hl hu
private theorem verified2284 : checkRange 2284 4 = true := rfl
private theorem half2284 : P199PureRanges.Between (fun i => check i = true) 2284 2288 := fun _ hl hu => checked_in_range verified2284 hl hu
private theorem verified2288 : checkRange 2288 4 = true := rfl
private theorem half2288 : P199PureRanges.Between (fun i => check i = true) 2288 2292 := fun _ hl hu => checked_in_range verified2288 hl hu
private theorem verified2292 : checkRange 2292 4 = true := rfl
private theorem half2292 : P199PureRanges.Between (fun i => check i = true) 2292 2296 := fun _ hl hu => checked_in_range verified2292 hl hu
private theorem verified2296 : checkRange 2296 4 = true := rfl
private theorem half2296 : P199PureRanges.Between (fun i => check i = true) 2296 2300 := fun _ hl hu => checked_in_range verified2296 hl hu
private theorem verified2300 : checkRange 2300 4 = true := rfl
private theorem half2300 : P199PureRanges.Between (fun i => check i = true) 2300 2304 := fun _ hl hu => checked_in_range verified2300 hl hu
theorem block2256 : P199PureRanges.Between (fun i => check i = true) 2256 2304 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2256 (P199PureRanges.join half2260 half2264)) (P199PureRanges.join half2268 (P199PureRanges.join half2272 half2276))) (P199PureRanges.join (P199PureRanges.join half2280 (P199PureRanges.join half2284 half2288)) (P199PureRanges.join half2292 (P199PureRanges.join half2296 half2300))))
end P199.ArithmeticReturn.Pure
