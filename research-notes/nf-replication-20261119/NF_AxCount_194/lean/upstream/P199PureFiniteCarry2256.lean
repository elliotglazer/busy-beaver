module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified2256 : checkRange 2256 2 = true := rfl
private theorem half2256 : P199PureRanges.Between (fun i => check i = true) 2256 2258 := fun _ hl hu => checked_in_range verified2256 hl hu
private theorem verified2258 : checkRange 2258 2 = true := rfl
private theorem half2258 : P199PureRanges.Between (fun i => check i = true) 2258 2260 := fun _ hl hu => checked_in_range verified2258 hl hu
private theorem verified2260 : checkRange 2260 2 = true := rfl
private theorem half2260 : P199PureRanges.Between (fun i => check i = true) 2260 2262 := fun _ hl hu => checked_in_range verified2260 hl hu
private theorem verified2262 : checkRange 2262 2 = true := rfl
private theorem half2262 : P199PureRanges.Between (fun i => check i = true) 2262 2264 := fun _ hl hu => checked_in_range verified2262 hl hu
private theorem verified2264 : checkRange 2264 2 = true := rfl
private theorem half2264 : P199PureRanges.Between (fun i => check i = true) 2264 2266 := fun _ hl hu => checked_in_range verified2264 hl hu
private theorem verified2266 : checkRange 2266 2 = true := rfl
private theorem half2266 : P199PureRanges.Between (fun i => check i = true) 2266 2268 := fun _ hl hu => checked_in_range verified2266 hl hu
private theorem verified2268 : checkRange 2268 2 = true := rfl
private theorem half2268 : P199PureRanges.Between (fun i => check i = true) 2268 2270 := fun _ hl hu => checked_in_range verified2268 hl hu
private theorem verified2270 : checkRange 2270 2 = true := rfl
private theorem half2270 : P199PureRanges.Between (fun i => check i = true) 2270 2272 := fun _ hl hu => checked_in_range verified2270 hl hu
private theorem verified2272 : checkRange 2272 2 = true := rfl
private theorem half2272 : P199PureRanges.Between (fun i => check i = true) 2272 2274 := fun _ hl hu => checked_in_range verified2272 hl hu
private theorem verified2274 : checkRange 2274 2 = true := rfl
private theorem half2274 : P199PureRanges.Between (fun i => check i = true) 2274 2276 := fun _ hl hu => checked_in_range verified2274 hl hu
private theorem verified2276 : checkRange 2276 2 = true := rfl
private theorem half2276 : P199PureRanges.Between (fun i => check i = true) 2276 2278 := fun _ hl hu => checked_in_range verified2276 hl hu
private theorem verified2278 : checkRange 2278 2 = true := rfl
private theorem half2278 : P199PureRanges.Between (fun i => check i = true) 2278 2280 := fun _ hl hu => checked_in_range verified2278 hl hu
private theorem verified2280 : checkRange 2280 2 = true := rfl
private theorem half2280 : P199PureRanges.Between (fun i => check i = true) 2280 2282 := fun _ hl hu => checked_in_range verified2280 hl hu
private theorem verified2282 : checkRange 2282 2 = true := rfl
private theorem half2282 : P199PureRanges.Between (fun i => check i = true) 2282 2284 := fun _ hl hu => checked_in_range verified2282 hl hu
private theorem verified2284 : checkRange 2284 2 = true := rfl
private theorem half2284 : P199PureRanges.Between (fun i => check i = true) 2284 2286 := fun _ hl hu => checked_in_range verified2284 hl hu
private theorem verified2286 : checkRange 2286 2 = true := rfl
private theorem half2286 : P199PureRanges.Between (fun i => check i = true) 2286 2288 := fun _ hl hu => checked_in_range verified2286 hl hu
private theorem verified2288 : checkRange 2288 2 = true := rfl
private theorem half2288 : P199PureRanges.Between (fun i => check i = true) 2288 2290 := fun _ hl hu => checked_in_range verified2288 hl hu
private theorem verified2290 : checkRange 2290 2 = true := rfl
private theorem half2290 : P199PureRanges.Between (fun i => check i = true) 2290 2292 := fun _ hl hu => checked_in_range verified2290 hl hu
private theorem verified2292 : checkRange 2292 2 = true := rfl
private theorem half2292 : P199PureRanges.Between (fun i => check i = true) 2292 2294 := fun _ hl hu => checked_in_range verified2292 hl hu
private theorem verified2294 : checkRange 2294 2 = true := rfl
private theorem half2294 : P199PureRanges.Between (fun i => check i = true) 2294 2296 := fun _ hl hu => checked_in_range verified2294 hl hu
private theorem verified2296 : checkRange 2296 2 = true := rfl
private theorem half2296 : P199PureRanges.Between (fun i => check i = true) 2296 2298 := fun _ hl hu => checked_in_range verified2296 hl hu
private theorem verified2298 : checkRange 2298 2 = true := rfl
private theorem half2298 : P199PureRanges.Between (fun i => check i = true) 2298 2300 := fun _ hl hu => checked_in_range verified2298 hl hu
private theorem verified2300 : checkRange 2300 2 = true := rfl
private theorem half2300 : P199PureRanges.Between (fun i => check i = true) 2300 2302 := fun _ hl hu => checked_in_range verified2300 hl hu
private theorem verified2302 : checkRange 2302 2 = true := rfl
private theorem half2302 : P199PureRanges.Between (fun i => check i = true) 2302 2304 := fun _ hl hu => checked_in_range verified2302 hl hu
theorem block2256 : P199PureRanges.Between (fun i => check i = true) 2256 2304 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2256 (P199PureRanges.join half2258 half2260)) (P199PureRanges.join half2262 (P199PureRanges.join half2264 half2266))) (P199PureRanges.join (P199PureRanges.join half2268 (P199PureRanges.join half2270 half2272)) (P199PureRanges.join half2274 (P199PureRanges.join half2276 half2278)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2280 (P199PureRanges.join half2282 half2284)) (P199PureRanges.join half2286 (P199PureRanges.join half2288 half2290))) (P199PureRanges.join (P199PureRanges.join half2292 (P199PureRanges.join half2294 half2296)) (P199PureRanges.join half2298 (P199PureRanges.join half2300 half2302)))))
end P199.FiniteCarry.Pure
