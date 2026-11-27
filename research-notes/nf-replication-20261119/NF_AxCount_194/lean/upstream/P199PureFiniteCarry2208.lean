module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified2208 : checkRange 2208 2 = true := rfl
private theorem half2208 : P199PureRanges.Between (fun i => check i = true) 2208 2210 := fun _ hl hu => checked_in_range verified2208 hl hu
private theorem verified2210 : checkRange 2210 2 = true := rfl
private theorem half2210 : P199PureRanges.Between (fun i => check i = true) 2210 2212 := fun _ hl hu => checked_in_range verified2210 hl hu
private theorem verified2212 : checkRange 2212 2 = true := rfl
private theorem half2212 : P199PureRanges.Between (fun i => check i = true) 2212 2214 := fun _ hl hu => checked_in_range verified2212 hl hu
private theorem verified2214 : checkRange 2214 2 = true := rfl
private theorem half2214 : P199PureRanges.Between (fun i => check i = true) 2214 2216 := fun _ hl hu => checked_in_range verified2214 hl hu
private theorem verified2216 : checkRange 2216 2 = true := rfl
private theorem half2216 : P199PureRanges.Between (fun i => check i = true) 2216 2218 := fun _ hl hu => checked_in_range verified2216 hl hu
private theorem verified2218 : checkRange 2218 2 = true := rfl
private theorem half2218 : P199PureRanges.Between (fun i => check i = true) 2218 2220 := fun _ hl hu => checked_in_range verified2218 hl hu
private theorem verified2220 : checkRange 2220 2 = true := rfl
private theorem half2220 : P199PureRanges.Between (fun i => check i = true) 2220 2222 := fun _ hl hu => checked_in_range verified2220 hl hu
private theorem verified2222 : checkRange 2222 2 = true := rfl
private theorem half2222 : P199PureRanges.Between (fun i => check i = true) 2222 2224 := fun _ hl hu => checked_in_range verified2222 hl hu
private theorem verified2224 : checkRange 2224 2 = true := rfl
private theorem half2224 : P199PureRanges.Between (fun i => check i = true) 2224 2226 := fun _ hl hu => checked_in_range verified2224 hl hu
private theorem verified2226 : checkRange 2226 2 = true := rfl
private theorem half2226 : P199PureRanges.Between (fun i => check i = true) 2226 2228 := fun _ hl hu => checked_in_range verified2226 hl hu
private theorem verified2228 : checkRange 2228 2 = true := rfl
private theorem half2228 : P199PureRanges.Between (fun i => check i = true) 2228 2230 := fun _ hl hu => checked_in_range verified2228 hl hu
private theorem verified2230 : checkRange 2230 2 = true := rfl
private theorem half2230 : P199PureRanges.Between (fun i => check i = true) 2230 2232 := fun _ hl hu => checked_in_range verified2230 hl hu
private theorem verified2232 : checkRange 2232 2 = true := rfl
private theorem half2232 : P199PureRanges.Between (fun i => check i = true) 2232 2234 := fun _ hl hu => checked_in_range verified2232 hl hu
private theorem verified2234 : checkRange 2234 2 = true := rfl
private theorem half2234 : P199PureRanges.Between (fun i => check i = true) 2234 2236 := fun _ hl hu => checked_in_range verified2234 hl hu
private theorem verified2236 : checkRange 2236 2 = true := rfl
private theorem half2236 : P199PureRanges.Between (fun i => check i = true) 2236 2238 := fun _ hl hu => checked_in_range verified2236 hl hu
private theorem verified2238 : checkRange 2238 2 = true := rfl
private theorem half2238 : P199PureRanges.Between (fun i => check i = true) 2238 2240 := fun _ hl hu => checked_in_range verified2238 hl hu
private theorem verified2240 : checkRange 2240 2 = true := rfl
private theorem half2240 : P199PureRanges.Between (fun i => check i = true) 2240 2242 := fun _ hl hu => checked_in_range verified2240 hl hu
private theorem verified2242 : checkRange 2242 2 = true := rfl
private theorem half2242 : P199PureRanges.Between (fun i => check i = true) 2242 2244 := fun _ hl hu => checked_in_range verified2242 hl hu
private theorem verified2244 : checkRange 2244 2 = true := rfl
private theorem half2244 : P199PureRanges.Between (fun i => check i = true) 2244 2246 := fun _ hl hu => checked_in_range verified2244 hl hu
private theorem verified2246 : checkRange 2246 2 = true := rfl
private theorem half2246 : P199PureRanges.Between (fun i => check i = true) 2246 2248 := fun _ hl hu => checked_in_range verified2246 hl hu
private theorem verified2248 : checkRange 2248 2 = true := rfl
private theorem half2248 : P199PureRanges.Between (fun i => check i = true) 2248 2250 := fun _ hl hu => checked_in_range verified2248 hl hu
private theorem verified2250 : checkRange 2250 2 = true := rfl
private theorem half2250 : P199PureRanges.Between (fun i => check i = true) 2250 2252 := fun _ hl hu => checked_in_range verified2250 hl hu
private theorem verified2252 : checkRange 2252 2 = true := rfl
private theorem half2252 : P199PureRanges.Between (fun i => check i = true) 2252 2254 := fun _ hl hu => checked_in_range verified2252 hl hu
private theorem verified2254 : checkRange 2254 2 = true := rfl
private theorem half2254 : P199PureRanges.Between (fun i => check i = true) 2254 2256 := fun _ hl hu => checked_in_range verified2254 hl hu
theorem block2208 : P199PureRanges.Between (fun i => check i = true) 2208 2256 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2208 (P199PureRanges.join half2210 half2212)) (P199PureRanges.join half2214 (P199PureRanges.join half2216 half2218))) (P199PureRanges.join (P199PureRanges.join half2220 (P199PureRanges.join half2222 half2224)) (P199PureRanges.join half2226 (P199PureRanges.join half2228 half2230)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2232 (P199PureRanges.join half2234 half2236)) (P199PureRanges.join half2238 (P199PureRanges.join half2240 half2242))) (P199PureRanges.join (P199PureRanges.join half2244 (P199PureRanges.join half2246 half2248)) (P199PureRanges.join half2250 (P199PureRanges.join half2252 half2254)))))
end P199.FiniteCarry.Pure
