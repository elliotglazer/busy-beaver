module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified2160 : checkRange 2160 2 = true := rfl
private theorem half2160 : P199PureRanges.Between (fun i => check i = true) 2160 2162 := fun _ hl hu => checked_in_range verified2160 hl hu
private theorem verified2162 : checkRange 2162 2 = true := rfl
private theorem half2162 : P199PureRanges.Between (fun i => check i = true) 2162 2164 := fun _ hl hu => checked_in_range verified2162 hl hu
private theorem verified2164 : checkRange 2164 2 = true := rfl
private theorem half2164 : P199PureRanges.Between (fun i => check i = true) 2164 2166 := fun _ hl hu => checked_in_range verified2164 hl hu
private theorem verified2166 : checkRange 2166 2 = true := rfl
private theorem half2166 : P199PureRanges.Between (fun i => check i = true) 2166 2168 := fun _ hl hu => checked_in_range verified2166 hl hu
private theorem verified2168 : checkRange 2168 2 = true := rfl
private theorem half2168 : P199PureRanges.Between (fun i => check i = true) 2168 2170 := fun _ hl hu => checked_in_range verified2168 hl hu
private theorem verified2170 : checkRange 2170 2 = true := rfl
private theorem half2170 : P199PureRanges.Between (fun i => check i = true) 2170 2172 := fun _ hl hu => checked_in_range verified2170 hl hu
private theorem verified2172 : checkRange 2172 2 = true := rfl
private theorem half2172 : P199PureRanges.Between (fun i => check i = true) 2172 2174 := fun _ hl hu => checked_in_range verified2172 hl hu
private theorem verified2174 : checkRange 2174 2 = true := rfl
private theorem half2174 : P199PureRanges.Between (fun i => check i = true) 2174 2176 := fun _ hl hu => checked_in_range verified2174 hl hu
private theorem verified2176 : checkRange 2176 2 = true := rfl
private theorem half2176 : P199PureRanges.Between (fun i => check i = true) 2176 2178 := fun _ hl hu => checked_in_range verified2176 hl hu
private theorem verified2178 : checkRange 2178 2 = true := rfl
private theorem half2178 : P199PureRanges.Between (fun i => check i = true) 2178 2180 := fun _ hl hu => checked_in_range verified2178 hl hu
private theorem verified2180 : checkRange 2180 2 = true := rfl
private theorem half2180 : P199PureRanges.Between (fun i => check i = true) 2180 2182 := fun _ hl hu => checked_in_range verified2180 hl hu
private theorem verified2182 : checkRange 2182 2 = true := rfl
private theorem half2182 : P199PureRanges.Between (fun i => check i = true) 2182 2184 := fun _ hl hu => checked_in_range verified2182 hl hu
private theorem verified2184 : checkRange 2184 2 = true := rfl
private theorem half2184 : P199PureRanges.Between (fun i => check i = true) 2184 2186 := fun _ hl hu => checked_in_range verified2184 hl hu
private theorem verified2186 : checkRange 2186 2 = true := rfl
private theorem half2186 : P199PureRanges.Between (fun i => check i = true) 2186 2188 := fun _ hl hu => checked_in_range verified2186 hl hu
private theorem verified2188 : checkRange 2188 2 = true := rfl
private theorem half2188 : P199PureRanges.Between (fun i => check i = true) 2188 2190 := fun _ hl hu => checked_in_range verified2188 hl hu
private theorem verified2190 : checkRange 2190 2 = true := rfl
private theorem half2190 : P199PureRanges.Between (fun i => check i = true) 2190 2192 := fun _ hl hu => checked_in_range verified2190 hl hu
private theorem verified2192 : checkRange 2192 2 = true := rfl
private theorem half2192 : P199PureRanges.Between (fun i => check i = true) 2192 2194 := fun _ hl hu => checked_in_range verified2192 hl hu
private theorem verified2194 : checkRange 2194 2 = true := rfl
private theorem half2194 : P199PureRanges.Between (fun i => check i = true) 2194 2196 := fun _ hl hu => checked_in_range verified2194 hl hu
private theorem verified2196 : checkRange 2196 2 = true := rfl
private theorem half2196 : P199PureRanges.Between (fun i => check i = true) 2196 2198 := fun _ hl hu => checked_in_range verified2196 hl hu
private theorem verified2198 : checkRange 2198 2 = true := rfl
private theorem half2198 : P199PureRanges.Between (fun i => check i = true) 2198 2200 := fun _ hl hu => checked_in_range verified2198 hl hu
private theorem verified2200 : checkRange 2200 2 = true := rfl
private theorem half2200 : P199PureRanges.Between (fun i => check i = true) 2200 2202 := fun _ hl hu => checked_in_range verified2200 hl hu
private theorem verified2202 : checkRange 2202 2 = true := rfl
private theorem half2202 : P199PureRanges.Between (fun i => check i = true) 2202 2204 := fun _ hl hu => checked_in_range verified2202 hl hu
private theorem verified2204 : checkRange 2204 2 = true := rfl
private theorem half2204 : P199PureRanges.Between (fun i => check i = true) 2204 2206 := fun _ hl hu => checked_in_range verified2204 hl hu
private theorem verified2206 : checkRange 2206 2 = true := rfl
private theorem half2206 : P199PureRanges.Between (fun i => check i = true) 2206 2208 := fun _ hl hu => checked_in_range verified2206 hl hu
theorem block2160 : P199PureRanges.Between (fun i => check i = true) 2160 2208 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2160 (P199PureRanges.join half2162 half2164)) (P199PureRanges.join half2166 (P199PureRanges.join half2168 half2170))) (P199PureRanges.join (P199PureRanges.join half2172 (P199PureRanges.join half2174 half2176)) (P199PureRanges.join half2178 (P199PureRanges.join half2180 half2182)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2184 (P199PureRanges.join half2186 half2188)) (P199PureRanges.join half2190 (P199PureRanges.join half2192 half2194))) (P199PureRanges.join (P199PureRanges.join half2196 (P199PureRanges.join half2198 half2200)) (P199PureRanges.join half2202 (P199PureRanges.join half2204 half2206)))))
end P199.FiniteCarry.Pure
