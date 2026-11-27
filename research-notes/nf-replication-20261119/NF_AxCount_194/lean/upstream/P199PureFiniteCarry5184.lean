module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified5184 : checkRange 5184 2 = true := rfl
private theorem half5184 : P199PureRanges.Between (fun i => check i = true) 5184 5186 := fun _ hl hu => checked_in_range verified5184 hl hu
private theorem verified5186 : checkRange 5186 2 = true := rfl
private theorem half5186 : P199PureRanges.Between (fun i => check i = true) 5186 5188 := fun _ hl hu => checked_in_range verified5186 hl hu
private theorem verified5188 : checkRange 5188 2 = true := rfl
private theorem half5188 : P199PureRanges.Between (fun i => check i = true) 5188 5190 := fun _ hl hu => checked_in_range verified5188 hl hu
private theorem verified5190 : checkRange 5190 2 = true := rfl
private theorem half5190 : P199PureRanges.Between (fun i => check i = true) 5190 5192 := fun _ hl hu => checked_in_range verified5190 hl hu
private theorem verified5192 : checkRange 5192 2 = true := rfl
private theorem half5192 : P199PureRanges.Between (fun i => check i = true) 5192 5194 := fun _ hl hu => checked_in_range verified5192 hl hu
private theorem verified5194 : checkRange 5194 2 = true := rfl
private theorem half5194 : P199PureRanges.Between (fun i => check i = true) 5194 5196 := fun _ hl hu => checked_in_range verified5194 hl hu
private theorem verified5196 : checkRange 5196 2 = true := rfl
private theorem half5196 : P199PureRanges.Between (fun i => check i = true) 5196 5198 := fun _ hl hu => checked_in_range verified5196 hl hu
private theorem verified5198 : checkRange 5198 2 = true := rfl
private theorem half5198 : P199PureRanges.Between (fun i => check i = true) 5198 5200 := fun _ hl hu => checked_in_range verified5198 hl hu
private theorem verified5200 : checkRange 5200 2 = true := rfl
private theorem half5200 : P199PureRanges.Between (fun i => check i = true) 5200 5202 := fun _ hl hu => checked_in_range verified5200 hl hu
private theorem verified5202 : checkRange 5202 2 = true := rfl
private theorem half5202 : P199PureRanges.Between (fun i => check i = true) 5202 5204 := fun _ hl hu => checked_in_range verified5202 hl hu
private theorem verified5204 : checkRange 5204 2 = true := rfl
private theorem half5204 : P199PureRanges.Between (fun i => check i = true) 5204 5206 := fun _ hl hu => checked_in_range verified5204 hl hu
private theorem verified5206 : checkRange 5206 2 = true := rfl
private theorem half5206 : P199PureRanges.Between (fun i => check i = true) 5206 5208 := fun _ hl hu => checked_in_range verified5206 hl hu
private theorem verified5208 : checkRange 5208 2 = true := rfl
private theorem half5208 : P199PureRanges.Between (fun i => check i = true) 5208 5210 := fun _ hl hu => checked_in_range verified5208 hl hu
private theorem verified5210 : checkRange 5210 2 = true := rfl
private theorem half5210 : P199PureRanges.Between (fun i => check i = true) 5210 5212 := fun _ hl hu => checked_in_range verified5210 hl hu
private theorem verified5212 : checkRange 5212 2 = true := rfl
private theorem half5212 : P199PureRanges.Between (fun i => check i = true) 5212 5214 := fun _ hl hu => checked_in_range verified5212 hl hu
private theorem verified5214 : checkRange 5214 2 = true := rfl
private theorem half5214 : P199PureRanges.Between (fun i => check i = true) 5214 5216 := fun _ hl hu => checked_in_range verified5214 hl hu
private theorem verified5216 : checkRange 5216 2 = true := rfl
private theorem half5216 : P199PureRanges.Between (fun i => check i = true) 5216 5218 := fun _ hl hu => checked_in_range verified5216 hl hu
private theorem verified5218 : checkRange 5218 2 = true := rfl
private theorem half5218 : P199PureRanges.Between (fun i => check i = true) 5218 5220 := fun _ hl hu => checked_in_range verified5218 hl hu
private theorem verified5220 : checkRange 5220 2 = true := rfl
private theorem half5220 : P199PureRanges.Between (fun i => check i = true) 5220 5222 := fun _ hl hu => checked_in_range verified5220 hl hu
private theorem verified5222 : checkRange 5222 2 = true := rfl
private theorem half5222 : P199PureRanges.Between (fun i => check i = true) 5222 5224 := fun _ hl hu => checked_in_range verified5222 hl hu
private theorem verified5224 : checkRange 5224 2 = true := rfl
private theorem half5224 : P199PureRanges.Between (fun i => check i = true) 5224 5226 := fun _ hl hu => checked_in_range verified5224 hl hu
private theorem verified5226 : checkRange 5226 2 = true := rfl
private theorem half5226 : P199PureRanges.Between (fun i => check i = true) 5226 5228 := fun _ hl hu => checked_in_range verified5226 hl hu
private theorem verified5228 : checkRange 5228 2 = true := rfl
private theorem half5228 : P199PureRanges.Between (fun i => check i = true) 5228 5230 := fun _ hl hu => checked_in_range verified5228 hl hu
private theorem verified5230 : checkRange 5230 2 = true := rfl
private theorem half5230 : P199PureRanges.Between (fun i => check i = true) 5230 5232 := fun _ hl hu => checked_in_range verified5230 hl hu
theorem block5184 : P199PureRanges.Between (fun i => check i = true) 5184 5232 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half5184 (P199PureRanges.join half5186 half5188)) (P199PureRanges.join half5190 (P199PureRanges.join half5192 half5194))) (P199PureRanges.join (P199PureRanges.join half5196 (P199PureRanges.join half5198 half5200)) (P199PureRanges.join half5202 (P199PureRanges.join half5204 half5206)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half5208 (P199PureRanges.join half5210 half5212)) (P199PureRanges.join half5214 (P199PureRanges.join half5216 half5218))) (P199PureRanges.join (P199PureRanges.join half5220 (P199PureRanges.join half5222 half5224)) (P199PureRanges.join half5226 (P199PureRanges.join half5228 half5230)))))
end P199.FiniteCarry.Pure
