module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified5280 : checkRange 5280 2 = true := rfl
private theorem half5280 : P199PureRanges.Between (fun i => check i = true) 5280 5282 := fun _ hl hu => checked_in_range verified5280 hl hu
private theorem verified5282 : checkRange 5282 2 = true := rfl
private theorem half5282 : P199PureRanges.Between (fun i => check i = true) 5282 5284 := fun _ hl hu => checked_in_range verified5282 hl hu
private theorem verified5284 : checkRange 5284 2 = true := rfl
private theorem half5284 : P199PureRanges.Between (fun i => check i = true) 5284 5286 := fun _ hl hu => checked_in_range verified5284 hl hu
private theorem verified5286 : checkRange 5286 2 = true := rfl
private theorem half5286 : P199PureRanges.Between (fun i => check i = true) 5286 5288 := fun _ hl hu => checked_in_range verified5286 hl hu
private theorem verified5288 : checkRange 5288 2 = true := rfl
private theorem half5288 : P199PureRanges.Between (fun i => check i = true) 5288 5290 := fun _ hl hu => checked_in_range verified5288 hl hu
private theorem verified5290 : checkRange 5290 2 = true := rfl
private theorem half5290 : P199PureRanges.Between (fun i => check i = true) 5290 5292 := fun _ hl hu => checked_in_range verified5290 hl hu
private theorem verified5292 : checkRange 5292 2 = true := rfl
private theorem half5292 : P199PureRanges.Between (fun i => check i = true) 5292 5294 := fun _ hl hu => checked_in_range verified5292 hl hu
private theorem verified5294 : checkRange 5294 2 = true := rfl
private theorem half5294 : P199PureRanges.Between (fun i => check i = true) 5294 5296 := fun _ hl hu => checked_in_range verified5294 hl hu
private theorem verified5296 : checkRange 5296 2 = true := rfl
private theorem half5296 : P199PureRanges.Between (fun i => check i = true) 5296 5298 := fun _ hl hu => checked_in_range verified5296 hl hu
private theorem verified5298 : checkRange 5298 2 = true := rfl
private theorem half5298 : P199PureRanges.Between (fun i => check i = true) 5298 5300 := fun _ hl hu => checked_in_range verified5298 hl hu
private theorem verified5300 : checkRange 5300 2 = true := rfl
private theorem half5300 : P199PureRanges.Between (fun i => check i = true) 5300 5302 := fun _ hl hu => checked_in_range verified5300 hl hu
private theorem verified5302 : checkRange 5302 2 = true := rfl
private theorem half5302 : P199PureRanges.Between (fun i => check i = true) 5302 5304 := fun _ hl hu => checked_in_range verified5302 hl hu
private theorem verified5304 : checkRange 5304 2 = true := rfl
private theorem half5304 : P199PureRanges.Between (fun i => check i = true) 5304 5306 := fun _ hl hu => checked_in_range verified5304 hl hu
private theorem verified5306 : checkRange 5306 2 = true := rfl
private theorem half5306 : P199PureRanges.Between (fun i => check i = true) 5306 5308 := fun _ hl hu => checked_in_range verified5306 hl hu
private theorem verified5308 : checkRange 5308 2 = true := rfl
private theorem half5308 : P199PureRanges.Between (fun i => check i = true) 5308 5310 := fun _ hl hu => checked_in_range verified5308 hl hu
private theorem verified5310 : checkRange 5310 2 = true := rfl
private theorem half5310 : P199PureRanges.Between (fun i => check i = true) 5310 5312 := fun _ hl hu => checked_in_range verified5310 hl hu
private theorem verified5312 : checkRange 5312 2 = true := rfl
private theorem half5312 : P199PureRanges.Between (fun i => check i = true) 5312 5314 := fun _ hl hu => checked_in_range verified5312 hl hu
private theorem verified5314 : checkRange 5314 2 = true := rfl
private theorem half5314 : P199PureRanges.Between (fun i => check i = true) 5314 5316 := fun _ hl hu => checked_in_range verified5314 hl hu
private theorem verified5316 : checkRange 5316 2 = true := rfl
private theorem half5316 : P199PureRanges.Between (fun i => check i = true) 5316 5318 := fun _ hl hu => checked_in_range verified5316 hl hu
private theorem verified5318 : checkRange 5318 2 = true := rfl
private theorem half5318 : P199PureRanges.Between (fun i => check i = true) 5318 5320 := fun _ hl hu => checked_in_range verified5318 hl hu
private theorem verified5320 : checkRange 5320 2 = true := rfl
private theorem half5320 : P199PureRanges.Between (fun i => check i = true) 5320 5322 := fun _ hl hu => checked_in_range verified5320 hl hu
private theorem verified5322 : checkRange 5322 2 = true := rfl
private theorem half5322 : P199PureRanges.Between (fun i => check i = true) 5322 5324 := fun _ hl hu => checked_in_range verified5322 hl hu
private theorem verified5324 : checkRange 5324 2 = true := rfl
private theorem half5324 : P199PureRanges.Between (fun i => check i = true) 5324 5326 := fun _ hl hu => checked_in_range verified5324 hl hu
private theorem verified5326 : checkRange 5326 2 = true := rfl
private theorem half5326 : P199PureRanges.Between (fun i => check i = true) 5326 5328 := fun _ hl hu => checked_in_range verified5326 hl hu
theorem block5280 : P199PureRanges.Between (fun i => check i = true) 5280 5328 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half5280 (P199PureRanges.join half5282 half5284)) (P199PureRanges.join half5286 (P199PureRanges.join half5288 half5290))) (P199PureRanges.join (P199PureRanges.join half5292 (P199PureRanges.join half5294 half5296)) (P199PureRanges.join half5298 (P199PureRanges.join half5300 half5302)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half5304 (P199PureRanges.join half5306 half5308)) (P199PureRanges.join half5310 (P199PureRanges.join half5312 half5314))) (P199PureRanges.join (P199PureRanges.join half5316 (P199PureRanges.join half5318 half5320)) (P199PureRanges.join half5322 (P199PureRanges.join half5324 half5326)))))
end P199.FiniteCarry.Pure
