module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified5232 : checkRange 5232 2 = true := rfl
private theorem half5232 : P199PureRanges.Between (fun i => check i = true) 5232 5234 := fun _ hl hu => checked_in_range verified5232 hl hu
private theorem verified5234 : checkRange 5234 2 = true := rfl
private theorem half5234 : P199PureRanges.Between (fun i => check i = true) 5234 5236 := fun _ hl hu => checked_in_range verified5234 hl hu
private theorem verified5236 : checkRange 5236 2 = true := rfl
private theorem half5236 : P199PureRanges.Between (fun i => check i = true) 5236 5238 := fun _ hl hu => checked_in_range verified5236 hl hu
private theorem verified5238 : checkRange 5238 2 = true := rfl
private theorem half5238 : P199PureRanges.Between (fun i => check i = true) 5238 5240 := fun _ hl hu => checked_in_range verified5238 hl hu
private theorem verified5240 : checkRange 5240 2 = true := rfl
private theorem half5240 : P199PureRanges.Between (fun i => check i = true) 5240 5242 := fun _ hl hu => checked_in_range verified5240 hl hu
private theorem verified5242 : checkRange 5242 2 = true := rfl
private theorem half5242 : P199PureRanges.Between (fun i => check i = true) 5242 5244 := fun _ hl hu => checked_in_range verified5242 hl hu
private theorem verified5244 : checkRange 5244 2 = true := rfl
private theorem half5244 : P199PureRanges.Between (fun i => check i = true) 5244 5246 := fun _ hl hu => checked_in_range verified5244 hl hu
private theorem verified5246 : checkRange 5246 2 = true := rfl
private theorem half5246 : P199PureRanges.Between (fun i => check i = true) 5246 5248 := fun _ hl hu => checked_in_range verified5246 hl hu
private theorem verified5248 : checkRange 5248 2 = true := rfl
private theorem half5248 : P199PureRanges.Between (fun i => check i = true) 5248 5250 := fun _ hl hu => checked_in_range verified5248 hl hu
private theorem verified5250 : checkRange 5250 2 = true := rfl
private theorem half5250 : P199PureRanges.Between (fun i => check i = true) 5250 5252 := fun _ hl hu => checked_in_range verified5250 hl hu
private theorem verified5252 : checkRange 5252 2 = true := rfl
private theorem half5252 : P199PureRanges.Between (fun i => check i = true) 5252 5254 := fun _ hl hu => checked_in_range verified5252 hl hu
private theorem verified5254 : checkRange 5254 2 = true := rfl
private theorem half5254 : P199PureRanges.Between (fun i => check i = true) 5254 5256 := fun _ hl hu => checked_in_range verified5254 hl hu
private theorem verified5256 : checkRange 5256 2 = true := rfl
private theorem half5256 : P199PureRanges.Between (fun i => check i = true) 5256 5258 := fun _ hl hu => checked_in_range verified5256 hl hu
private theorem verified5258 : checkRange 5258 2 = true := rfl
private theorem half5258 : P199PureRanges.Between (fun i => check i = true) 5258 5260 := fun _ hl hu => checked_in_range verified5258 hl hu
private theorem verified5260 : checkRange 5260 2 = true := rfl
private theorem half5260 : P199PureRanges.Between (fun i => check i = true) 5260 5262 := fun _ hl hu => checked_in_range verified5260 hl hu
private theorem verified5262 : checkRange 5262 2 = true := rfl
private theorem half5262 : P199PureRanges.Between (fun i => check i = true) 5262 5264 := fun _ hl hu => checked_in_range verified5262 hl hu
private theorem verified5264 : checkRange 5264 2 = true := rfl
private theorem half5264 : P199PureRanges.Between (fun i => check i = true) 5264 5266 := fun _ hl hu => checked_in_range verified5264 hl hu
private theorem verified5266 : checkRange 5266 2 = true := rfl
private theorem half5266 : P199PureRanges.Between (fun i => check i = true) 5266 5268 := fun _ hl hu => checked_in_range verified5266 hl hu
private theorem verified5268 : checkRange 5268 2 = true := rfl
private theorem half5268 : P199PureRanges.Between (fun i => check i = true) 5268 5270 := fun _ hl hu => checked_in_range verified5268 hl hu
private theorem verified5270 : checkRange 5270 2 = true := rfl
private theorem half5270 : P199PureRanges.Between (fun i => check i = true) 5270 5272 := fun _ hl hu => checked_in_range verified5270 hl hu
private theorem verified5272 : checkRange 5272 2 = true := rfl
private theorem half5272 : P199PureRanges.Between (fun i => check i = true) 5272 5274 := fun _ hl hu => checked_in_range verified5272 hl hu
private theorem verified5274 : checkRange 5274 2 = true := rfl
private theorem half5274 : P199PureRanges.Between (fun i => check i = true) 5274 5276 := fun _ hl hu => checked_in_range verified5274 hl hu
private theorem verified5276 : checkRange 5276 2 = true := rfl
private theorem half5276 : P199PureRanges.Between (fun i => check i = true) 5276 5278 := fun _ hl hu => checked_in_range verified5276 hl hu
private theorem verified5278 : checkRange 5278 2 = true := rfl
private theorem half5278 : P199PureRanges.Between (fun i => check i = true) 5278 5280 := fun _ hl hu => checked_in_range verified5278 hl hu
theorem block5232 : P199PureRanges.Between (fun i => check i = true) 5232 5280 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half5232 (P199PureRanges.join half5234 half5236)) (P199PureRanges.join half5238 (P199PureRanges.join half5240 half5242))) (P199PureRanges.join (P199PureRanges.join half5244 (P199PureRanges.join half5246 half5248)) (P199PureRanges.join half5250 (P199PureRanges.join half5252 half5254)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half5256 (P199PureRanges.join half5258 half5260)) (P199PureRanges.join half5262 (P199PureRanges.join half5264 half5266))) (P199PureRanges.join (P199PureRanges.join half5268 (P199PureRanges.join half5270 half5272)) (P199PureRanges.join half5274 (P199PureRanges.join half5276 half5278)))))
end P199.FiniteCarry.Pure
