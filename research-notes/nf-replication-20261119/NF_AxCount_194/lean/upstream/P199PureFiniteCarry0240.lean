module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified240 : checkRange 240 2 = true := rfl
private theorem half240 : P199PureRanges.Between (fun i => check i = true) 240 242 := fun _ hl hu => checked_in_range verified240 hl hu
private theorem verified242 : checkRange 242 2 = true := rfl
private theorem half242 : P199PureRanges.Between (fun i => check i = true) 242 244 := fun _ hl hu => checked_in_range verified242 hl hu
private theorem verified244 : checkRange 244 2 = true := rfl
private theorem half244 : P199PureRanges.Between (fun i => check i = true) 244 246 := fun _ hl hu => checked_in_range verified244 hl hu
private theorem verified246 : checkRange 246 2 = true := rfl
private theorem half246 : P199PureRanges.Between (fun i => check i = true) 246 248 := fun _ hl hu => checked_in_range verified246 hl hu
private theorem verified248 : checkRange 248 2 = true := rfl
private theorem half248 : P199PureRanges.Between (fun i => check i = true) 248 250 := fun _ hl hu => checked_in_range verified248 hl hu
private theorem verified250 : checkRange 250 2 = true := rfl
private theorem half250 : P199PureRanges.Between (fun i => check i = true) 250 252 := fun _ hl hu => checked_in_range verified250 hl hu
private theorem verified252 : checkRange 252 2 = true := rfl
private theorem half252 : P199PureRanges.Between (fun i => check i = true) 252 254 := fun _ hl hu => checked_in_range verified252 hl hu
private theorem verified254 : checkRange 254 2 = true := rfl
private theorem half254 : P199PureRanges.Between (fun i => check i = true) 254 256 := fun _ hl hu => checked_in_range verified254 hl hu
private theorem verified256 : checkRange 256 2 = true := rfl
private theorem half256 : P199PureRanges.Between (fun i => check i = true) 256 258 := fun _ hl hu => checked_in_range verified256 hl hu
private theorem verified258 : checkRange 258 2 = true := rfl
private theorem half258 : P199PureRanges.Between (fun i => check i = true) 258 260 := fun _ hl hu => checked_in_range verified258 hl hu
private theorem verified260 : checkRange 260 2 = true := rfl
private theorem half260 : P199PureRanges.Between (fun i => check i = true) 260 262 := fun _ hl hu => checked_in_range verified260 hl hu
private theorem verified262 : checkRange 262 2 = true := rfl
private theorem half262 : P199PureRanges.Between (fun i => check i = true) 262 264 := fun _ hl hu => checked_in_range verified262 hl hu
private theorem verified264 : checkRange 264 2 = true := rfl
private theorem half264 : P199PureRanges.Between (fun i => check i = true) 264 266 := fun _ hl hu => checked_in_range verified264 hl hu
private theorem verified266 : checkRange 266 2 = true := rfl
private theorem half266 : P199PureRanges.Between (fun i => check i = true) 266 268 := fun _ hl hu => checked_in_range verified266 hl hu
private theorem verified268 : checkRange 268 2 = true := rfl
private theorem half268 : P199PureRanges.Between (fun i => check i = true) 268 270 := fun _ hl hu => checked_in_range verified268 hl hu
private theorem verified270 : checkRange 270 2 = true := rfl
private theorem half270 : P199PureRanges.Between (fun i => check i = true) 270 272 := fun _ hl hu => checked_in_range verified270 hl hu
private theorem verified272 : checkRange 272 2 = true := rfl
private theorem half272 : P199PureRanges.Between (fun i => check i = true) 272 274 := fun _ hl hu => checked_in_range verified272 hl hu
private theorem verified274 : checkRange 274 2 = true := rfl
private theorem half274 : P199PureRanges.Between (fun i => check i = true) 274 276 := fun _ hl hu => checked_in_range verified274 hl hu
private theorem verified276 : checkRange 276 2 = true := rfl
private theorem half276 : P199PureRanges.Between (fun i => check i = true) 276 278 := fun _ hl hu => checked_in_range verified276 hl hu
private theorem verified278 : checkRange 278 2 = true := rfl
private theorem half278 : P199PureRanges.Between (fun i => check i = true) 278 280 := fun _ hl hu => checked_in_range verified278 hl hu
private theorem verified280 : checkRange 280 2 = true := rfl
private theorem half280 : P199PureRanges.Between (fun i => check i = true) 280 282 := fun _ hl hu => checked_in_range verified280 hl hu
private theorem verified282 : checkRange 282 2 = true := rfl
private theorem half282 : P199PureRanges.Between (fun i => check i = true) 282 284 := fun _ hl hu => checked_in_range verified282 hl hu
private theorem verified284 : checkRange 284 2 = true := rfl
private theorem half284 : P199PureRanges.Between (fun i => check i = true) 284 286 := fun _ hl hu => checked_in_range verified284 hl hu
private theorem verified286 : checkRange 286 2 = true := rfl
private theorem half286 : P199PureRanges.Between (fun i => check i = true) 286 288 := fun _ hl hu => checked_in_range verified286 hl hu
theorem block240 : P199PureRanges.Between (fun i => check i = true) 240 288 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half240 (P199PureRanges.join half242 half244)) (P199PureRanges.join half246 (P199PureRanges.join half248 half250))) (P199PureRanges.join (P199PureRanges.join half252 (P199PureRanges.join half254 half256)) (P199PureRanges.join half258 (P199PureRanges.join half260 half262)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half264 (P199PureRanges.join half266 half268)) (P199PureRanges.join half270 (P199PureRanges.join half272 half274))) (P199PureRanges.join (P199PureRanges.join half276 (P199PureRanges.join half278 half280)) (P199PureRanges.join half282 (P199PureRanges.join half284 half286)))))
end P199.FiniteCarry.Pure
