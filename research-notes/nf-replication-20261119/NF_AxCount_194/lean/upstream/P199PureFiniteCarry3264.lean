module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified3264 : checkRange 3264 2 = true := rfl
private theorem half3264 : P199PureRanges.Between (fun i => check i = true) 3264 3266 := fun _ hl hu => checked_in_range verified3264 hl hu
private theorem verified3266 : checkRange 3266 2 = true := rfl
private theorem half3266 : P199PureRanges.Between (fun i => check i = true) 3266 3268 := fun _ hl hu => checked_in_range verified3266 hl hu
private theorem verified3268 : checkRange 3268 2 = true := rfl
private theorem half3268 : P199PureRanges.Between (fun i => check i = true) 3268 3270 := fun _ hl hu => checked_in_range verified3268 hl hu
private theorem verified3270 : checkRange 3270 2 = true := rfl
private theorem half3270 : P199PureRanges.Between (fun i => check i = true) 3270 3272 := fun _ hl hu => checked_in_range verified3270 hl hu
private theorem verified3272 : checkRange 3272 2 = true := rfl
private theorem half3272 : P199PureRanges.Between (fun i => check i = true) 3272 3274 := fun _ hl hu => checked_in_range verified3272 hl hu
private theorem verified3274 : checkRange 3274 2 = true := rfl
private theorem half3274 : P199PureRanges.Between (fun i => check i = true) 3274 3276 := fun _ hl hu => checked_in_range verified3274 hl hu
private theorem verified3276 : checkRange 3276 2 = true := rfl
private theorem half3276 : P199PureRanges.Between (fun i => check i = true) 3276 3278 := fun _ hl hu => checked_in_range verified3276 hl hu
private theorem verified3278 : checkRange 3278 2 = true := rfl
private theorem half3278 : P199PureRanges.Between (fun i => check i = true) 3278 3280 := fun _ hl hu => checked_in_range verified3278 hl hu
private theorem verified3280 : checkRange 3280 2 = true := rfl
private theorem half3280 : P199PureRanges.Between (fun i => check i = true) 3280 3282 := fun _ hl hu => checked_in_range verified3280 hl hu
private theorem verified3282 : checkRange 3282 2 = true := rfl
private theorem half3282 : P199PureRanges.Between (fun i => check i = true) 3282 3284 := fun _ hl hu => checked_in_range verified3282 hl hu
private theorem verified3284 : checkRange 3284 2 = true := rfl
private theorem half3284 : P199PureRanges.Between (fun i => check i = true) 3284 3286 := fun _ hl hu => checked_in_range verified3284 hl hu
private theorem verified3286 : checkRange 3286 2 = true := rfl
private theorem half3286 : P199PureRanges.Between (fun i => check i = true) 3286 3288 := fun _ hl hu => checked_in_range verified3286 hl hu
private theorem verified3288 : checkRange 3288 2 = true := rfl
private theorem half3288 : P199PureRanges.Between (fun i => check i = true) 3288 3290 := fun _ hl hu => checked_in_range verified3288 hl hu
private theorem verified3290 : checkRange 3290 2 = true := rfl
private theorem half3290 : P199PureRanges.Between (fun i => check i = true) 3290 3292 := fun _ hl hu => checked_in_range verified3290 hl hu
private theorem verified3292 : checkRange 3292 2 = true := rfl
private theorem half3292 : P199PureRanges.Between (fun i => check i = true) 3292 3294 := fun _ hl hu => checked_in_range verified3292 hl hu
private theorem verified3294 : checkRange 3294 2 = true := rfl
private theorem half3294 : P199PureRanges.Between (fun i => check i = true) 3294 3296 := fun _ hl hu => checked_in_range verified3294 hl hu
private theorem verified3296 : checkRange 3296 2 = true := rfl
private theorem half3296 : P199PureRanges.Between (fun i => check i = true) 3296 3298 := fun _ hl hu => checked_in_range verified3296 hl hu
private theorem verified3298 : checkRange 3298 2 = true := rfl
private theorem half3298 : P199PureRanges.Between (fun i => check i = true) 3298 3300 := fun _ hl hu => checked_in_range verified3298 hl hu
private theorem verified3300 : checkRange 3300 2 = true := rfl
private theorem half3300 : P199PureRanges.Between (fun i => check i = true) 3300 3302 := fun _ hl hu => checked_in_range verified3300 hl hu
private theorem verified3302 : checkRange 3302 2 = true := rfl
private theorem half3302 : P199PureRanges.Between (fun i => check i = true) 3302 3304 := fun _ hl hu => checked_in_range verified3302 hl hu
private theorem verified3304 : checkRange 3304 2 = true := rfl
private theorem half3304 : P199PureRanges.Between (fun i => check i = true) 3304 3306 := fun _ hl hu => checked_in_range verified3304 hl hu
private theorem verified3306 : checkRange 3306 2 = true := rfl
private theorem half3306 : P199PureRanges.Between (fun i => check i = true) 3306 3308 := fun _ hl hu => checked_in_range verified3306 hl hu
private theorem verified3308 : checkRange 3308 2 = true := rfl
private theorem half3308 : P199PureRanges.Between (fun i => check i = true) 3308 3310 := fun _ hl hu => checked_in_range verified3308 hl hu
private theorem verified3310 : checkRange 3310 2 = true := rfl
private theorem half3310 : P199PureRanges.Between (fun i => check i = true) 3310 3312 := fun _ hl hu => checked_in_range verified3310 hl hu
theorem block3264 : P199PureRanges.Between (fun i => check i = true) 3264 3312 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half3264 (P199PureRanges.join half3266 half3268)) (P199PureRanges.join half3270 (P199PureRanges.join half3272 half3274))) (P199PureRanges.join (P199PureRanges.join half3276 (P199PureRanges.join half3278 half3280)) (P199PureRanges.join half3282 (P199PureRanges.join half3284 half3286)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half3288 (P199PureRanges.join half3290 half3292)) (P199PureRanges.join half3294 (P199PureRanges.join half3296 half3298))) (P199PureRanges.join (P199PureRanges.join half3300 (P199PureRanges.join half3302 half3304)) (P199PureRanges.join half3306 (P199PureRanges.join half3308 half3310)))))
end P199.FiniteCarry.Pure
