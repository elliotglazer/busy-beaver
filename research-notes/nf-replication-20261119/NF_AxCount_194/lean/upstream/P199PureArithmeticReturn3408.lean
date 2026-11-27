module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified3408 : checkRange 3408 4 = true := rfl
private theorem half3408 : P199PureRanges.Between (fun i => check i = true) 3408 3412 := fun _ hl hu => checked_in_range verified3408 hl hu
private theorem verified3412 : checkRange 3412 4 = true := rfl
private theorem half3412 : P199PureRanges.Between (fun i => check i = true) 3412 3416 := fun _ hl hu => checked_in_range verified3412 hl hu
private theorem verified3416 : checkRange 3416 4 = true := rfl
private theorem half3416 : P199PureRanges.Between (fun i => check i = true) 3416 3420 := fun _ hl hu => checked_in_range verified3416 hl hu
private theorem verified3420 : checkRange 3420 4 = true := rfl
private theorem half3420 : P199PureRanges.Between (fun i => check i = true) 3420 3424 := fun _ hl hu => checked_in_range verified3420 hl hu
private theorem verified3424 : checkRange 3424 4 = true := rfl
private theorem half3424 : P199PureRanges.Between (fun i => check i = true) 3424 3428 := fun _ hl hu => checked_in_range verified3424 hl hu
private theorem verified3428 : checkRange 3428 4 = true := rfl
private theorem half3428 : P199PureRanges.Between (fun i => check i = true) 3428 3432 := fun _ hl hu => checked_in_range verified3428 hl hu
private theorem verified3432 : checkRange 3432 4 = true := rfl
private theorem half3432 : P199PureRanges.Between (fun i => check i = true) 3432 3436 := fun _ hl hu => checked_in_range verified3432 hl hu
private theorem verified3436 : checkRange 3436 4 = true := rfl
private theorem half3436 : P199PureRanges.Between (fun i => check i = true) 3436 3440 := fun _ hl hu => checked_in_range verified3436 hl hu
private theorem verified3440 : checkRange 3440 4 = true := rfl
private theorem half3440 : P199PureRanges.Between (fun i => check i = true) 3440 3444 := fun _ hl hu => checked_in_range verified3440 hl hu
private theorem verified3444 : checkRange 3444 2 = true := rfl
private theorem half3444 : P199PureRanges.Between (fun i => check i = true) 3444 3446 := fun _ hl hu => checked_in_range verified3444 hl hu
theorem block3408 : P199PureRanges.Between (fun i => check i = true) 3408 3446 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half3408 half3412) (P199PureRanges.join half3416 (P199PureRanges.join half3420 half3424))) (P199PureRanges.join (P199PureRanges.join half3428 half3432) (P199PureRanges.join half3436 (P199PureRanges.join half3440 half3444))))
end P199.ArithmeticReturn.Pure
