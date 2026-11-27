module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified0 : checkRange 0 2 = true := rfl
private theorem half0 : P199PureRanges.Between (fun i => check i = true) 0 2 := fun _ hl hu => checked_in_range verified0 hl hu
private theorem verified2 : checkRange 2 2 = true := rfl
private theorem half2 : P199PureRanges.Between (fun i => check i = true) 2 4 := fun _ hl hu => checked_in_range verified2 hl hu
private theorem verified4 : checkRange 4 2 = true := rfl
private theorem half4 : P199PureRanges.Between (fun i => check i = true) 4 6 := fun _ hl hu => checked_in_range verified4 hl hu
private theorem verified6 : checkRange 6 2 = true := rfl
private theorem half6 : P199PureRanges.Between (fun i => check i = true) 6 8 := fun _ hl hu => checked_in_range verified6 hl hu
private theorem verified8 : checkRange 8 2 = true := rfl
private theorem half8 : P199PureRanges.Between (fun i => check i = true) 8 10 := fun _ hl hu => checked_in_range verified8 hl hu
private theorem verified10 : checkRange 10 2 = true := rfl
private theorem half10 : P199PureRanges.Between (fun i => check i = true) 10 12 := fun _ hl hu => checked_in_range verified10 hl hu
private theorem verified12 : checkRange 12 2 = true := rfl
private theorem half12 : P199PureRanges.Between (fun i => check i = true) 12 14 := fun _ hl hu => checked_in_range verified12 hl hu
private theorem verified14 : checkRange 14 2 = true := rfl
private theorem half14 : P199PureRanges.Between (fun i => check i = true) 14 16 := fun _ hl hu => checked_in_range verified14 hl hu
private theorem verified16 : checkRange 16 2 = true := rfl
private theorem half16 : P199PureRanges.Between (fun i => check i = true) 16 18 := fun _ hl hu => checked_in_range verified16 hl hu
private theorem verified18 : checkRange 18 2 = true := rfl
private theorem half18 : P199PureRanges.Between (fun i => check i = true) 18 20 := fun _ hl hu => checked_in_range verified18 hl hu
private theorem verified20 : checkRange 20 2 = true := rfl
private theorem half20 : P199PureRanges.Between (fun i => check i = true) 20 22 := fun _ hl hu => checked_in_range verified20 hl hu
private theorem verified22 : checkRange 22 2 = true := rfl
private theorem half22 : P199PureRanges.Between (fun i => check i = true) 22 24 := fun _ hl hu => checked_in_range verified22 hl hu
private theorem verified24 : checkRange 24 2 = true := rfl
private theorem half24 : P199PureRanges.Between (fun i => check i = true) 24 26 := fun _ hl hu => checked_in_range verified24 hl hu
private theorem verified26 : checkRange 26 2 = true := rfl
private theorem half26 : P199PureRanges.Between (fun i => check i = true) 26 28 := fun _ hl hu => checked_in_range verified26 hl hu
private theorem verified28 : checkRange 28 2 = true := rfl
private theorem half28 : P199PureRanges.Between (fun i => check i = true) 28 30 := fun _ hl hu => checked_in_range verified28 hl hu
private theorem verified30 : checkRange 30 2 = true := rfl
private theorem half30 : P199PureRanges.Between (fun i => check i = true) 30 32 := fun _ hl hu => checked_in_range verified30 hl hu
private theorem verified32 : checkRange 32 2 = true := rfl
private theorem half32 : P199PureRanges.Between (fun i => check i = true) 32 34 := fun _ hl hu => checked_in_range verified32 hl hu
private theorem verified34 : checkRange 34 2 = true := rfl
private theorem half34 : P199PureRanges.Between (fun i => check i = true) 34 36 := fun _ hl hu => checked_in_range verified34 hl hu
private theorem verified36 : checkRange 36 2 = true := rfl
private theorem half36 : P199PureRanges.Between (fun i => check i = true) 36 38 := fun _ hl hu => checked_in_range verified36 hl hu
private theorem verified38 : checkRange 38 2 = true := rfl
private theorem half38 : P199PureRanges.Between (fun i => check i = true) 38 40 := fun _ hl hu => checked_in_range verified38 hl hu
private theorem verified40 : checkRange 40 2 = true := rfl
private theorem half40 : P199PureRanges.Between (fun i => check i = true) 40 42 := fun _ hl hu => checked_in_range verified40 hl hu
private theorem verified42 : checkRange 42 2 = true := rfl
private theorem half42 : P199PureRanges.Between (fun i => check i = true) 42 44 := fun _ hl hu => checked_in_range verified42 hl hu
private theorem verified44 : checkRange 44 2 = true := rfl
private theorem half44 : P199PureRanges.Between (fun i => check i = true) 44 46 := fun _ hl hu => checked_in_range verified44 hl hu
private theorem verified46 : checkRange 46 2 = true := rfl
private theorem half46 : P199PureRanges.Between (fun i => check i = true) 46 48 := fun _ hl hu => checked_in_range verified46 hl hu
theorem block0 : P199PureRanges.Between (fun i => check i = true) 0 48 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half0 (P199PureRanges.join half2 half4)) (P199PureRanges.join half6 (P199PureRanges.join half8 half10))) (P199PureRanges.join (P199PureRanges.join half12 (P199PureRanges.join half14 half16)) (P199PureRanges.join half18 (P199PureRanges.join half20 half22)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half24 (P199PureRanges.join half26 half28)) (P199PureRanges.join half30 (P199PureRanges.join half32 half34))) (P199PureRanges.join (P199PureRanges.join half36 (P199PureRanges.join half38 half40)) (P199PureRanges.join half42 (P199PureRanges.join half44 half46)))))
end P199.FiniteCarry.Pure
