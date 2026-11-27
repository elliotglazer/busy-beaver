module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified48 : checkRange 48 2 = true := rfl
private theorem half48 : P199PureRanges.Between (fun i => check i = true) 48 50 := fun _ hl hu => checked_in_range verified48 hl hu
private theorem verified50 : checkRange 50 2 = true := rfl
private theorem half50 : P199PureRanges.Between (fun i => check i = true) 50 52 := fun _ hl hu => checked_in_range verified50 hl hu
private theorem verified52 : checkRange 52 2 = true := rfl
private theorem half52 : P199PureRanges.Between (fun i => check i = true) 52 54 := fun _ hl hu => checked_in_range verified52 hl hu
private theorem verified54 : checkRange 54 2 = true := rfl
private theorem half54 : P199PureRanges.Between (fun i => check i = true) 54 56 := fun _ hl hu => checked_in_range verified54 hl hu
private theorem verified56 : checkRange 56 2 = true := rfl
private theorem half56 : P199PureRanges.Between (fun i => check i = true) 56 58 := fun _ hl hu => checked_in_range verified56 hl hu
private theorem verified58 : checkRange 58 2 = true := rfl
private theorem half58 : P199PureRanges.Between (fun i => check i = true) 58 60 := fun _ hl hu => checked_in_range verified58 hl hu
private theorem verified60 : checkRange 60 2 = true := rfl
private theorem half60 : P199PureRanges.Between (fun i => check i = true) 60 62 := fun _ hl hu => checked_in_range verified60 hl hu
private theorem verified62 : checkRange 62 2 = true := rfl
private theorem half62 : P199PureRanges.Between (fun i => check i = true) 62 64 := fun _ hl hu => checked_in_range verified62 hl hu
private theorem verified64 : checkRange 64 2 = true := rfl
private theorem half64 : P199PureRanges.Between (fun i => check i = true) 64 66 := fun _ hl hu => checked_in_range verified64 hl hu
private theorem verified66 : checkRange 66 2 = true := rfl
private theorem half66 : P199PureRanges.Between (fun i => check i = true) 66 68 := fun _ hl hu => checked_in_range verified66 hl hu
private theorem verified68 : checkRange 68 2 = true := rfl
private theorem half68 : P199PureRanges.Between (fun i => check i = true) 68 70 := fun _ hl hu => checked_in_range verified68 hl hu
private theorem verified70 : checkRange 70 2 = true := rfl
private theorem half70 : P199PureRanges.Between (fun i => check i = true) 70 72 := fun _ hl hu => checked_in_range verified70 hl hu
private theorem verified72 : checkRange 72 2 = true := rfl
private theorem half72 : P199PureRanges.Between (fun i => check i = true) 72 74 := fun _ hl hu => checked_in_range verified72 hl hu
private theorem verified74 : checkRange 74 2 = true := rfl
private theorem half74 : P199PureRanges.Between (fun i => check i = true) 74 76 := fun _ hl hu => checked_in_range verified74 hl hu
private theorem verified76 : checkRange 76 2 = true := rfl
private theorem half76 : P199PureRanges.Between (fun i => check i = true) 76 78 := fun _ hl hu => checked_in_range verified76 hl hu
private theorem verified78 : checkRange 78 2 = true := rfl
private theorem half78 : P199PureRanges.Between (fun i => check i = true) 78 80 := fun _ hl hu => checked_in_range verified78 hl hu
private theorem verified80 : checkRange 80 2 = true := rfl
private theorem half80 : P199PureRanges.Between (fun i => check i = true) 80 82 := fun _ hl hu => checked_in_range verified80 hl hu
private theorem verified82 : checkRange 82 2 = true := rfl
private theorem half82 : P199PureRanges.Between (fun i => check i = true) 82 84 := fun _ hl hu => checked_in_range verified82 hl hu
private theorem verified84 : checkRange 84 2 = true := rfl
private theorem half84 : P199PureRanges.Between (fun i => check i = true) 84 86 := fun _ hl hu => checked_in_range verified84 hl hu
private theorem verified86 : checkRange 86 2 = true := rfl
private theorem half86 : P199PureRanges.Between (fun i => check i = true) 86 88 := fun _ hl hu => checked_in_range verified86 hl hu
private theorem verified88 : checkRange 88 2 = true := rfl
private theorem half88 : P199PureRanges.Between (fun i => check i = true) 88 90 := fun _ hl hu => checked_in_range verified88 hl hu
private theorem verified90 : checkRange 90 2 = true := rfl
private theorem half90 : P199PureRanges.Between (fun i => check i = true) 90 92 := fun _ hl hu => checked_in_range verified90 hl hu
private theorem verified92 : checkRange 92 2 = true := rfl
private theorem half92 : P199PureRanges.Between (fun i => check i = true) 92 94 := fun _ hl hu => checked_in_range verified92 hl hu
private theorem verified94 : checkRange 94 2 = true := rfl
private theorem half94 : P199PureRanges.Between (fun i => check i = true) 94 96 := fun _ hl hu => checked_in_range verified94 hl hu
theorem block48 : P199PureRanges.Between (fun i => check i = true) 48 96 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half48 (P199PureRanges.join half50 half52)) (P199PureRanges.join half54 (P199PureRanges.join half56 half58))) (P199PureRanges.join (P199PureRanges.join half60 (P199PureRanges.join half62 half64)) (P199PureRanges.join half66 (P199PureRanges.join half68 half70)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half72 (P199PureRanges.join half74 half76)) (P199PureRanges.join half78 (P199PureRanges.join half80 half82))) (P199PureRanges.join (P199PureRanges.join half84 (P199PureRanges.join half86 half88)) (P199PureRanges.join half90 (P199PureRanges.join half92 half94)))))
end P199.FiniteCarry.Pure
