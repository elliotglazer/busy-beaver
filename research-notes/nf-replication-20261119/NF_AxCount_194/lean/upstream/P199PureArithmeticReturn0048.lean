module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified48 : checkRange 48 4 = true := rfl
private theorem half48 : P199PureRanges.Between (fun i => check i = true) 48 52 := fun _ hl hu => checked_in_range verified48 hl hu
private theorem verified52 : checkRange 52 4 = true := rfl
private theorem half52 : P199PureRanges.Between (fun i => check i = true) 52 56 := fun _ hl hu => checked_in_range verified52 hl hu
private theorem verified56 : checkRange 56 4 = true := rfl
private theorem half56 : P199PureRanges.Between (fun i => check i = true) 56 60 := fun _ hl hu => checked_in_range verified56 hl hu
private theorem verified60 : checkRange 60 4 = true := rfl
private theorem half60 : P199PureRanges.Between (fun i => check i = true) 60 64 := fun _ hl hu => checked_in_range verified60 hl hu
private theorem verified64 : checkRange 64 4 = true := rfl
private theorem half64 : P199PureRanges.Between (fun i => check i = true) 64 68 := fun _ hl hu => checked_in_range verified64 hl hu
private theorem verified68 : checkRange 68 4 = true := rfl
private theorem half68 : P199PureRanges.Between (fun i => check i = true) 68 72 := fun _ hl hu => checked_in_range verified68 hl hu
private theorem verified72 : checkRange 72 4 = true := rfl
private theorem half72 : P199PureRanges.Between (fun i => check i = true) 72 76 := fun _ hl hu => checked_in_range verified72 hl hu
private theorem verified76 : checkRange 76 4 = true := rfl
private theorem half76 : P199PureRanges.Between (fun i => check i = true) 76 80 := fun _ hl hu => checked_in_range verified76 hl hu
private theorem verified80 : checkRange 80 4 = true := rfl
private theorem half80 : P199PureRanges.Between (fun i => check i = true) 80 84 := fun _ hl hu => checked_in_range verified80 hl hu
private theorem verified84 : checkRange 84 4 = true := rfl
private theorem half84 : P199PureRanges.Between (fun i => check i = true) 84 88 := fun _ hl hu => checked_in_range verified84 hl hu
private theorem verified88 : checkRange 88 4 = true := rfl
private theorem half88 : P199PureRanges.Between (fun i => check i = true) 88 92 := fun _ hl hu => checked_in_range verified88 hl hu
private theorem verified92 : checkRange 92 4 = true := rfl
private theorem half92 : P199PureRanges.Between (fun i => check i = true) 92 96 := fun _ hl hu => checked_in_range verified92 hl hu
theorem block48 : P199PureRanges.Between (fun i => check i = true) 48 96 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half48 (P199PureRanges.join half52 half56)) (P199PureRanges.join half60 (P199PureRanges.join half64 half68))) (P199PureRanges.join (P199PureRanges.join half72 (P199PureRanges.join half76 half80)) (P199PureRanges.join half84 (P199PureRanges.join half88 half92))))
end P199.ArithmeticReturn.Pure
