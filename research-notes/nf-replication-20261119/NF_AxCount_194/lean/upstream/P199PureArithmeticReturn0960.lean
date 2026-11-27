module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified960 : checkRange 960 4 = true := rfl
private theorem half960 : P199PureRanges.Between (fun i => check i = true) 960 964 := fun _ hl hu => checked_in_range verified960 hl hu
private theorem verified964 : checkRange 964 4 = true := rfl
private theorem half964 : P199PureRanges.Between (fun i => check i = true) 964 968 := fun _ hl hu => checked_in_range verified964 hl hu
private theorem verified968 : checkRange 968 4 = true := rfl
private theorem half968 : P199PureRanges.Between (fun i => check i = true) 968 972 := fun _ hl hu => checked_in_range verified968 hl hu
private theorem verified972 : checkRange 972 4 = true := rfl
private theorem half972 : P199PureRanges.Between (fun i => check i = true) 972 976 := fun _ hl hu => checked_in_range verified972 hl hu
private theorem verified976 : checkRange 976 4 = true := rfl
private theorem half976 : P199PureRanges.Between (fun i => check i = true) 976 980 := fun _ hl hu => checked_in_range verified976 hl hu
private theorem verified980 : checkRange 980 4 = true := rfl
private theorem half980 : P199PureRanges.Between (fun i => check i = true) 980 984 := fun _ hl hu => checked_in_range verified980 hl hu
private theorem verified984 : checkRange 984 4 = true := rfl
private theorem half984 : P199PureRanges.Between (fun i => check i = true) 984 988 := fun _ hl hu => checked_in_range verified984 hl hu
private theorem verified988 : checkRange 988 4 = true := rfl
private theorem half988 : P199PureRanges.Between (fun i => check i = true) 988 992 := fun _ hl hu => checked_in_range verified988 hl hu
private theorem verified992 : checkRange 992 4 = true := rfl
private theorem half992 : P199PureRanges.Between (fun i => check i = true) 992 996 := fun _ hl hu => checked_in_range verified992 hl hu
private theorem verified996 : checkRange 996 4 = true := rfl
private theorem half996 : P199PureRanges.Between (fun i => check i = true) 996 1000 := fun _ hl hu => checked_in_range verified996 hl hu
private theorem verified1000 : checkRange 1000 4 = true := rfl
private theorem half1000 : P199PureRanges.Between (fun i => check i = true) 1000 1004 := fun _ hl hu => checked_in_range verified1000 hl hu
private theorem verified1004 : checkRange 1004 4 = true := rfl
private theorem half1004 : P199PureRanges.Between (fun i => check i = true) 1004 1008 := fun _ hl hu => checked_in_range verified1004 hl hu
theorem block960 : P199PureRanges.Between (fun i => check i = true) 960 1008 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half960 (P199PureRanges.join half964 half968)) (P199PureRanges.join half972 (P199PureRanges.join half976 half980))) (P199PureRanges.join (P199PureRanges.join half984 (P199PureRanges.join half988 half992)) (P199PureRanges.join half996 (P199PureRanges.join half1000 half1004))))
end P199.ArithmeticReturn.Pure
