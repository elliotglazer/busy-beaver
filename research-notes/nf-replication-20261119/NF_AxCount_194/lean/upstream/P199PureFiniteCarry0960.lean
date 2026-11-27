module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified960 : checkRange 960 2 = true := rfl
private theorem half960 : P199PureRanges.Between (fun i => check i = true) 960 962 := fun _ hl hu => checked_in_range verified960 hl hu
private theorem verified962 : checkRange 962 2 = true := rfl
private theorem half962 : P199PureRanges.Between (fun i => check i = true) 962 964 := fun _ hl hu => checked_in_range verified962 hl hu
private theorem verified964 : checkRange 964 2 = true := rfl
private theorem half964 : P199PureRanges.Between (fun i => check i = true) 964 966 := fun _ hl hu => checked_in_range verified964 hl hu
private theorem verified966 : checkRange 966 2 = true := rfl
private theorem half966 : P199PureRanges.Between (fun i => check i = true) 966 968 := fun _ hl hu => checked_in_range verified966 hl hu
private theorem verified968 : checkRange 968 2 = true := rfl
private theorem half968 : P199PureRanges.Between (fun i => check i = true) 968 970 := fun _ hl hu => checked_in_range verified968 hl hu
private theorem verified970 : checkRange 970 2 = true := rfl
private theorem half970 : P199PureRanges.Between (fun i => check i = true) 970 972 := fun _ hl hu => checked_in_range verified970 hl hu
private theorem verified972 : checkRange 972 2 = true := rfl
private theorem half972 : P199PureRanges.Between (fun i => check i = true) 972 974 := fun _ hl hu => checked_in_range verified972 hl hu
private theorem verified974 : checkRange 974 2 = true := rfl
private theorem half974 : P199PureRanges.Between (fun i => check i = true) 974 976 := fun _ hl hu => checked_in_range verified974 hl hu
private theorem verified976 : checkRange 976 2 = true := rfl
private theorem half976 : P199PureRanges.Between (fun i => check i = true) 976 978 := fun _ hl hu => checked_in_range verified976 hl hu
private theorem verified978 : checkRange 978 2 = true := rfl
private theorem half978 : P199PureRanges.Between (fun i => check i = true) 978 980 := fun _ hl hu => checked_in_range verified978 hl hu
private theorem verified980 : checkRange 980 2 = true := rfl
private theorem half980 : P199PureRanges.Between (fun i => check i = true) 980 982 := fun _ hl hu => checked_in_range verified980 hl hu
private theorem verified982 : checkRange 982 2 = true := rfl
private theorem half982 : P199PureRanges.Between (fun i => check i = true) 982 984 := fun _ hl hu => checked_in_range verified982 hl hu
private theorem verified984 : checkRange 984 2 = true := rfl
private theorem half984 : P199PureRanges.Between (fun i => check i = true) 984 986 := fun _ hl hu => checked_in_range verified984 hl hu
private theorem verified986 : checkRange 986 2 = true := rfl
private theorem half986 : P199PureRanges.Between (fun i => check i = true) 986 988 := fun _ hl hu => checked_in_range verified986 hl hu
private theorem verified988 : checkRange 988 2 = true := rfl
private theorem half988 : P199PureRanges.Between (fun i => check i = true) 988 990 := fun _ hl hu => checked_in_range verified988 hl hu
private theorem verified990 : checkRange 990 2 = true := rfl
private theorem half990 : P199PureRanges.Between (fun i => check i = true) 990 992 := fun _ hl hu => checked_in_range verified990 hl hu
private theorem verified992 : checkRange 992 2 = true := rfl
private theorem half992 : P199PureRanges.Between (fun i => check i = true) 992 994 := fun _ hl hu => checked_in_range verified992 hl hu
private theorem verified994 : checkRange 994 2 = true := rfl
private theorem half994 : P199PureRanges.Between (fun i => check i = true) 994 996 := fun _ hl hu => checked_in_range verified994 hl hu
private theorem verified996 : checkRange 996 2 = true := rfl
private theorem half996 : P199PureRanges.Between (fun i => check i = true) 996 998 := fun _ hl hu => checked_in_range verified996 hl hu
private theorem verified998 : checkRange 998 2 = true := rfl
private theorem half998 : P199PureRanges.Between (fun i => check i = true) 998 1000 := fun _ hl hu => checked_in_range verified998 hl hu
private theorem verified1000 : checkRange 1000 2 = true := rfl
private theorem half1000 : P199PureRanges.Between (fun i => check i = true) 1000 1002 := fun _ hl hu => checked_in_range verified1000 hl hu
private theorem verified1002 : checkRange 1002 2 = true := rfl
private theorem half1002 : P199PureRanges.Between (fun i => check i = true) 1002 1004 := fun _ hl hu => checked_in_range verified1002 hl hu
private theorem verified1004 : checkRange 1004 2 = true := rfl
private theorem half1004 : P199PureRanges.Between (fun i => check i = true) 1004 1006 := fun _ hl hu => checked_in_range verified1004 hl hu
private theorem verified1006 : checkRange 1006 2 = true := rfl
private theorem half1006 : P199PureRanges.Between (fun i => check i = true) 1006 1008 := fun _ hl hu => checked_in_range verified1006 hl hu
theorem block960 : P199PureRanges.Between (fun i => check i = true) 960 1008 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half960 (P199PureRanges.join half962 half964)) (P199PureRanges.join half966 (P199PureRanges.join half968 half970))) (P199PureRanges.join (P199PureRanges.join half972 (P199PureRanges.join half974 half976)) (P199PureRanges.join half978 (P199PureRanges.join half980 half982)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half984 (P199PureRanges.join half986 half988)) (P199PureRanges.join half990 (P199PureRanges.join half992 half994))) (P199PureRanges.join (P199PureRanges.join half996 (P199PureRanges.join half998 half1000)) (P199PureRanges.join half1002 (P199PureRanges.join half1004 half1006)))))
end P199.FiniteCarry.Pure
