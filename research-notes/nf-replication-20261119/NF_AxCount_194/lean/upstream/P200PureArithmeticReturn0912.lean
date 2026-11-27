module
public import P200PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P200.ArithmeticReturn.Pure
private theorem verified912 : checkRange 912 4 = true := rfl
private theorem half912 : P200PureRanges.Between (fun i => check i = true) 912 916 := fun _ hl hu => checked_in_range verified912 hl hu
private theorem verified916 : checkRange 916 4 = true := rfl
private theorem half916 : P200PureRanges.Between (fun i => check i = true) 916 920 := fun _ hl hu => checked_in_range verified916 hl hu
private theorem verified920 : checkRange 920 4 = true := rfl
private theorem half920 : P200PureRanges.Between (fun i => check i = true) 920 924 := fun _ hl hu => checked_in_range verified920 hl hu
private theorem verified924 : checkRange 924 4 = true := rfl
private theorem half924 : P200PureRanges.Between (fun i => check i = true) 924 928 := fun _ hl hu => checked_in_range verified924 hl hu
private theorem verified928 : checkRange 928 4 = true := rfl
private theorem half928 : P200PureRanges.Between (fun i => check i = true) 928 932 := fun _ hl hu => checked_in_range verified928 hl hu
private theorem verified932 : checkRange 932 4 = true := rfl
private theorem half932 : P200PureRanges.Between (fun i => check i = true) 932 936 := fun _ hl hu => checked_in_range verified932 hl hu
private theorem verified936 : checkRange 936 4 = true := rfl
private theorem half936 : P200PureRanges.Between (fun i => check i = true) 936 940 := fun _ hl hu => checked_in_range verified936 hl hu
private theorem verified940 : checkRange 940 4 = true := rfl
private theorem half940 : P200PureRanges.Between (fun i => check i = true) 940 944 := fun _ hl hu => checked_in_range verified940 hl hu
private theorem verified944 : checkRange 944 4 = true := rfl
private theorem half944 : P200PureRanges.Between (fun i => check i = true) 944 948 := fun _ hl hu => checked_in_range verified944 hl hu
private theorem verified948 : checkRange 948 4 = true := rfl
private theorem half948 : P200PureRanges.Between (fun i => check i = true) 948 952 := fun _ hl hu => checked_in_range verified948 hl hu
private theorem verified952 : checkRange 952 4 = true := rfl
private theorem half952 : P200PureRanges.Between (fun i => check i = true) 952 956 := fun _ hl hu => checked_in_range verified952 hl hu
private theorem verified956 : checkRange 956 4 = true := rfl
private theorem half956 : P200PureRanges.Between (fun i => check i = true) 956 960 := fun _ hl hu => checked_in_range verified956 hl hu
theorem block912 : P200PureRanges.Between (fun i => check i = true) 912 960 := (P200PureRanges.join (P200PureRanges.join (P200PureRanges.join half912 (P200PureRanges.join half916 half920)) (P200PureRanges.join half924 (P200PureRanges.join half928 half932))) (P200PureRanges.join (P200PureRanges.join half936 (P200PureRanges.join half940 half944)) (P200PureRanges.join half948 (P200PureRanges.join half952 half956))))
end P200.ArithmeticReturn.Pure
