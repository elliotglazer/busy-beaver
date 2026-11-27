module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified912 : checkRange 912 2 = true := rfl
private theorem half912 : P199PureRanges.Between (fun i => check i = true) 912 914 := fun _ hl hu => checked_in_range verified912 hl hu
private theorem verified914 : checkRange 914 2 = true := rfl
private theorem half914 : P199PureRanges.Between (fun i => check i = true) 914 916 := fun _ hl hu => checked_in_range verified914 hl hu
private theorem verified916 : checkRange 916 2 = true := rfl
private theorem half916 : P199PureRanges.Between (fun i => check i = true) 916 918 := fun _ hl hu => checked_in_range verified916 hl hu
private theorem verified918 : checkRange 918 2 = true := rfl
private theorem half918 : P199PureRanges.Between (fun i => check i = true) 918 920 := fun _ hl hu => checked_in_range verified918 hl hu
private theorem verified920 : checkRange 920 2 = true := rfl
private theorem half920 : P199PureRanges.Between (fun i => check i = true) 920 922 := fun _ hl hu => checked_in_range verified920 hl hu
private theorem verified922 : checkRange 922 2 = true := rfl
private theorem half922 : P199PureRanges.Between (fun i => check i = true) 922 924 := fun _ hl hu => checked_in_range verified922 hl hu
private theorem verified924 : checkRange 924 2 = true := rfl
private theorem half924 : P199PureRanges.Between (fun i => check i = true) 924 926 := fun _ hl hu => checked_in_range verified924 hl hu
private theorem verified926 : checkRange 926 2 = true := rfl
private theorem half926 : P199PureRanges.Between (fun i => check i = true) 926 928 := fun _ hl hu => checked_in_range verified926 hl hu
private theorem verified928 : checkRange 928 2 = true := rfl
private theorem half928 : P199PureRanges.Between (fun i => check i = true) 928 930 := fun _ hl hu => checked_in_range verified928 hl hu
private theorem verified930 : checkRange 930 2 = true := rfl
private theorem half930 : P199PureRanges.Between (fun i => check i = true) 930 932 := fun _ hl hu => checked_in_range verified930 hl hu
private theorem verified932 : checkRange 932 2 = true := rfl
private theorem half932 : P199PureRanges.Between (fun i => check i = true) 932 934 := fun _ hl hu => checked_in_range verified932 hl hu
private theorem verified934 : checkRange 934 2 = true := rfl
private theorem half934 : P199PureRanges.Between (fun i => check i = true) 934 936 := fun _ hl hu => checked_in_range verified934 hl hu
private theorem verified936 : checkRange 936 2 = true := rfl
private theorem half936 : P199PureRanges.Between (fun i => check i = true) 936 938 := fun _ hl hu => checked_in_range verified936 hl hu
private theorem verified938 : checkRange 938 2 = true := rfl
private theorem half938 : P199PureRanges.Between (fun i => check i = true) 938 940 := fun _ hl hu => checked_in_range verified938 hl hu
private theorem verified940 : checkRange 940 2 = true := rfl
private theorem half940 : P199PureRanges.Between (fun i => check i = true) 940 942 := fun _ hl hu => checked_in_range verified940 hl hu
private theorem verified942 : checkRange 942 2 = true := rfl
private theorem half942 : P199PureRanges.Between (fun i => check i = true) 942 944 := fun _ hl hu => checked_in_range verified942 hl hu
private theorem verified944 : checkRange 944 2 = true := rfl
private theorem half944 : P199PureRanges.Between (fun i => check i = true) 944 946 := fun _ hl hu => checked_in_range verified944 hl hu
private theorem verified946 : checkRange 946 2 = true := rfl
private theorem half946 : P199PureRanges.Between (fun i => check i = true) 946 948 := fun _ hl hu => checked_in_range verified946 hl hu
private theorem verified948 : checkRange 948 2 = true := rfl
private theorem half948 : P199PureRanges.Between (fun i => check i = true) 948 950 := fun _ hl hu => checked_in_range verified948 hl hu
private theorem verified950 : checkRange 950 2 = true := rfl
private theorem half950 : P199PureRanges.Between (fun i => check i = true) 950 952 := fun _ hl hu => checked_in_range verified950 hl hu
private theorem verified952 : checkRange 952 2 = true := rfl
private theorem half952 : P199PureRanges.Between (fun i => check i = true) 952 954 := fun _ hl hu => checked_in_range verified952 hl hu
private theorem verified954 : checkRange 954 2 = true := rfl
private theorem half954 : P199PureRanges.Between (fun i => check i = true) 954 956 := fun _ hl hu => checked_in_range verified954 hl hu
private theorem verified956 : checkRange 956 2 = true := rfl
private theorem half956 : P199PureRanges.Between (fun i => check i = true) 956 958 := fun _ hl hu => checked_in_range verified956 hl hu
private theorem verified958 : checkRange 958 2 = true := rfl
private theorem half958 : P199PureRanges.Between (fun i => check i = true) 958 960 := fun _ hl hu => checked_in_range verified958 hl hu
theorem block912 : P199PureRanges.Between (fun i => check i = true) 912 960 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half912 (P199PureRanges.join half914 half916)) (P199PureRanges.join half918 (P199PureRanges.join half920 half922))) (P199PureRanges.join (P199PureRanges.join half924 (P199PureRanges.join half926 half928)) (P199PureRanges.join half930 (P199PureRanges.join half932 half934)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half936 (P199PureRanges.join half938 half940)) (P199PureRanges.join half942 (P199PureRanges.join half944 half946))) (P199PureRanges.join (P199PureRanges.join half948 (P199PureRanges.join half950 half952)) (P199PureRanges.join half954 (P199PureRanges.join half956 half958)))))
end P199.FiniteCarry.Pure
