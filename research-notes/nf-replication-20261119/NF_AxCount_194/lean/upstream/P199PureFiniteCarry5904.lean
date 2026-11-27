module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified5904 : checkRange 5904 2 = true := rfl
private theorem half5904 : P199PureRanges.Between (fun i => check i = true) 5904 5906 := fun _ hl hu => checked_in_range verified5904 hl hu
private theorem verified5906 : checkRange 5906 2 = true := rfl
private theorem half5906 : P199PureRanges.Between (fun i => check i = true) 5906 5908 := fun _ hl hu => checked_in_range verified5906 hl hu
private theorem verified5908 : checkRange 5908 2 = true := rfl
private theorem half5908 : P199PureRanges.Between (fun i => check i = true) 5908 5910 := fun _ hl hu => checked_in_range verified5908 hl hu
private theorem verified5910 : checkRange 5910 2 = true := rfl
private theorem half5910 : P199PureRanges.Between (fun i => check i = true) 5910 5912 := fun _ hl hu => checked_in_range verified5910 hl hu
private theorem verified5912 : checkRange 5912 2 = true := rfl
private theorem half5912 : P199PureRanges.Between (fun i => check i = true) 5912 5914 := fun _ hl hu => checked_in_range verified5912 hl hu
private theorem verified5914 : checkRange 5914 2 = true := rfl
private theorem half5914 : P199PureRanges.Between (fun i => check i = true) 5914 5916 := fun _ hl hu => checked_in_range verified5914 hl hu
private theorem verified5916 : checkRange 5916 2 = true := rfl
private theorem half5916 : P199PureRanges.Between (fun i => check i = true) 5916 5918 := fun _ hl hu => checked_in_range verified5916 hl hu
private theorem verified5918 : checkRange 5918 2 = true := rfl
private theorem half5918 : P199PureRanges.Between (fun i => check i = true) 5918 5920 := fun _ hl hu => checked_in_range verified5918 hl hu
private theorem verified5920 : checkRange 5920 2 = true := rfl
private theorem half5920 : P199PureRanges.Between (fun i => check i = true) 5920 5922 := fun _ hl hu => checked_in_range verified5920 hl hu
private theorem verified5922 : checkRange 5922 2 = true := rfl
private theorem half5922 : P199PureRanges.Between (fun i => check i = true) 5922 5924 := fun _ hl hu => checked_in_range verified5922 hl hu
private theorem verified5924 : checkRange 5924 2 = true := rfl
private theorem half5924 : P199PureRanges.Between (fun i => check i = true) 5924 5926 := fun _ hl hu => checked_in_range verified5924 hl hu
private theorem verified5926 : checkRange 5926 2 = true := rfl
private theorem half5926 : P199PureRanges.Between (fun i => check i = true) 5926 5928 := fun _ hl hu => checked_in_range verified5926 hl hu
private theorem verified5928 : checkRange 5928 2 = true := rfl
private theorem half5928 : P199PureRanges.Between (fun i => check i = true) 5928 5930 := fun _ hl hu => checked_in_range verified5928 hl hu
private theorem verified5930 : checkRange 5930 2 = true := rfl
private theorem half5930 : P199PureRanges.Between (fun i => check i = true) 5930 5932 := fun _ hl hu => checked_in_range verified5930 hl hu
private theorem verified5932 : checkRange 5932 2 = true := rfl
private theorem half5932 : P199PureRanges.Between (fun i => check i = true) 5932 5934 := fun _ hl hu => checked_in_range verified5932 hl hu
private theorem verified5934 : checkRange 5934 2 = true := rfl
private theorem half5934 : P199PureRanges.Between (fun i => check i = true) 5934 5936 := fun _ hl hu => checked_in_range verified5934 hl hu
private theorem verified5936 : checkRange 5936 2 = true := rfl
private theorem half5936 : P199PureRanges.Between (fun i => check i = true) 5936 5938 := fun _ hl hu => checked_in_range verified5936 hl hu
private theorem verified5938 : checkRange 5938 2 = true := rfl
private theorem half5938 : P199PureRanges.Between (fun i => check i = true) 5938 5940 := fun _ hl hu => checked_in_range verified5938 hl hu
private theorem verified5940 : checkRange 5940 2 = true := rfl
private theorem half5940 : P199PureRanges.Between (fun i => check i = true) 5940 5942 := fun _ hl hu => checked_in_range verified5940 hl hu
private theorem verified5942 : checkRange 5942 2 = true := rfl
private theorem half5942 : P199PureRanges.Between (fun i => check i = true) 5942 5944 := fun _ hl hu => checked_in_range verified5942 hl hu
private theorem verified5944 : checkRange 5944 2 = true := rfl
private theorem half5944 : P199PureRanges.Between (fun i => check i = true) 5944 5946 := fun _ hl hu => checked_in_range verified5944 hl hu
private theorem verified5946 : checkRange 5946 2 = true := rfl
private theorem half5946 : P199PureRanges.Between (fun i => check i = true) 5946 5948 := fun _ hl hu => checked_in_range verified5946 hl hu
private theorem verified5948 : checkRange 5948 2 = true := rfl
private theorem half5948 : P199PureRanges.Between (fun i => check i = true) 5948 5950 := fun _ hl hu => checked_in_range verified5948 hl hu
private theorem verified5950 : checkRange 5950 2 = true := rfl
private theorem half5950 : P199PureRanges.Between (fun i => check i = true) 5950 5952 := fun _ hl hu => checked_in_range verified5950 hl hu
theorem block5904 : P199PureRanges.Between (fun i => check i = true) 5904 5952 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half5904 (P199PureRanges.join half5906 half5908)) (P199PureRanges.join half5910 (P199PureRanges.join half5912 half5914))) (P199PureRanges.join (P199PureRanges.join half5916 (P199PureRanges.join half5918 half5920)) (P199PureRanges.join half5922 (P199PureRanges.join half5924 half5926)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half5928 (P199PureRanges.join half5930 half5932)) (P199PureRanges.join half5934 (P199PureRanges.join half5936 half5938))) (P199PureRanges.join (P199PureRanges.join half5940 (P199PureRanges.join half5942 half5944)) (P199PureRanges.join half5946 (P199PureRanges.join half5948 half5950)))))
end P199.FiniteCarry.Pure
