module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified6864 : checkRange 6864 2 = true := rfl
private theorem half6864 : P199PureRanges.Between (fun i => check i = true) 6864 6866 := fun _ hl hu => checked_in_range verified6864 hl hu
private theorem verified6866 : checkRange 6866 2 = true := rfl
private theorem half6866 : P199PureRanges.Between (fun i => check i = true) 6866 6868 := fun _ hl hu => checked_in_range verified6866 hl hu
private theorem verified6868 : checkRange 6868 2 = true := rfl
private theorem half6868 : P199PureRanges.Between (fun i => check i = true) 6868 6870 := fun _ hl hu => checked_in_range verified6868 hl hu
private theorem verified6870 : checkRange 6870 2 = true := rfl
private theorem half6870 : P199PureRanges.Between (fun i => check i = true) 6870 6872 := fun _ hl hu => checked_in_range verified6870 hl hu
private theorem verified6872 : checkRange 6872 2 = true := rfl
private theorem half6872 : P199PureRanges.Between (fun i => check i = true) 6872 6874 := fun _ hl hu => checked_in_range verified6872 hl hu
private theorem verified6874 : checkRange 6874 2 = true := rfl
private theorem half6874 : P199PureRanges.Between (fun i => check i = true) 6874 6876 := fun _ hl hu => checked_in_range verified6874 hl hu
private theorem verified6876 : checkRange 6876 2 = true := rfl
private theorem half6876 : P199PureRanges.Between (fun i => check i = true) 6876 6878 := fun _ hl hu => checked_in_range verified6876 hl hu
private theorem verified6878 : checkRange 6878 2 = true := rfl
private theorem half6878 : P199PureRanges.Between (fun i => check i = true) 6878 6880 := fun _ hl hu => checked_in_range verified6878 hl hu
private theorem verified6880 : checkRange 6880 2 = true := rfl
private theorem half6880 : P199PureRanges.Between (fun i => check i = true) 6880 6882 := fun _ hl hu => checked_in_range verified6880 hl hu
private theorem verified6882 : checkRange 6882 2 = true := rfl
private theorem half6882 : P199PureRanges.Between (fun i => check i = true) 6882 6884 := fun _ hl hu => checked_in_range verified6882 hl hu
private theorem verified6884 : checkRange 6884 2 = true := rfl
private theorem half6884 : P199PureRanges.Between (fun i => check i = true) 6884 6886 := fun _ hl hu => checked_in_range verified6884 hl hu
private theorem verified6886 : checkRange 6886 2 = true := rfl
private theorem half6886 : P199PureRanges.Between (fun i => check i = true) 6886 6888 := fun _ hl hu => checked_in_range verified6886 hl hu
private theorem verified6888 : checkRange 6888 2 = true := rfl
private theorem half6888 : P199PureRanges.Between (fun i => check i = true) 6888 6890 := fun _ hl hu => checked_in_range verified6888 hl hu
private theorem verified6890 : checkRange 6890 2 = true := rfl
private theorem half6890 : P199PureRanges.Between (fun i => check i = true) 6890 6892 := fun _ hl hu => checked_in_range verified6890 hl hu
theorem block6864 : P199PureRanges.Between (fun i => check i = true) 6864 6892 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half6864 (P199PureRanges.join half6866 half6868)) (P199PureRanges.join (P199PureRanges.join half6870 half6872) (P199PureRanges.join half6874 half6876))) (P199PureRanges.join (P199PureRanges.join half6878 (P199PureRanges.join half6880 half6882)) (P199PureRanges.join (P199PureRanges.join half6884 half6886) (P199PureRanges.join half6888 half6890))))
end P199.FiniteCarry.Pure
