module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified3840 : checkRange 3840 2 = true := rfl
private theorem half3840 : P199PureRanges.Between (fun i => check i = true) 3840 3842 := fun _ hl hu => checked_in_range verified3840 hl hu
private theorem verified3842 : checkRange 3842 2 = true := rfl
private theorem half3842 : P199PureRanges.Between (fun i => check i = true) 3842 3844 := fun _ hl hu => checked_in_range verified3842 hl hu
private theorem verified3844 : checkRange 3844 2 = true := rfl
private theorem half3844 : P199PureRanges.Between (fun i => check i = true) 3844 3846 := fun _ hl hu => checked_in_range verified3844 hl hu
private theorem verified3846 : checkRange 3846 2 = true := rfl
private theorem half3846 : P199PureRanges.Between (fun i => check i = true) 3846 3848 := fun _ hl hu => checked_in_range verified3846 hl hu
private theorem verified3848 : checkRange 3848 2 = true := rfl
private theorem half3848 : P199PureRanges.Between (fun i => check i = true) 3848 3850 := fun _ hl hu => checked_in_range verified3848 hl hu
private theorem verified3850 : checkRange 3850 2 = true := rfl
private theorem half3850 : P199PureRanges.Between (fun i => check i = true) 3850 3852 := fun _ hl hu => checked_in_range verified3850 hl hu
private theorem verified3852 : checkRange 3852 2 = true := rfl
private theorem half3852 : P199PureRanges.Between (fun i => check i = true) 3852 3854 := fun _ hl hu => checked_in_range verified3852 hl hu
private theorem verified3854 : checkRange 3854 2 = true := rfl
private theorem half3854 : P199PureRanges.Between (fun i => check i = true) 3854 3856 := fun _ hl hu => checked_in_range verified3854 hl hu
private theorem verified3856 : checkRange 3856 2 = true := rfl
private theorem half3856 : P199PureRanges.Between (fun i => check i = true) 3856 3858 := fun _ hl hu => checked_in_range verified3856 hl hu
private theorem verified3858 : checkRange 3858 2 = true := rfl
private theorem half3858 : P199PureRanges.Between (fun i => check i = true) 3858 3860 := fun _ hl hu => checked_in_range verified3858 hl hu
private theorem verified3860 : checkRange 3860 2 = true := rfl
private theorem half3860 : P199PureRanges.Between (fun i => check i = true) 3860 3862 := fun _ hl hu => checked_in_range verified3860 hl hu
private theorem verified3862 : checkRange 3862 2 = true := rfl
private theorem half3862 : P199PureRanges.Between (fun i => check i = true) 3862 3864 := fun _ hl hu => checked_in_range verified3862 hl hu
private theorem verified3864 : checkRange 3864 2 = true := rfl
private theorem half3864 : P199PureRanges.Between (fun i => check i = true) 3864 3866 := fun _ hl hu => checked_in_range verified3864 hl hu
private theorem verified3866 : checkRange 3866 2 = true := rfl
private theorem half3866 : P199PureRanges.Between (fun i => check i = true) 3866 3868 := fun _ hl hu => checked_in_range verified3866 hl hu
private theorem verified3868 : checkRange 3868 2 = true := rfl
private theorem half3868 : P199PureRanges.Between (fun i => check i = true) 3868 3870 := fun _ hl hu => checked_in_range verified3868 hl hu
private theorem verified3870 : checkRange 3870 2 = true := rfl
private theorem half3870 : P199PureRanges.Between (fun i => check i = true) 3870 3872 := fun _ hl hu => checked_in_range verified3870 hl hu
private theorem verified3872 : checkRange 3872 2 = true := rfl
private theorem half3872 : P199PureRanges.Between (fun i => check i = true) 3872 3874 := fun _ hl hu => checked_in_range verified3872 hl hu
private theorem verified3874 : checkRange 3874 2 = true := rfl
private theorem half3874 : P199PureRanges.Between (fun i => check i = true) 3874 3876 := fun _ hl hu => checked_in_range verified3874 hl hu
private theorem verified3876 : checkRange 3876 2 = true := rfl
private theorem half3876 : P199PureRanges.Between (fun i => check i = true) 3876 3878 := fun _ hl hu => checked_in_range verified3876 hl hu
private theorem verified3878 : checkRange 3878 2 = true := rfl
private theorem half3878 : P199PureRanges.Between (fun i => check i = true) 3878 3880 := fun _ hl hu => checked_in_range verified3878 hl hu
private theorem verified3880 : checkRange 3880 2 = true := rfl
private theorem half3880 : P199PureRanges.Between (fun i => check i = true) 3880 3882 := fun _ hl hu => checked_in_range verified3880 hl hu
private theorem verified3882 : checkRange 3882 2 = true := rfl
private theorem half3882 : P199PureRanges.Between (fun i => check i = true) 3882 3884 := fun _ hl hu => checked_in_range verified3882 hl hu
private theorem verified3884 : checkRange 3884 2 = true := rfl
private theorem half3884 : P199PureRanges.Between (fun i => check i = true) 3884 3886 := fun _ hl hu => checked_in_range verified3884 hl hu
private theorem verified3886 : checkRange 3886 2 = true := rfl
private theorem half3886 : P199PureRanges.Between (fun i => check i = true) 3886 3888 := fun _ hl hu => checked_in_range verified3886 hl hu
theorem block3840 : P199PureRanges.Between (fun i => check i = true) 3840 3888 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half3840 (P199PureRanges.join half3842 half3844)) (P199PureRanges.join half3846 (P199PureRanges.join half3848 half3850))) (P199PureRanges.join (P199PureRanges.join half3852 (P199PureRanges.join half3854 half3856)) (P199PureRanges.join half3858 (P199PureRanges.join half3860 half3862)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half3864 (P199PureRanges.join half3866 half3868)) (P199PureRanges.join half3870 (P199PureRanges.join half3872 half3874))) (P199PureRanges.join (P199PureRanges.join half3876 (P199PureRanges.join half3878 half3880)) (P199PureRanges.join half3882 (P199PureRanges.join half3884 half3886)))))
end P199.FiniteCarry.Pure
