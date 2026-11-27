module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified2880 : checkRange 2880 2 = true := rfl
private theorem half2880 : P199PureRanges.Between (fun i => check i = true) 2880 2882 := fun _ hl hu => checked_in_range verified2880 hl hu
private theorem verified2882 : checkRange 2882 2 = true := rfl
private theorem half2882 : P199PureRanges.Between (fun i => check i = true) 2882 2884 := fun _ hl hu => checked_in_range verified2882 hl hu
private theorem verified2884 : checkRange 2884 2 = true := rfl
private theorem half2884 : P199PureRanges.Between (fun i => check i = true) 2884 2886 := fun _ hl hu => checked_in_range verified2884 hl hu
private theorem verified2886 : checkRange 2886 2 = true := rfl
private theorem half2886 : P199PureRanges.Between (fun i => check i = true) 2886 2888 := fun _ hl hu => checked_in_range verified2886 hl hu
private theorem verified2888 : checkRange 2888 2 = true := rfl
private theorem half2888 : P199PureRanges.Between (fun i => check i = true) 2888 2890 := fun _ hl hu => checked_in_range verified2888 hl hu
private theorem verified2890 : checkRange 2890 2 = true := rfl
private theorem half2890 : P199PureRanges.Between (fun i => check i = true) 2890 2892 := fun _ hl hu => checked_in_range verified2890 hl hu
private theorem verified2892 : checkRange 2892 2 = true := rfl
private theorem half2892 : P199PureRanges.Between (fun i => check i = true) 2892 2894 := fun _ hl hu => checked_in_range verified2892 hl hu
private theorem verified2894 : checkRange 2894 2 = true := rfl
private theorem half2894 : P199PureRanges.Between (fun i => check i = true) 2894 2896 := fun _ hl hu => checked_in_range verified2894 hl hu
private theorem verified2896 : checkRange 2896 2 = true := rfl
private theorem half2896 : P199PureRanges.Between (fun i => check i = true) 2896 2898 := fun _ hl hu => checked_in_range verified2896 hl hu
private theorem verified2898 : checkRange 2898 2 = true := rfl
private theorem half2898 : P199PureRanges.Between (fun i => check i = true) 2898 2900 := fun _ hl hu => checked_in_range verified2898 hl hu
private theorem verified2900 : checkRange 2900 2 = true := rfl
private theorem half2900 : P199PureRanges.Between (fun i => check i = true) 2900 2902 := fun _ hl hu => checked_in_range verified2900 hl hu
private theorem verified2902 : checkRange 2902 2 = true := rfl
private theorem half2902 : P199PureRanges.Between (fun i => check i = true) 2902 2904 := fun _ hl hu => checked_in_range verified2902 hl hu
private theorem verified2904 : checkRange 2904 2 = true := rfl
private theorem half2904 : P199PureRanges.Between (fun i => check i = true) 2904 2906 := fun _ hl hu => checked_in_range verified2904 hl hu
private theorem verified2906 : checkRange 2906 2 = true := rfl
private theorem half2906 : P199PureRanges.Between (fun i => check i = true) 2906 2908 := fun _ hl hu => checked_in_range verified2906 hl hu
private theorem verified2908 : checkRange 2908 2 = true := rfl
private theorem half2908 : P199PureRanges.Between (fun i => check i = true) 2908 2910 := fun _ hl hu => checked_in_range verified2908 hl hu
private theorem verified2910 : checkRange 2910 2 = true := rfl
private theorem half2910 : P199PureRanges.Between (fun i => check i = true) 2910 2912 := fun _ hl hu => checked_in_range verified2910 hl hu
private theorem verified2912 : checkRange 2912 2 = true := rfl
private theorem half2912 : P199PureRanges.Between (fun i => check i = true) 2912 2914 := fun _ hl hu => checked_in_range verified2912 hl hu
private theorem verified2914 : checkRange 2914 2 = true := rfl
private theorem half2914 : P199PureRanges.Between (fun i => check i = true) 2914 2916 := fun _ hl hu => checked_in_range verified2914 hl hu
private theorem verified2916 : checkRange 2916 2 = true := rfl
private theorem half2916 : P199PureRanges.Between (fun i => check i = true) 2916 2918 := fun _ hl hu => checked_in_range verified2916 hl hu
private theorem verified2918 : checkRange 2918 2 = true := rfl
private theorem half2918 : P199PureRanges.Between (fun i => check i = true) 2918 2920 := fun _ hl hu => checked_in_range verified2918 hl hu
private theorem verified2920 : checkRange 2920 2 = true := rfl
private theorem half2920 : P199PureRanges.Between (fun i => check i = true) 2920 2922 := fun _ hl hu => checked_in_range verified2920 hl hu
private theorem verified2922 : checkRange 2922 2 = true := rfl
private theorem half2922 : P199PureRanges.Between (fun i => check i = true) 2922 2924 := fun _ hl hu => checked_in_range verified2922 hl hu
private theorem verified2924 : checkRange 2924 2 = true := rfl
private theorem half2924 : P199PureRanges.Between (fun i => check i = true) 2924 2926 := fun _ hl hu => checked_in_range verified2924 hl hu
private theorem verified2926 : checkRange 2926 2 = true := rfl
private theorem half2926 : P199PureRanges.Between (fun i => check i = true) 2926 2928 := fun _ hl hu => checked_in_range verified2926 hl hu
theorem block2880 : P199PureRanges.Between (fun i => check i = true) 2880 2928 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2880 (P199PureRanges.join half2882 half2884)) (P199PureRanges.join half2886 (P199PureRanges.join half2888 half2890))) (P199PureRanges.join (P199PureRanges.join half2892 (P199PureRanges.join half2894 half2896)) (P199PureRanges.join half2898 (P199PureRanges.join half2900 half2902)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2904 (P199PureRanges.join half2906 half2908)) (P199PureRanges.join half2910 (P199PureRanges.join half2912 half2914))) (P199PureRanges.join (P199PureRanges.join half2916 (P199PureRanges.join half2918 half2920)) (P199PureRanges.join half2922 (P199PureRanges.join half2924 half2926)))))
end P199.FiniteCarry.Pure
