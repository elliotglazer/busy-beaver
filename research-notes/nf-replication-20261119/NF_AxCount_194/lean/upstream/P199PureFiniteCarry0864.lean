module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified864 : checkRange 864 2 = true := rfl
private theorem half864 : P199PureRanges.Between (fun i => check i = true) 864 866 := fun _ hl hu => checked_in_range verified864 hl hu
private theorem verified866 : checkRange 866 2 = true := rfl
private theorem half866 : P199PureRanges.Between (fun i => check i = true) 866 868 := fun _ hl hu => checked_in_range verified866 hl hu
private theorem verified868 : checkRange 868 2 = true := rfl
private theorem half868 : P199PureRanges.Between (fun i => check i = true) 868 870 := fun _ hl hu => checked_in_range verified868 hl hu
private theorem verified870 : checkRange 870 2 = true := rfl
private theorem half870 : P199PureRanges.Between (fun i => check i = true) 870 872 := fun _ hl hu => checked_in_range verified870 hl hu
private theorem verified872 : checkRange 872 2 = true := rfl
private theorem half872 : P199PureRanges.Between (fun i => check i = true) 872 874 := fun _ hl hu => checked_in_range verified872 hl hu
private theorem verified874 : checkRange 874 2 = true := rfl
private theorem half874 : P199PureRanges.Between (fun i => check i = true) 874 876 := fun _ hl hu => checked_in_range verified874 hl hu
private theorem verified876 : checkRange 876 2 = true := rfl
private theorem half876 : P199PureRanges.Between (fun i => check i = true) 876 878 := fun _ hl hu => checked_in_range verified876 hl hu
private theorem verified878 : checkRange 878 2 = true := rfl
private theorem half878 : P199PureRanges.Between (fun i => check i = true) 878 880 := fun _ hl hu => checked_in_range verified878 hl hu
private theorem verified880 : checkRange 880 2 = true := rfl
private theorem half880 : P199PureRanges.Between (fun i => check i = true) 880 882 := fun _ hl hu => checked_in_range verified880 hl hu
private theorem verified882 : checkRange 882 2 = true := rfl
private theorem half882 : P199PureRanges.Between (fun i => check i = true) 882 884 := fun _ hl hu => checked_in_range verified882 hl hu
private theorem verified884 : checkRange 884 2 = true := rfl
private theorem half884 : P199PureRanges.Between (fun i => check i = true) 884 886 := fun _ hl hu => checked_in_range verified884 hl hu
private theorem verified886 : checkRange 886 2 = true := rfl
private theorem half886 : P199PureRanges.Between (fun i => check i = true) 886 888 := fun _ hl hu => checked_in_range verified886 hl hu
private theorem verified888 : checkRange 888 2 = true := rfl
private theorem half888 : P199PureRanges.Between (fun i => check i = true) 888 890 := fun _ hl hu => checked_in_range verified888 hl hu
private theorem verified890 : checkRange 890 2 = true := rfl
private theorem half890 : P199PureRanges.Between (fun i => check i = true) 890 892 := fun _ hl hu => checked_in_range verified890 hl hu
private theorem verified892 : checkRange 892 2 = true := rfl
private theorem half892 : P199PureRanges.Between (fun i => check i = true) 892 894 := fun _ hl hu => checked_in_range verified892 hl hu
private theorem verified894 : checkRange 894 2 = true := rfl
private theorem half894 : P199PureRanges.Between (fun i => check i = true) 894 896 := fun _ hl hu => checked_in_range verified894 hl hu
private theorem verified896 : checkRange 896 2 = true := rfl
private theorem half896 : P199PureRanges.Between (fun i => check i = true) 896 898 := fun _ hl hu => checked_in_range verified896 hl hu
private theorem verified898 : checkRange 898 2 = true := rfl
private theorem half898 : P199PureRanges.Between (fun i => check i = true) 898 900 := fun _ hl hu => checked_in_range verified898 hl hu
private theorem verified900 : checkRange 900 2 = true := rfl
private theorem half900 : P199PureRanges.Between (fun i => check i = true) 900 902 := fun _ hl hu => checked_in_range verified900 hl hu
private theorem verified902 : checkRange 902 2 = true := rfl
private theorem half902 : P199PureRanges.Between (fun i => check i = true) 902 904 := fun _ hl hu => checked_in_range verified902 hl hu
private theorem verified904 : checkRange 904 2 = true := rfl
private theorem half904 : P199PureRanges.Between (fun i => check i = true) 904 906 := fun _ hl hu => checked_in_range verified904 hl hu
private theorem verified906 : checkRange 906 2 = true := rfl
private theorem half906 : P199PureRanges.Between (fun i => check i = true) 906 908 := fun _ hl hu => checked_in_range verified906 hl hu
private theorem verified908 : checkRange 908 2 = true := rfl
private theorem half908 : P199PureRanges.Between (fun i => check i = true) 908 910 := fun _ hl hu => checked_in_range verified908 hl hu
private theorem verified910 : checkRange 910 2 = true := rfl
private theorem half910 : P199PureRanges.Between (fun i => check i = true) 910 912 := fun _ hl hu => checked_in_range verified910 hl hu
theorem block864 : P199PureRanges.Between (fun i => check i = true) 864 912 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half864 (P199PureRanges.join half866 half868)) (P199PureRanges.join half870 (P199PureRanges.join half872 half874))) (P199PureRanges.join (P199PureRanges.join half876 (P199PureRanges.join half878 half880)) (P199PureRanges.join half882 (P199PureRanges.join half884 half886)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half888 (P199PureRanges.join half890 half892)) (P199PureRanges.join half894 (P199PureRanges.join half896 half898))) (P199PureRanges.join (P199PureRanges.join half900 (P199PureRanges.join half902 half904)) (P199PureRanges.join half906 (P199PureRanges.join half908 half910)))))
end P199.FiniteCarry.Pure
