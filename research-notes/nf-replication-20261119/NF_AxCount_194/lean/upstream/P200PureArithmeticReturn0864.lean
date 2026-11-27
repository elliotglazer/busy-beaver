module
public import P200PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P200.ArithmeticReturn.Pure
private theorem verified864 : checkRange 864 4 = true := rfl
private theorem half864 : P200PureRanges.Between (fun i => check i = true) 864 868 := fun _ hl hu => checked_in_range verified864 hl hu
private theorem verified868 : checkRange 868 4 = true := rfl
private theorem half868 : P200PureRanges.Between (fun i => check i = true) 868 872 := fun _ hl hu => checked_in_range verified868 hl hu
private theorem verified872 : checkRange 872 4 = true := rfl
private theorem half872 : P200PureRanges.Between (fun i => check i = true) 872 876 := fun _ hl hu => checked_in_range verified872 hl hu
private theorem verified876 : checkRange 876 4 = true := rfl
private theorem half876 : P200PureRanges.Between (fun i => check i = true) 876 880 := fun _ hl hu => checked_in_range verified876 hl hu
private theorem verified880 : checkRange 880 4 = true := rfl
private theorem half880 : P200PureRanges.Between (fun i => check i = true) 880 884 := fun _ hl hu => checked_in_range verified880 hl hu
private theorem verified884 : checkRange 884 4 = true := rfl
private theorem half884 : P200PureRanges.Between (fun i => check i = true) 884 888 := fun _ hl hu => checked_in_range verified884 hl hu
private theorem verified888 : checkRange 888 4 = true := rfl
private theorem half888 : P200PureRanges.Between (fun i => check i = true) 888 892 := fun _ hl hu => checked_in_range verified888 hl hu
private theorem verified892 : checkRange 892 4 = true := rfl
private theorem half892 : P200PureRanges.Between (fun i => check i = true) 892 896 := fun _ hl hu => checked_in_range verified892 hl hu
private theorem verified896 : checkRange 896 4 = true := rfl
private theorem half896 : P200PureRanges.Between (fun i => check i = true) 896 900 := fun _ hl hu => checked_in_range verified896 hl hu
private theorem verified900 : checkRange 900 4 = true := rfl
private theorem half900 : P200PureRanges.Between (fun i => check i = true) 900 904 := fun _ hl hu => checked_in_range verified900 hl hu
private theorem verified904 : checkRange 904 4 = true := rfl
private theorem half904 : P200PureRanges.Between (fun i => check i = true) 904 908 := fun _ hl hu => checked_in_range verified904 hl hu
private theorem verified908 : checkRange 908 4 = true := rfl
private theorem half908 : P200PureRanges.Between (fun i => check i = true) 908 912 := fun _ hl hu => checked_in_range verified908 hl hu
theorem block864 : P200PureRanges.Between (fun i => check i = true) 864 912 := (P200PureRanges.join (P200PureRanges.join (P200PureRanges.join half864 (P200PureRanges.join half868 half872)) (P200PureRanges.join half876 (P200PureRanges.join half880 half884))) (P200PureRanges.join (P200PureRanges.join half888 (P200PureRanges.join half892 half896)) (P200PureRanges.join half900 (P200PureRanges.join half904 half908))))
end P200.ArithmeticReturn.Pure
