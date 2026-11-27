module
public import P200PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P200.ArithmeticReturn.Pure
private theorem verified816 : checkRange 816 4 = true := rfl
private theorem half816 : P200PureRanges.Between (fun i => check i = true) 816 820 := fun _ hl hu => checked_in_range verified816 hl hu
private theorem verified820 : checkRange 820 4 = true := rfl
private theorem half820 : P200PureRanges.Between (fun i => check i = true) 820 824 := fun _ hl hu => checked_in_range verified820 hl hu
private theorem verified824 : checkRange 824 4 = true := rfl
private theorem half824 : P200PureRanges.Between (fun i => check i = true) 824 828 := fun _ hl hu => checked_in_range verified824 hl hu
private theorem verified828 : checkRange 828 4 = true := rfl
private theorem half828 : P200PureRanges.Between (fun i => check i = true) 828 832 := fun _ hl hu => checked_in_range verified828 hl hu
private theorem verified832 : checkRange 832 4 = true := rfl
private theorem half832 : P200PureRanges.Between (fun i => check i = true) 832 836 := fun _ hl hu => checked_in_range verified832 hl hu
private theorem verified836 : checkRange 836 4 = true := rfl
private theorem half836 : P200PureRanges.Between (fun i => check i = true) 836 840 := fun _ hl hu => checked_in_range verified836 hl hu
private theorem verified840 : checkRange 840 4 = true := rfl
private theorem half840 : P200PureRanges.Between (fun i => check i = true) 840 844 := fun _ hl hu => checked_in_range verified840 hl hu
private theorem verified844 : checkRange 844 4 = true := rfl
private theorem half844 : P200PureRanges.Between (fun i => check i = true) 844 848 := fun _ hl hu => checked_in_range verified844 hl hu
private theorem verified848 : checkRange 848 4 = true := rfl
private theorem half848 : P200PureRanges.Between (fun i => check i = true) 848 852 := fun _ hl hu => checked_in_range verified848 hl hu
private theorem verified852 : checkRange 852 4 = true := rfl
private theorem half852 : P200PureRanges.Between (fun i => check i = true) 852 856 := fun _ hl hu => checked_in_range verified852 hl hu
private theorem verified856 : checkRange 856 4 = true := rfl
private theorem half856 : P200PureRanges.Between (fun i => check i = true) 856 860 := fun _ hl hu => checked_in_range verified856 hl hu
private theorem verified860 : checkRange 860 4 = true := rfl
private theorem half860 : P200PureRanges.Between (fun i => check i = true) 860 864 := fun _ hl hu => checked_in_range verified860 hl hu
theorem block816 : P200PureRanges.Between (fun i => check i = true) 816 864 := (P200PureRanges.join (P200PureRanges.join (P200PureRanges.join half816 (P200PureRanges.join half820 half824)) (P200PureRanges.join half828 (P200PureRanges.join half832 half836))) (P200PureRanges.join (P200PureRanges.join half840 (P200PureRanges.join half844 half848)) (P200PureRanges.join half852 (P200PureRanges.join half856 half860))))
end P200.ArithmeticReturn.Pure
