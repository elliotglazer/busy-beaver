module
public import P200PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P200.ArithmeticReturn.Pure
private theorem verified3024 : checkRange 3024 4 = true := rfl
private theorem half3024 : P200PureRanges.Between (fun i => check i = true) 3024 3028 := fun _ hl hu => checked_in_range verified3024 hl hu
private theorem verified3028 : checkRange 3028 4 = true := rfl
private theorem half3028 : P200PureRanges.Between (fun i => check i = true) 3028 3032 := fun _ hl hu => checked_in_range verified3028 hl hu
private theorem verified3032 : checkRange 3032 4 = true := rfl
private theorem half3032 : P200PureRanges.Between (fun i => check i = true) 3032 3036 := fun _ hl hu => checked_in_range verified3032 hl hu
private theorem verified3036 : checkRange 3036 4 = true := rfl
private theorem half3036 : P200PureRanges.Between (fun i => check i = true) 3036 3040 := fun _ hl hu => checked_in_range verified3036 hl hu
private theorem verified3040 : checkRange 3040 4 = true := rfl
private theorem half3040 : P200PureRanges.Between (fun i => check i = true) 3040 3044 := fun _ hl hu => checked_in_range verified3040 hl hu
private theorem verified3044 : checkRange 3044 4 = true := rfl
private theorem half3044 : P200PureRanges.Between (fun i => check i = true) 3044 3048 := fun _ hl hu => checked_in_range verified3044 hl hu
private theorem verified3048 : checkRange 3048 4 = true := rfl
private theorem half3048 : P200PureRanges.Between (fun i => check i = true) 3048 3052 := fun _ hl hu => checked_in_range verified3048 hl hu
private theorem verified3052 : checkRange 3052 4 = true := rfl
private theorem half3052 : P200PureRanges.Between (fun i => check i = true) 3052 3056 := fun _ hl hu => checked_in_range verified3052 hl hu
private theorem verified3056 : checkRange 3056 4 = true := rfl
private theorem half3056 : P200PureRanges.Between (fun i => check i = true) 3056 3060 := fun _ hl hu => checked_in_range verified3056 hl hu
private theorem verified3060 : checkRange 3060 4 = true := rfl
private theorem half3060 : P200PureRanges.Between (fun i => check i = true) 3060 3064 := fun _ hl hu => checked_in_range verified3060 hl hu
private theorem verified3064 : checkRange 3064 4 = true := rfl
private theorem half3064 : P200PureRanges.Between (fun i => check i = true) 3064 3068 := fun _ hl hu => checked_in_range verified3064 hl hu
private theorem verified3068 : checkRange 3068 4 = true := rfl
private theorem half3068 : P200PureRanges.Between (fun i => check i = true) 3068 3072 := fun _ hl hu => checked_in_range verified3068 hl hu
theorem block3024 : P200PureRanges.Between (fun i => check i = true) 3024 3072 := (P200PureRanges.join (P200PureRanges.join (P200PureRanges.join half3024 (P200PureRanges.join half3028 half3032)) (P200PureRanges.join half3036 (P200PureRanges.join half3040 half3044))) (P200PureRanges.join (P200PureRanges.join half3048 (P200PureRanges.join half3052 half3056)) (P200PureRanges.join half3060 (P200PureRanges.join half3064 half3068))))
end P200.ArithmeticReturn.Pure
