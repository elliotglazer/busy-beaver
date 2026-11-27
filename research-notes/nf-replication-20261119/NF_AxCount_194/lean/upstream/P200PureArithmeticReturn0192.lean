module
public import P200PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P200.ArithmeticReturn.Pure
private theorem verified192 : checkRange 192 4 = true := rfl
private theorem half192 : P200PureRanges.Between (fun i => check i = true) 192 196 := fun _ hl hu => checked_in_range verified192 hl hu
private theorem verified196 : checkRange 196 4 = true := rfl
private theorem half196 : P200PureRanges.Between (fun i => check i = true) 196 200 := fun _ hl hu => checked_in_range verified196 hl hu
private theorem verified200 : checkRange 200 4 = true := rfl
private theorem half200 : P200PureRanges.Between (fun i => check i = true) 200 204 := fun _ hl hu => checked_in_range verified200 hl hu
private theorem verified204 : checkRange 204 4 = true := rfl
private theorem half204 : P200PureRanges.Between (fun i => check i = true) 204 208 := fun _ hl hu => checked_in_range verified204 hl hu
private theorem verified208 : checkRange 208 4 = true := rfl
private theorem half208 : P200PureRanges.Between (fun i => check i = true) 208 212 := fun _ hl hu => checked_in_range verified208 hl hu
private theorem verified212 : checkRange 212 4 = true := rfl
private theorem half212 : P200PureRanges.Between (fun i => check i = true) 212 216 := fun _ hl hu => checked_in_range verified212 hl hu
private theorem verified216 : checkRange 216 4 = true := rfl
private theorem half216 : P200PureRanges.Between (fun i => check i = true) 216 220 := fun _ hl hu => checked_in_range verified216 hl hu
private theorem verified220 : checkRange 220 4 = true := rfl
private theorem half220 : P200PureRanges.Between (fun i => check i = true) 220 224 := fun _ hl hu => checked_in_range verified220 hl hu
private theorem verified224 : checkRange 224 4 = true := rfl
private theorem half224 : P200PureRanges.Between (fun i => check i = true) 224 228 := fun _ hl hu => checked_in_range verified224 hl hu
private theorem verified228 : checkRange 228 4 = true := rfl
private theorem half228 : P200PureRanges.Between (fun i => check i = true) 228 232 := fun _ hl hu => checked_in_range verified228 hl hu
private theorem verified232 : checkRange 232 4 = true := rfl
private theorem half232 : P200PureRanges.Between (fun i => check i = true) 232 236 := fun _ hl hu => checked_in_range verified232 hl hu
private theorem verified236 : checkRange 236 4 = true := rfl
private theorem half236 : P200PureRanges.Between (fun i => check i = true) 236 240 := fun _ hl hu => checked_in_range verified236 hl hu
theorem block192 : P200PureRanges.Between (fun i => check i = true) 192 240 := (P200PureRanges.join (P200PureRanges.join (P200PureRanges.join half192 (P200PureRanges.join half196 half200)) (P200PureRanges.join half204 (P200PureRanges.join half208 half212))) (P200PureRanges.join (P200PureRanges.join half216 (P200PureRanges.join half220 half224)) (P200PureRanges.join half228 (P200PureRanges.join half232 half236))))
end P200.ArithmeticReturn.Pure
