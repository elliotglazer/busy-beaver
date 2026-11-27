module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified192 : checkRange 192 2 = true := rfl
private theorem half192 : P199PureRanges.Between (fun i => check i = true) 192 194 := fun _ hl hu => checked_in_range verified192 hl hu
private theorem verified194 : checkRange 194 2 = true := rfl
private theorem half194 : P199PureRanges.Between (fun i => check i = true) 194 196 := fun _ hl hu => checked_in_range verified194 hl hu
private theorem verified196 : checkRange 196 2 = true := rfl
private theorem half196 : P199PureRanges.Between (fun i => check i = true) 196 198 := fun _ hl hu => checked_in_range verified196 hl hu
private theorem verified198 : checkRange 198 2 = true := rfl
private theorem half198 : P199PureRanges.Between (fun i => check i = true) 198 200 := fun _ hl hu => checked_in_range verified198 hl hu
private theorem verified200 : checkRange 200 2 = true := rfl
private theorem half200 : P199PureRanges.Between (fun i => check i = true) 200 202 := fun _ hl hu => checked_in_range verified200 hl hu
private theorem verified202 : checkRange 202 2 = true := rfl
private theorem half202 : P199PureRanges.Between (fun i => check i = true) 202 204 := fun _ hl hu => checked_in_range verified202 hl hu
private theorem verified204 : checkRange 204 2 = true := rfl
private theorem half204 : P199PureRanges.Between (fun i => check i = true) 204 206 := fun _ hl hu => checked_in_range verified204 hl hu
private theorem verified206 : checkRange 206 2 = true := rfl
private theorem half206 : P199PureRanges.Between (fun i => check i = true) 206 208 := fun _ hl hu => checked_in_range verified206 hl hu
private theorem verified208 : checkRange 208 2 = true := rfl
private theorem half208 : P199PureRanges.Between (fun i => check i = true) 208 210 := fun _ hl hu => checked_in_range verified208 hl hu
private theorem verified210 : checkRange 210 2 = true := rfl
private theorem half210 : P199PureRanges.Between (fun i => check i = true) 210 212 := fun _ hl hu => checked_in_range verified210 hl hu
private theorem verified212 : checkRange 212 2 = true := rfl
private theorem half212 : P199PureRanges.Between (fun i => check i = true) 212 214 := fun _ hl hu => checked_in_range verified212 hl hu
private theorem verified214 : checkRange 214 2 = true := rfl
private theorem half214 : P199PureRanges.Between (fun i => check i = true) 214 216 := fun _ hl hu => checked_in_range verified214 hl hu
private theorem verified216 : checkRange 216 2 = true := rfl
private theorem half216 : P199PureRanges.Between (fun i => check i = true) 216 218 := fun _ hl hu => checked_in_range verified216 hl hu
private theorem verified218 : checkRange 218 2 = true := rfl
private theorem half218 : P199PureRanges.Between (fun i => check i = true) 218 220 := fun _ hl hu => checked_in_range verified218 hl hu
private theorem verified220 : checkRange 220 2 = true := rfl
private theorem half220 : P199PureRanges.Between (fun i => check i = true) 220 222 := fun _ hl hu => checked_in_range verified220 hl hu
private theorem verified222 : checkRange 222 2 = true := rfl
private theorem half222 : P199PureRanges.Between (fun i => check i = true) 222 224 := fun _ hl hu => checked_in_range verified222 hl hu
private theorem verified224 : checkRange 224 2 = true := rfl
private theorem half224 : P199PureRanges.Between (fun i => check i = true) 224 226 := fun _ hl hu => checked_in_range verified224 hl hu
private theorem verified226 : checkRange 226 2 = true := rfl
private theorem half226 : P199PureRanges.Between (fun i => check i = true) 226 228 := fun _ hl hu => checked_in_range verified226 hl hu
private theorem verified228 : checkRange 228 2 = true := rfl
private theorem half228 : P199PureRanges.Between (fun i => check i = true) 228 230 := fun _ hl hu => checked_in_range verified228 hl hu
private theorem verified230 : checkRange 230 2 = true := rfl
private theorem half230 : P199PureRanges.Between (fun i => check i = true) 230 232 := fun _ hl hu => checked_in_range verified230 hl hu
private theorem verified232 : checkRange 232 2 = true := rfl
private theorem half232 : P199PureRanges.Between (fun i => check i = true) 232 234 := fun _ hl hu => checked_in_range verified232 hl hu
private theorem verified234 : checkRange 234 2 = true := rfl
private theorem half234 : P199PureRanges.Between (fun i => check i = true) 234 236 := fun _ hl hu => checked_in_range verified234 hl hu
private theorem verified236 : checkRange 236 2 = true := rfl
private theorem half236 : P199PureRanges.Between (fun i => check i = true) 236 238 := fun _ hl hu => checked_in_range verified236 hl hu
private theorem verified238 : checkRange 238 2 = true := rfl
private theorem half238 : P199PureRanges.Between (fun i => check i = true) 238 240 := fun _ hl hu => checked_in_range verified238 hl hu
theorem block192 : P199PureRanges.Between (fun i => check i = true) 192 240 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half192 (P199PureRanges.join half194 half196)) (P199PureRanges.join half198 (P199PureRanges.join half200 half202))) (P199PureRanges.join (P199PureRanges.join half204 (P199PureRanges.join half206 half208)) (P199PureRanges.join half210 (P199PureRanges.join half212 half214)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half216 (P199PureRanges.join half218 half220)) (P199PureRanges.join half222 (P199PureRanges.join half224 half226))) (P199PureRanges.join (P199PureRanges.join half228 (P199PureRanges.join half230 half232)) (P199PureRanges.join half234 (P199PureRanges.join half236 half238)))))
end P199.FiniteCarry.Pure
