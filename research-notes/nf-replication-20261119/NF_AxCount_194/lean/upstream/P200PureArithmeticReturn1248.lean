module
public import P200PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P200.ArithmeticReturn.Pure
private theorem verified1248 : checkRange 1248 4 = true := rfl
private theorem half1248 : P200PureRanges.Between (fun i => check i = true) 1248 1252 := fun _ hl hu => checked_in_range verified1248 hl hu
private theorem verified1252 : checkRange 1252 4 = true := rfl
private theorem half1252 : P200PureRanges.Between (fun i => check i = true) 1252 1256 := fun _ hl hu => checked_in_range verified1252 hl hu
private theorem verified1256 : checkRange 1256 4 = true := rfl
private theorem half1256 : P200PureRanges.Between (fun i => check i = true) 1256 1260 := fun _ hl hu => checked_in_range verified1256 hl hu
private theorem verified1260 : checkRange 1260 4 = true := rfl
private theorem half1260 : P200PureRanges.Between (fun i => check i = true) 1260 1264 := fun _ hl hu => checked_in_range verified1260 hl hu
private theorem verified1264 : checkRange 1264 4 = true := rfl
private theorem half1264 : P200PureRanges.Between (fun i => check i = true) 1264 1268 := fun _ hl hu => checked_in_range verified1264 hl hu
private theorem verified1268 : checkRange 1268 4 = true := rfl
private theorem half1268 : P200PureRanges.Between (fun i => check i = true) 1268 1272 := fun _ hl hu => checked_in_range verified1268 hl hu
private theorem verified1272 : checkRange 1272 4 = true := rfl
private theorem half1272 : P200PureRanges.Between (fun i => check i = true) 1272 1276 := fun _ hl hu => checked_in_range verified1272 hl hu
private theorem verified1276 : checkRange 1276 4 = true := rfl
private theorem half1276 : P200PureRanges.Between (fun i => check i = true) 1276 1280 := fun _ hl hu => checked_in_range verified1276 hl hu
private theorem verified1280 : checkRange 1280 4 = true := rfl
private theorem half1280 : P200PureRanges.Between (fun i => check i = true) 1280 1284 := fun _ hl hu => checked_in_range verified1280 hl hu
private theorem verified1284 : checkRange 1284 4 = true := rfl
private theorem half1284 : P200PureRanges.Between (fun i => check i = true) 1284 1288 := fun _ hl hu => checked_in_range verified1284 hl hu
private theorem verified1288 : checkRange 1288 4 = true := rfl
private theorem half1288 : P200PureRanges.Between (fun i => check i = true) 1288 1292 := fun _ hl hu => checked_in_range verified1288 hl hu
private theorem verified1292 : checkRange 1292 4 = true := rfl
private theorem half1292 : P200PureRanges.Between (fun i => check i = true) 1292 1296 := fun _ hl hu => checked_in_range verified1292 hl hu
theorem block1248 : P200PureRanges.Between (fun i => check i = true) 1248 1296 := (P200PureRanges.join (P200PureRanges.join (P200PureRanges.join half1248 (P200PureRanges.join half1252 half1256)) (P200PureRanges.join half1260 (P200PureRanges.join half1264 half1268))) (P200PureRanges.join (P200PureRanges.join half1272 (P200PureRanges.join half1276 half1280)) (P200PureRanges.join half1284 (P200PureRanges.join half1288 half1292))))
end P200.ArithmeticReturn.Pure
