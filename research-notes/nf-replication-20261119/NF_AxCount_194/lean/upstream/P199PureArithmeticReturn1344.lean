module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified1344 : checkRange 1344 4 = true := rfl
private theorem half1344 : P199PureRanges.Between (fun i => check i = true) 1344 1348 := fun _ hl hu => checked_in_range verified1344 hl hu
private theorem verified1348 : checkRange 1348 4 = true := rfl
private theorem half1348 : P199PureRanges.Between (fun i => check i = true) 1348 1352 := fun _ hl hu => checked_in_range verified1348 hl hu
private theorem verified1352 : checkRange 1352 4 = true := rfl
private theorem half1352 : P199PureRanges.Between (fun i => check i = true) 1352 1356 := fun _ hl hu => checked_in_range verified1352 hl hu
private theorem verified1356 : checkRange 1356 4 = true := rfl
private theorem half1356 : P199PureRanges.Between (fun i => check i = true) 1356 1360 := fun _ hl hu => checked_in_range verified1356 hl hu
private theorem verified1360 : checkRange 1360 4 = true := rfl
private theorem half1360 : P199PureRanges.Between (fun i => check i = true) 1360 1364 := fun _ hl hu => checked_in_range verified1360 hl hu
private theorem verified1364 : checkRange 1364 4 = true := rfl
private theorem half1364 : P199PureRanges.Between (fun i => check i = true) 1364 1368 := fun _ hl hu => checked_in_range verified1364 hl hu
private theorem verified1368 : checkRange 1368 4 = true := rfl
private theorem half1368 : P199PureRanges.Between (fun i => check i = true) 1368 1372 := fun _ hl hu => checked_in_range verified1368 hl hu
private theorem verified1372 : checkRange 1372 4 = true := rfl
private theorem half1372 : P199PureRanges.Between (fun i => check i = true) 1372 1376 := fun _ hl hu => checked_in_range verified1372 hl hu
private theorem verified1376 : checkRange 1376 4 = true := rfl
private theorem half1376 : P199PureRanges.Between (fun i => check i = true) 1376 1380 := fun _ hl hu => checked_in_range verified1376 hl hu
private theorem verified1380 : checkRange 1380 4 = true := rfl
private theorem half1380 : P199PureRanges.Between (fun i => check i = true) 1380 1384 := fun _ hl hu => checked_in_range verified1380 hl hu
private theorem verified1384 : checkRange 1384 4 = true := rfl
private theorem half1384 : P199PureRanges.Between (fun i => check i = true) 1384 1388 := fun _ hl hu => checked_in_range verified1384 hl hu
private theorem verified1388 : checkRange 1388 4 = true := rfl
private theorem half1388 : P199PureRanges.Between (fun i => check i = true) 1388 1392 := fun _ hl hu => checked_in_range verified1388 hl hu
theorem block1344 : P199PureRanges.Between (fun i => check i = true) 1344 1392 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1344 (P199PureRanges.join half1348 half1352)) (P199PureRanges.join half1356 (P199PureRanges.join half1360 half1364))) (P199PureRanges.join (P199PureRanges.join half1368 (P199PureRanges.join half1372 half1376)) (P199PureRanges.join half1380 (P199PureRanges.join half1384 half1388))))
end P199.ArithmeticReturn.Pure
