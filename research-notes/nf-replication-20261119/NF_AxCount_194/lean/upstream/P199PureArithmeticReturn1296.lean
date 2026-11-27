module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified1296 : checkRange 1296 4 = true := rfl
private theorem half1296 : P199PureRanges.Between (fun i => check i = true) 1296 1300 := fun _ hl hu => checked_in_range verified1296 hl hu
private theorem verified1300 : checkRange 1300 4 = true := rfl
private theorem half1300 : P199PureRanges.Between (fun i => check i = true) 1300 1304 := fun _ hl hu => checked_in_range verified1300 hl hu
private theorem verified1304 : checkRange 1304 4 = true := rfl
private theorem half1304 : P199PureRanges.Between (fun i => check i = true) 1304 1308 := fun _ hl hu => checked_in_range verified1304 hl hu
private theorem verified1308 : checkRange 1308 4 = true := rfl
private theorem half1308 : P199PureRanges.Between (fun i => check i = true) 1308 1312 := fun _ hl hu => checked_in_range verified1308 hl hu
private theorem verified1312 : checkRange 1312 4 = true := rfl
private theorem half1312 : P199PureRanges.Between (fun i => check i = true) 1312 1316 := fun _ hl hu => checked_in_range verified1312 hl hu
private theorem verified1316 : checkRange 1316 4 = true := rfl
private theorem half1316 : P199PureRanges.Between (fun i => check i = true) 1316 1320 := fun _ hl hu => checked_in_range verified1316 hl hu
private theorem verified1320 : checkRange 1320 4 = true := rfl
private theorem half1320 : P199PureRanges.Between (fun i => check i = true) 1320 1324 := fun _ hl hu => checked_in_range verified1320 hl hu
private theorem verified1324 : checkRange 1324 4 = true := rfl
private theorem half1324 : P199PureRanges.Between (fun i => check i = true) 1324 1328 := fun _ hl hu => checked_in_range verified1324 hl hu
private theorem verified1328 : checkRange 1328 4 = true := rfl
private theorem half1328 : P199PureRanges.Between (fun i => check i = true) 1328 1332 := fun _ hl hu => checked_in_range verified1328 hl hu
private theorem verified1332 : checkRange 1332 4 = true := rfl
private theorem half1332 : P199PureRanges.Between (fun i => check i = true) 1332 1336 := fun _ hl hu => checked_in_range verified1332 hl hu
private theorem verified1336 : checkRange 1336 4 = true := rfl
private theorem half1336 : P199PureRanges.Between (fun i => check i = true) 1336 1340 := fun _ hl hu => checked_in_range verified1336 hl hu
private theorem verified1340 : checkRange 1340 4 = true := rfl
private theorem half1340 : P199PureRanges.Between (fun i => check i = true) 1340 1344 := fun _ hl hu => checked_in_range verified1340 hl hu
theorem block1296 : P199PureRanges.Between (fun i => check i = true) 1296 1344 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1296 (P199PureRanges.join half1300 half1304)) (P199PureRanges.join half1308 (P199PureRanges.join half1312 half1316))) (P199PureRanges.join (P199PureRanges.join half1320 (P199PureRanges.join half1324 half1328)) (P199PureRanges.join half1332 (P199PureRanges.join half1336 half1340))))
end P199.ArithmeticReturn.Pure
