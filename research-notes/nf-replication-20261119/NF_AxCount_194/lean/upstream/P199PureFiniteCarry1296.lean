module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified1296 : checkRange 1296 2 = true := rfl
private theorem half1296 : P199PureRanges.Between (fun i => check i = true) 1296 1298 := fun _ hl hu => checked_in_range verified1296 hl hu
private theorem verified1298 : checkRange 1298 2 = true := rfl
private theorem half1298 : P199PureRanges.Between (fun i => check i = true) 1298 1300 := fun _ hl hu => checked_in_range verified1298 hl hu
private theorem verified1300 : checkRange 1300 2 = true := rfl
private theorem half1300 : P199PureRanges.Between (fun i => check i = true) 1300 1302 := fun _ hl hu => checked_in_range verified1300 hl hu
private theorem verified1302 : checkRange 1302 2 = true := rfl
private theorem half1302 : P199PureRanges.Between (fun i => check i = true) 1302 1304 := fun _ hl hu => checked_in_range verified1302 hl hu
private theorem verified1304 : checkRange 1304 2 = true := rfl
private theorem half1304 : P199PureRanges.Between (fun i => check i = true) 1304 1306 := fun _ hl hu => checked_in_range verified1304 hl hu
private theorem verified1306 : checkRange 1306 2 = true := rfl
private theorem half1306 : P199PureRanges.Between (fun i => check i = true) 1306 1308 := fun _ hl hu => checked_in_range verified1306 hl hu
private theorem verified1308 : checkRange 1308 2 = true := rfl
private theorem half1308 : P199PureRanges.Between (fun i => check i = true) 1308 1310 := fun _ hl hu => checked_in_range verified1308 hl hu
private theorem verified1310 : checkRange 1310 2 = true := rfl
private theorem half1310 : P199PureRanges.Between (fun i => check i = true) 1310 1312 := fun _ hl hu => checked_in_range verified1310 hl hu
private theorem verified1312 : checkRange 1312 2 = true := rfl
private theorem half1312 : P199PureRanges.Between (fun i => check i = true) 1312 1314 := fun _ hl hu => checked_in_range verified1312 hl hu
private theorem verified1314 : checkRange 1314 2 = true := rfl
private theorem half1314 : P199PureRanges.Between (fun i => check i = true) 1314 1316 := fun _ hl hu => checked_in_range verified1314 hl hu
private theorem verified1316 : checkRange 1316 2 = true := rfl
private theorem half1316 : P199PureRanges.Between (fun i => check i = true) 1316 1318 := fun _ hl hu => checked_in_range verified1316 hl hu
private theorem verified1318 : checkRange 1318 2 = true := rfl
private theorem half1318 : P199PureRanges.Between (fun i => check i = true) 1318 1320 := fun _ hl hu => checked_in_range verified1318 hl hu
private theorem verified1320 : checkRange 1320 2 = true := rfl
private theorem half1320 : P199PureRanges.Between (fun i => check i = true) 1320 1322 := fun _ hl hu => checked_in_range verified1320 hl hu
private theorem verified1322 : checkRange 1322 2 = true := rfl
private theorem half1322 : P199PureRanges.Between (fun i => check i = true) 1322 1324 := fun _ hl hu => checked_in_range verified1322 hl hu
private theorem verified1324 : checkRange 1324 2 = true := rfl
private theorem half1324 : P199PureRanges.Between (fun i => check i = true) 1324 1326 := fun _ hl hu => checked_in_range verified1324 hl hu
private theorem verified1326 : checkRange 1326 2 = true := rfl
private theorem half1326 : P199PureRanges.Between (fun i => check i = true) 1326 1328 := fun _ hl hu => checked_in_range verified1326 hl hu
private theorem verified1328 : checkRange 1328 2 = true := rfl
private theorem half1328 : P199PureRanges.Between (fun i => check i = true) 1328 1330 := fun _ hl hu => checked_in_range verified1328 hl hu
private theorem verified1330 : checkRange 1330 2 = true := rfl
private theorem half1330 : P199PureRanges.Between (fun i => check i = true) 1330 1332 := fun _ hl hu => checked_in_range verified1330 hl hu
private theorem verified1332 : checkRange 1332 2 = true := rfl
private theorem half1332 : P199PureRanges.Between (fun i => check i = true) 1332 1334 := fun _ hl hu => checked_in_range verified1332 hl hu
private theorem verified1334 : checkRange 1334 2 = true := rfl
private theorem half1334 : P199PureRanges.Between (fun i => check i = true) 1334 1336 := fun _ hl hu => checked_in_range verified1334 hl hu
private theorem verified1336 : checkRange 1336 2 = true := rfl
private theorem half1336 : P199PureRanges.Between (fun i => check i = true) 1336 1338 := fun _ hl hu => checked_in_range verified1336 hl hu
private theorem verified1338 : checkRange 1338 2 = true := rfl
private theorem half1338 : P199PureRanges.Between (fun i => check i = true) 1338 1340 := fun _ hl hu => checked_in_range verified1338 hl hu
private theorem verified1340 : checkRange 1340 2 = true := rfl
private theorem half1340 : P199PureRanges.Between (fun i => check i = true) 1340 1342 := fun _ hl hu => checked_in_range verified1340 hl hu
private theorem verified1342 : checkRange 1342 2 = true := rfl
private theorem half1342 : P199PureRanges.Between (fun i => check i = true) 1342 1344 := fun _ hl hu => checked_in_range verified1342 hl hu
theorem block1296 : P199PureRanges.Between (fun i => check i = true) 1296 1344 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1296 (P199PureRanges.join half1298 half1300)) (P199PureRanges.join half1302 (P199PureRanges.join half1304 half1306))) (P199PureRanges.join (P199PureRanges.join half1308 (P199PureRanges.join half1310 half1312)) (P199PureRanges.join half1314 (P199PureRanges.join half1316 half1318)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1320 (P199PureRanges.join half1322 half1324)) (P199PureRanges.join half1326 (P199PureRanges.join half1328 half1330))) (P199PureRanges.join (P199PureRanges.join half1332 (P199PureRanges.join half1334 half1336)) (P199PureRanges.join half1338 (P199PureRanges.join half1340 half1342)))))
end P199.FiniteCarry.Pure
