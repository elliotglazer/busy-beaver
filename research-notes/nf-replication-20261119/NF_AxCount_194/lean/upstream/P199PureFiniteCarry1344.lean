module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified1344 : checkRange 1344 2 = true := rfl
private theorem half1344 : P199PureRanges.Between (fun i => check i = true) 1344 1346 := fun _ hl hu => checked_in_range verified1344 hl hu
private theorem verified1346 : checkRange 1346 2 = true := rfl
private theorem half1346 : P199PureRanges.Between (fun i => check i = true) 1346 1348 := fun _ hl hu => checked_in_range verified1346 hl hu
private theorem verified1348 : checkRange 1348 2 = true := rfl
private theorem half1348 : P199PureRanges.Between (fun i => check i = true) 1348 1350 := fun _ hl hu => checked_in_range verified1348 hl hu
private theorem verified1350 : checkRange 1350 2 = true := rfl
private theorem half1350 : P199PureRanges.Between (fun i => check i = true) 1350 1352 := fun _ hl hu => checked_in_range verified1350 hl hu
private theorem verified1352 : checkRange 1352 2 = true := rfl
private theorem half1352 : P199PureRanges.Between (fun i => check i = true) 1352 1354 := fun _ hl hu => checked_in_range verified1352 hl hu
private theorem verified1354 : checkRange 1354 2 = true := rfl
private theorem half1354 : P199PureRanges.Between (fun i => check i = true) 1354 1356 := fun _ hl hu => checked_in_range verified1354 hl hu
private theorem verified1356 : checkRange 1356 2 = true := rfl
private theorem half1356 : P199PureRanges.Between (fun i => check i = true) 1356 1358 := fun _ hl hu => checked_in_range verified1356 hl hu
private theorem verified1358 : checkRange 1358 2 = true := rfl
private theorem half1358 : P199PureRanges.Between (fun i => check i = true) 1358 1360 := fun _ hl hu => checked_in_range verified1358 hl hu
private theorem verified1360 : checkRange 1360 2 = true := rfl
private theorem half1360 : P199PureRanges.Between (fun i => check i = true) 1360 1362 := fun _ hl hu => checked_in_range verified1360 hl hu
private theorem verified1362 : checkRange 1362 2 = true := rfl
private theorem half1362 : P199PureRanges.Between (fun i => check i = true) 1362 1364 := fun _ hl hu => checked_in_range verified1362 hl hu
private theorem verified1364 : checkRange 1364 2 = true := rfl
private theorem half1364 : P199PureRanges.Between (fun i => check i = true) 1364 1366 := fun _ hl hu => checked_in_range verified1364 hl hu
private theorem verified1366 : checkRange 1366 2 = true := rfl
private theorem half1366 : P199PureRanges.Between (fun i => check i = true) 1366 1368 := fun _ hl hu => checked_in_range verified1366 hl hu
private theorem verified1368 : checkRange 1368 2 = true := rfl
private theorem half1368 : P199PureRanges.Between (fun i => check i = true) 1368 1370 := fun _ hl hu => checked_in_range verified1368 hl hu
private theorem verified1370 : checkRange 1370 2 = true := rfl
private theorem half1370 : P199PureRanges.Between (fun i => check i = true) 1370 1372 := fun _ hl hu => checked_in_range verified1370 hl hu
private theorem verified1372 : checkRange 1372 2 = true := rfl
private theorem half1372 : P199PureRanges.Between (fun i => check i = true) 1372 1374 := fun _ hl hu => checked_in_range verified1372 hl hu
private theorem verified1374 : checkRange 1374 2 = true := rfl
private theorem half1374 : P199PureRanges.Between (fun i => check i = true) 1374 1376 := fun _ hl hu => checked_in_range verified1374 hl hu
private theorem verified1376 : checkRange 1376 2 = true := rfl
private theorem half1376 : P199PureRanges.Between (fun i => check i = true) 1376 1378 := fun _ hl hu => checked_in_range verified1376 hl hu
private theorem verified1378 : checkRange 1378 2 = true := rfl
private theorem half1378 : P199PureRanges.Between (fun i => check i = true) 1378 1380 := fun _ hl hu => checked_in_range verified1378 hl hu
private theorem verified1380 : checkRange 1380 2 = true := rfl
private theorem half1380 : P199PureRanges.Between (fun i => check i = true) 1380 1382 := fun _ hl hu => checked_in_range verified1380 hl hu
private theorem verified1382 : checkRange 1382 2 = true := rfl
private theorem half1382 : P199PureRanges.Between (fun i => check i = true) 1382 1384 := fun _ hl hu => checked_in_range verified1382 hl hu
private theorem verified1384 : checkRange 1384 2 = true := rfl
private theorem half1384 : P199PureRanges.Between (fun i => check i = true) 1384 1386 := fun _ hl hu => checked_in_range verified1384 hl hu
private theorem verified1386 : checkRange 1386 2 = true := rfl
private theorem half1386 : P199PureRanges.Between (fun i => check i = true) 1386 1388 := fun _ hl hu => checked_in_range verified1386 hl hu
private theorem verified1388 : checkRange 1388 2 = true := rfl
private theorem half1388 : P199PureRanges.Between (fun i => check i = true) 1388 1390 := fun _ hl hu => checked_in_range verified1388 hl hu
private theorem verified1390 : checkRange 1390 2 = true := rfl
private theorem half1390 : P199PureRanges.Between (fun i => check i = true) 1390 1392 := fun _ hl hu => checked_in_range verified1390 hl hu
theorem block1344 : P199PureRanges.Between (fun i => check i = true) 1344 1392 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1344 (P199PureRanges.join half1346 half1348)) (P199PureRanges.join half1350 (P199PureRanges.join half1352 half1354))) (P199PureRanges.join (P199PureRanges.join half1356 (P199PureRanges.join half1358 half1360)) (P199PureRanges.join half1362 (P199PureRanges.join half1364 half1366)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1368 (P199PureRanges.join half1370 half1372)) (P199PureRanges.join half1374 (P199PureRanges.join half1376 half1378))) (P199PureRanges.join (P199PureRanges.join half1380 (P199PureRanges.join half1382 half1384)) (P199PureRanges.join half1386 (P199PureRanges.join half1388 half1390)))))
end P199.FiniteCarry.Pure
