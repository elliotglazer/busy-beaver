module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified1440 : checkRange 1440 2 = true := rfl
private theorem half1440 : P199PureRanges.Between (fun i => check i = true) 1440 1442 := fun _ hl hu => checked_in_range verified1440 hl hu
private theorem verified1442 : checkRange 1442 2 = true := rfl
private theorem half1442 : P199PureRanges.Between (fun i => check i = true) 1442 1444 := fun _ hl hu => checked_in_range verified1442 hl hu
private theorem verified1444 : checkRange 1444 2 = true := rfl
private theorem half1444 : P199PureRanges.Between (fun i => check i = true) 1444 1446 := fun _ hl hu => checked_in_range verified1444 hl hu
private theorem verified1446 : checkRange 1446 2 = true := rfl
private theorem half1446 : P199PureRanges.Between (fun i => check i = true) 1446 1448 := fun _ hl hu => checked_in_range verified1446 hl hu
private theorem verified1448 : checkRange 1448 2 = true := rfl
private theorem half1448 : P199PureRanges.Between (fun i => check i = true) 1448 1450 := fun _ hl hu => checked_in_range verified1448 hl hu
private theorem verified1450 : checkRange 1450 2 = true := rfl
private theorem half1450 : P199PureRanges.Between (fun i => check i = true) 1450 1452 := fun _ hl hu => checked_in_range verified1450 hl hu
private theorem verified1452 : checkRange 1452 2 = true := rfl
private theorem half1452 : P199PureRanges.Between (fun i => check i = true) 1452 1454 := fun _ hl hu => checked_in_range verified1452 hl hu
private theorem verified1454 : checkRange 1454 2 = true := rfl
private theorem half1454 : P199PureRanges.Between (fun i => check i = true) 1454 1456 := fun _ hl hu => checked_in_range verified1454 hl hu
private theorem verified1456 : checkRange 1456 2 = true := rfl
private theorem half1456 : P199PureRanges.Between (fun i => check i = true) 1456 1458 := fun _ hl hu => checked_in_range verified1456 hl hu
private theorem verified1458 : checkRange 1458 2 = true := rfl
private theorem half1458 : P199PureRanges.Between (fun i => check i = true) 1458 1460 := fun _ hl hu => checked_in_range verified1458 hl hu
private theorem verified1460 : checkRange 1460 2 = true := rfl
private theorem half1460 : P199PureRanges.Between (fun i => check i = true) 1460 1462 := fun _ hl hu => checked_in_range verified1460 hl hu
private theorem verified1462 : checkRange 1462 2 = true := rfl
private theorem half1462 : P199PureRanges.Between (fun i => check i = true) 1462 1464 := fun _ hl hu => checked_in_range verified1462 hl hu
private theorem verified1464 : checkRange 1464 2 = true := rfl
private theorem half1464 : P199PureRanges.Between (fun i => check i = true) 1464 1466 := fun _ hl hu => checked_in_range verified1464 hl hu
private theorem verified1466 : checkRange 1466 2 = true := rfl
private theorem half1466 : P199PureRanges.Between (fun i => check i = true) 1466 1468 := fun _ hl hu => checked_in_range verified1466 hl hu
private theorem verified1468 : checkRange 1468 2 = true := rfl
private theorem half1468 : P199PureRanges.Between (fun i => check i = true) 1468 1470 := fun _ hl hu => checked_in_range verified1468 hl hu
private theorem verified1470 : checkRange 1470 2 = true := rfl
private theorem half1470 : P199PureRanges.Between (fun i => check i = true) 1470 1472 := fun _ hl hu => checked_in_range verified1470 hl hu
private theorem verified1472 : checkRange 1472 2 = true := rfl
private theorem half1472 : P199PureRanges.Between (fun i => check i = true) 1472 1474 := fun _ hl hu => checked_in_range verified1472 hl hu
private theorem verified1474 : checkRange 1474 2 = true := rfl
private theorem half1474 : P199PureRanges.Between (fun i => check i = true) 1474 1476 := fun _ hl hu => checked_in_range verified1474 hl hu
private theorem verified1476 : checkRange 1476 2 = true := rfl
private theorem half1476 : P199PureRanges.Between (fun i => check i = true) 1476 1478 := fun _ hl hu => checked_in_range verified1476 hl hu
private theorem verified1478 : checkRange 1478 2 = true := rfl
private theorem half1478 : P199PureRanges.Between (fun i => check i = true) 1478 1480 := fun _ hl hu => checked_in_range verified1478 hl hu
private theorem verified1480 : checkRange 1480 2 = true := rfl
private theorem half1480 : P199PureRanges.Between (fun i => check i = true) 1480 1482 := fun _ hl hu => checked_in_range verified1480 hl hu
private theorem verified1482 : checkRange 1482 2 = true := rfl
private theorem half1482 : P199PureRanges.Between (fun i => check i = true) 1482 1484 := fun _ hl hu => checked_in_range verified1482 hl hu
private theorem verified1484 : checkRange 1484 2 = true := rfl
private theorem half1484 : P199PureRanges.Between (fun i => check i = true) 1484 1486 := fun _ hl hu => checked_in_range verified1484 hl hu
private theorem verified1486 : checkRange 1486 2 = true := rfl
private theorem half1486 : P199PureRanges.Between (fun i => check i = true) 1486 1488 := fun _ hl hu => checked_in_range verified1486 hl hu
theorem block1440 : P199PureRanges.Between (fun i => check i = true) 1440 1488 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1440 (P199PureRanges.join half1442 half1444)) (P199PureRanges.join half1446 (P199PureRanges.join half1448 half1450))) (P199PureRanges.join (P199PureRanges.join half1452 (P199PureRanges.join half1454 half1456)) (P199PureRanges.join half1458 (P199PureRanges.join half1460 half1462)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1464 (P199PureRanges.join half1466 half1468)) (P199PureRanges.join half1470 (P199PureRanges.join half1472 half1474))) (P199PureRanges.join (P199PureRanges.join half1476 (P199PureRanges.join half1478 half1480)) (P199PureRanges.join half1482 (P199PureRanges.join half1484 half1486)))))
end P199.FiniteCarry.Pure
