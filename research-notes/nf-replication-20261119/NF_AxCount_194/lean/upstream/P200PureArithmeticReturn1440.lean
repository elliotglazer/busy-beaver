module
public import P200PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P200.ArithmeticReturn.Pure
private theorem verified1440 : checkRange 1440 4 = true := rfl
private theorem half1440 : P200PureRanges.Between (fun i => check i = true) 1440 1444 := fun _ hl hu => checked_in_range verified1440 hl hu
private theorem verified1444 : checkRange 1444 4 = true := rfl
private theorem half1444 : P200PureRanges.Between (fun i => check i = true) 1444 1448 := fun _ hl hu => checked_in_range verified1444 hl hu
private theorem verified1448 : checkRange 1448 4 = true := rfl
private theorem half1448 : P200PureRanges.Between (fun i => check i = true) 1448 1452 := fun _ hl hu => checked_in_range verified1448 hl hu
private theorem verified1452 : checkRange 1452 4 = true := rfl
private theorem half1452 : P200PureRanges.Between (fun i => check i = true) 1452 1456 := fun _ hl hu => checked_in_range verified1452 hl hu
private theorem verified1456 : checkRange 1456 4 = true := rfl
private theorem half1456 : P200PureRanges.Between (fun i => check i = true) 1456 1460 := fun _ hl hu => checked_in_range verified1456 hl hu
private theorem verified1460 : checkRange 1460 4 = true := rfl
private theorem half1460 : P200PureRanges.Between (fun i => check i = true) 1460 1464 := fun _ hl hu => checked_in_range verified1460 hl hu
private theorem verified1464 : checkRange 1464 4 = true := rfl
private theorem half1464 : P200PureRanges.Between (fun i => check i = true) 1464 1468 := fun _ hl hu => checked_in_range verified1464 hl hu
private theorem verified1468 : checkRange 1468 4 = true := rfl
private theorem half1468 : P200PureRanges.Between (fun i => check i = true) 1468 1472 := fun _ hl hu => checked_in_range verified1468 hl hu
private theorem verified1472 : checkRange 1472 4 = true := rfl
private theorem half1472 : P200PureRanges.Between (fun i => check i = true) 1472 1476 := fun _ hl hu => checked_in_range verified1472 hl hu
private theorem verified1476 : checkRange 1476 4 = true := rfl
private theorem half1476 : P200PureRanges.Between (fun i => check i = true) 1476 1480 := fun _ hl hu => checked_in_range verified1476 hl hu
private theorem verified1480 : checkRange 1480 4 = true := rfl
private theorem half1480 : P200PureRanges.Between (fun i => check i = true) 1480 1484 := fun _ hl hu => checked_in_range verified1480 hl hu
private theorem verified1484 : checkRange 1484 4 = true := rfl
private theorem half1484 : P200PureRanges.Between (fun i => check i = true) 1484 1488 := fun _ hl hu => checked_in_range verified1484 hl hu
theorem block1440 : P200PureRanges.Between (fun i => check i = true) 1440 1488 := (P200PureRanges.join (P200PureRanges.join (P200PureRanges.join half1440 (P200PureRanges.join half1444 half1448)) (P200PureRanges.join half1452 (P200PureRanges.join half1456 half1460))) (P200PureRanges.join (P200PureRanges.join half1464 (P200PureRanges.join half1468 half1472)) (P200PureRanges.join half1476 (P200PureRanges.join half1480 half1484))))
end P200.ArithmeticReturn.Pure
