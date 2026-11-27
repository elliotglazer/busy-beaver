module
public import P200PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P200.ArithmeticReturn.Pure
private theorem verified2400 : checkRange 2400 4 = true := rfl
private theorem half2400 : P200PureRanges.Between (fun i => check i = true) 2400 2404 := fun _ hl hu => checked_in_range verified2400 hl hu
private theorem verified2404 : checkRange 2404 4 = true := rfl
private theorem half2404 : P200PureRanges.Between (fun i => check i = true) 2404 2408 := fun _ hl hu => checked_in_range verified2404 hl hu
private theorem verified2408 : checkRange 2408 4 = true := rfl
private theorem half2408 : P200PureRanges.Between (fun i => check i = true) 2408 2412 := fun _ hl hu => checked_in_range verified2408 hl hu
private theorem verified2412 : checkRange 2412 4 = true := rfl
private theorem half2412 : P200PureRanges.Between (fun i => check i = true) 2412 2416 := fun _ hl hu => checked_in_range verified2412 hl hu
private theorem verified2416 : checkRange 2416 4 = true := rfl
private theorem half2416 : P200PureRanges.Between (fun i => check i = true) 2416 2420 := fun _ hl hu => checked_in_range verified2416 hl hu
private theorem verified2420 : checkRange 2420 4 = true := rfl
private theorem half2420 : P200PureRanges.Between (fun i => check i = true) 2420 2424 := fun _ hl hu => checked_in_range verified2420 hl hu
private theorem verified2424 : checkRange 2424 4 = true := rfl
private theorem half2424 : P200PureRanges.Between (fun i => check i = true) 2424 2428 := fun _ hl hu => checked_in_range verified2424 hl hu
private theorem verified2428 : checkRange 2428 4 = true := rfl
private theorem half2428 : P200PureRanges.Between (fun i => check i = true) 2428 2432 := fun _ hl hu => checked_in_range verified2428 hl hu
private theorem verified2432 : checkRange 2432 4 = true := rfl
private theorem half2432 : P200PureRanges.Between (fun i => check i = true) 2432 2436 := fun _ hl hu => checked_in_range verified2432 hl hu
private theorem verified2436 : checkRange 2436 4 = true := rfl
private theorem half2436 : P200PureRanges.Between (fun i => check i = true) 2436 2440 := fun _ hl hu => checked_in_range verified2436 hl hu
private theorem verified2440 : checkRange 2440 4 = true := rfl
private theorem half2440 : P200PureRanges.Between (fun i => check i = true) 2440 2444 := fun _ hl hu => checked_in_range verified2440 hl hu
private theorem verified2444 : checkRange 2444 4 = true := rfl
private theorem half2444 : P200PureRanges.Between (fun i => check i = true) 2444 2448 := fun _ hl hu => checked_in_range verified2444 hl hu
theorem block2400 : P200PureRanges.Between (fun i => check i = true) 2400 2448 := (P200PureRanges.join (P200PureRanges.join (P200PureRanges.join half2400 (P200PureRanges.join half2404 half2408)) (P200PureRanges.join half2412 (P200PureRanges.join half2416 half2420))) (P200PureRanges.join (P200PureRanges.join half2424 (P200PureRanges.join half2428 half2432)) (P200PureRanges.join half2436 (P200PureRanges.join half2440 half2444))))
end P200.ArithmeticReturn.Pure
