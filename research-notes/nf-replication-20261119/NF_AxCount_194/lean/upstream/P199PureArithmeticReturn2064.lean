module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified2064 : checkRange 2064 4 = true := rfl
private theorem half2064 : P199PureRanges.Between (fun i => check i = true) 2064 2068 := fun _ hl hu => checked_in_range verified2064 hl hu
private theorem verified2068 : checkRange 2068 4 = true := rfl
private theorem half2068 : P199PureRanges.Between (fun i => check i = true) 2068 2072 := fun _ hl hu => checked_in_range verified2068 hl hu
private theorem verified2072 : checkRange 2072 4 = true := rfl
private theorem half2072 : P199PureRanges.Between (fun i => check i = true) 2072 2076 := fun _ hl hu => checked_in_range verified2072 hl hu
private theorem verified2076 : checkRange 2076 4 = true := rfl
private theorem half2076 : P199PureRanges.Between (fun i => check i = true) 2076 2080 := fun _ hl hu => checked_in_range verified2076 hl hu
private theorem verified2080 : checkRange 2080 4 = true := rfl
private theorem half2080 : P199PureRanges.Between (fun i => check i = true) 2080 2084 := fun _ hl hu => checked_in_range verified2080 hl hu
private theorem verified2084 : checkRange 2084 4 = true := rfl
private theorem half2084 : P199PureRanges.Between (fun i => check i = true) 2084 2088 := fun _ hl hu => checked_in_range verified2084 hl hu
private theorem verified2088 : checkRange 2088 4 = true := rfl
private theorem half2088 : P199PureRanges.Between (fun i => check i = true) 2088 2092 := fun _ hl hu => checked_in_range verified2088 hl hu
private theorem verified2092 : checkRange 2092 4 = true := rfl
private theorem half2092 : P199PureRanges.Between (fun i => check i = true) 2092 2096 := fun _ hl hu => checked_in_range verified2092 hl hu
private theorem verified2096 : checkRange 2096 4 = true := rfl
private theorem half2096 : P199PureRanges.Between (fun i => check i = true) 2096 2100 := fun _ hl hu => checked_in_range verified2096 hl hu
private theorem verified2100 : checkRange 2100 4 = true := rfl
private theorem half2100 : P199PureRanges.Between (fun i => check i = true) 2100 2104 := fun _ hl hu => checked_in_range verified2100 hl hu
private theorem verified2104 : checkRange 2104 4 = true := rfl
private theorem half2104 : P199PureRanges.Between (fun i => check i = true) 2104 2108 := fun _ hl hu => checked_in_range verified2104 hl hu
private theorem verified2108 : checkRange 2108 4 = true := rfl
private theorem half2108 : P199PureRanges.Between (fun i => check i = true) 2108 2112 := fun _ hl hu => checked_in_range verified2108 hl hu
theorem block2064 : P199PureRanges.Between (fun i => check i = true) 2064 2112 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2064 (P199PureRanges.join half2068 half2072)) (P199PureRanges.join half2076 (P199PureRanges.join half2080 half2084))) (P199PureRanges.join (P199PureRanges.join half2088 (P199PureRanges.join half2092 half2096)) (P199PureRanges.join half2100 (P199PureRanges.join half2104 half2108))))
end P199.ArithmeticReturn.Pure
