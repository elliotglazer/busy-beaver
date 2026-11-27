module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified2016 : checkRange 2016 4 = true := rfl
private theorem half2016 : P199PureRanges.Between (fun i => check i = true) 2016 2020 := fun _ hl hu => checked_in_range verified2016 hl hu
private theorem verified2020 : checkRange 2020 4 = true := rfl
private theorem half2020 : P199PureRanges.Between (fun i => check i = true) 2020 2024 := fun _ hl hu => checked_in_range verified2020 hl hu
private theorem verified2024 : checkRange 2024 4 = true := rfl
private theorem half2024 : P199PureRanges.Between (fun i => check i = true) 2024 2028 := fun _ hl hu => checked_in_range verified2024 hl hu
private theorem verified2028 : checkRange 2028 4 = true := rfl
private theorem half2028 : P199PureRanges.Between (fun i => check i = true) 2028 2032 := fun _ hl hu => checked_in_range verified2028 hl hu
private theorem verified2032 : checkRange 2032 4 = true := rfl
private theorem half2032 : P199PureRanges.Between (fun i => check i = true) 2032 2036 := fun _ hl hu => checked_in_range verified2032 hl hu
private theorem verified2036 : checkRange 2036 4 = true := rfl
private theorem half2036 : P199PureRanges.Between (fun i => check i = true) 2036 2040 := fun _ hl hu => checked_in_range verified2036 hl hu
private theorem verified2040 : checkRange 2040 4 = true := rfl
private theorem half2040 : P199PureRanges.Between (fun i => check i = true) 2040 2044 := fun _ hl hu => checked_in_range verified2040 hl hu
private theorem verified2044 : checkRange 2044 4 = true := rfl
private theorem half2044 : P199PureRanges.Between (fun i => check i = true) 2044 2048 := fun _ hl hu => checked_in_range verified2044 hl hu
private theorem verified2048 : checkRange 2048 4 = true := rfl
private theorem half2048 : P199PureRanges.Between (fun i => check i = true) 2048 2052 := fun _ hl hu => checked_in_range verified2048 hl hu
private theorem verified2052 : checkRange 2052 4 = true := rfl
private theorem half2052 : P199PureRanges.Between (fun i => check i = true) 2052 2056 := fun _ hl hu => checked_in_range verified2052 hl hu
private theorem verified2056 : checkRange 2056 4 = true := rfl
private theorem half2056 : P199PureRanges.Between (fun i => check i = true) 2056 2060 := fun _ hl hu => checked_in_range verified2056 hl hu
private theorem verified2060 : checkRange 2060 4 = true := rfl
private theorem half2060 : P199PureRanges.Between (fun i => check i = true) 2060 2064 := fun _ hl hu => checked_in_range verified2060 hl hu
theorem block2016 : P199PureRanges.Between (fun i => check i = true) 2016 2064 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2016 (P199PureRanges.join half2020 half2024)) (P199PureRanges.join half2028 (P199PureRanges.join half2032 half2036))) (P199PureRanges.join (P199PureRanges.join half2040 (P199PureRanges.join half2044 half2048)) (P199PureRanges.join half2052 (P199PureRanges.join half2056 half2060))))
end P199.ArithmeticReturn.Pure
