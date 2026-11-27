module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified2016 : checkRange 2016 2 = true := rfl
private theorem half2016 : P199PureRanges.Between (fun i => check i = true) 2016 2018 := fun _ hl hu => checked_in_range verified2016 hl hu
private theorem verified2018 : checkRange 2018 2 = true := rfl
private theorem half2018 : P199PureRanges.Between (fun i => check i = true) 2018 2020 := fun _ hl hu => checked_in_range verified2018 hl hu
private theorem verified2020 : checkRange 2020 2 = true := rfl
private theorem half2020 : P199PureRanges.Between (fun i => check i = true) 2020 2022 := fun _ hl hu => checked_in_range verified2020 hl hu
private theorem verified2022 : checkRange 2022 2 = true := rfl
private theorem half2022 : P199PureRanges.Between (fun i => check i = true) 2022 2024 := fun _ hl hu => checked_in_range verified2022 hl hu
private theorem verified2024 : checkRange 2024 2 = true := rfl
private theorem half2024 : P199PureRanges.Between (fun i => check i = true) 2024 2026 := fun _ hl hu => checked_in_range verified2024 hl hu
private theorem verified2026 : checkRange 2026 2 = true := rfl
private theorem half2026 : P199PureRanges.Between (fun i => check i = true) 2026 2028 := fun _ hl hu => checked_in_range verified2026 hl hu
private theorem verified2028 : checkRange 2028 2 = true := rfl
private theorem half2028 : P199PureRanges.Between (fun i => check i = true) 2028 2030 := fun _ hl hu => checked_in_range verified2028 hl hu
private theorem verified2030 : checkRange 2030 2 = true := rfl
private theorem half2030 : P199PureRanges.Between (fun i => check i = true) 2030 2032 := fun _ hl hu => checked_in_range verified2030 hl hu
private theorem verified2032 : checkRange 2032 2 = true := rfl
private theorem half2032 : P199PureRanges.Between (fun i => check i = true) 2032 2034 := fun _ hl hu => checked_in_range verified2032 hl hu
private theorem verified2034 : checkRange 2034 2 = true := rfl
private theorem half2034 : P199PureRanges.Between (fun i => check i = true) 2034 2036 := fun _ hl hu => checked_in_range verified2034 hl hu
private theorem verified2036 : checkRange 2036 2 = true := rfl
private theorem half2036 : P199PureRanges.Between (fun i => check i = true) 2036 2038 := fun _ hl hu => checked_in_range verified2036 hl hu
private theorem verified2038 : checkRange 2038 2 = true := rfl
private theorem half2038 : P199PureRanges.Between (fun i => check i = true) 2038 2040 := fun _ hl hu => checked_in_range verified2038 hl hu
private theorem verified2040 : checkRange 2040 2 = true := rfl
private theorem half2040 : P199PureRanges.Between (fun i => check i = true) 2040 2042 := fun _ hl hu => checked_in_range verified2040 hl hu
private theorem verified2042 : checkRange 2042 2 = true := rfl
private theorem half2042 : P199PureRanges.Between (fun i => check i = true) 2042 2044 := fun _ hl hu => checked_in_range verified2042 hl hu
private theorem verified2044 : checkRange 2044 2 = true := rfl
private theorem half2044 : P199PureRanges.Between (fun i => check i = true) 2044 2046 := fun _ hl hu => checked_in_range verified2044 hl hu
private theorem verified2046 : checkRange 2046 2 = true := rfl
private theorem half2046 : P199PureRanges.Between (fun i => check i = true) 2046 2048 := fun _ hl hu => checked_in_range verified2046 hl hu
private theorem verified2048 : checkRange 2048 2 = true := rfl
private theorem half2048 : P199PureRanges.Between (fun i => check i = true) 2048 2050 := fun _ hl hu => checked_in_range verified2048 hl hu
private theorem verified2050 : checkRange 2050 2 = true := rfl
private theorem half2050 : P199PureRanges.Between (fun i => check i = true) 2050 2052 := fun _ hl hu => checked_in_range verified2050 hl hu
private theorem verified2052 : checkRange 2052 2 = true := rfl
private theorem half2052 : P199PureRanges.Between (fun i => check i = true) 2052 2054 := fun _ hl hu => checked_in_range verified2052 hl hu
private theorem verified2054 : checkRange 2054 2 = true := rfl
private theorem half2054 : P199PureRanges.Between (fun i => check i = true) 2054 2056 := fun _ hl hu => checked_in_range verified2054 hl hu
private theorem verified2056 : checkRange 2056 2 = true := rfl
private theorem half2056 : P199PureRanges.Between (fun i => check i = true) 2056 2058 := fun _ hl hu => checked_in_range verified2056 hl hu
private theorem verified2058 : checkRange 2058 2 = true := rfl
private theorem half2058 : P199PureRanges.Between (fun i => check i = true) 2058 2060 := fun _ hl hu => checked_in_range verified2058 hl hu
private theorem verified2060 : checkRange 2060 2 = true := rfl
private theorem half2060 : P199PureRanges.Between (fun i => check i = true) 2060 2062 := fun _ hl hu => checked_in_range verified2060 hl hu
private theorem verified2062 : checkRange 2062 2 = true := rfl
private theorem half2062 : P199PureRanges.Between (fun i => check i = true) 2062 2064 := fun _ hl hu => checked_in_range verified2062 hl hu
theorem block2016 : P199PureRanges.Between (fun i => check i = true) 2016 2064 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2016 (P199PureRanges.join half2018 half2020)) (P199PureRanges.join half2022 (P199PureRanges.join half2024 half2026))) (P199PureRanges.join (P199PureRanges.join half2028 (P199PureRanges.join half2030 half2032)) (P199PureRanges.join half2034 (P199PureRanges.join half2036 half2038)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2040 (P199PureRanges.join half2042 half2044)) (P199PureRanges.join half2046 (P199PureRanges.join half2048 half2050))) (P199PureRanges.join (P199PureRanges.join half2052 (P199PureRanges.join half2054 half2056)) (P199PureRanges.join half2058 (P199PureRanges.join half2060 half2062)))))
end P199.FiniteCarry.Pure
