module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified2112 : checkRange 2112 2 = true := rfl
private theorem half2112 : P199PureRanges.Between (fun i => check i = true) 2112 2114 := fun _ hl hu => checked_in_range verified2112 hl hu
private theorem verified2114 : checkRange 2114 2 = true := rfl
private theorem half2114 : P199PureRanges.Between (fun i => check i = true) 2114 2116 := fun _ hl hu => checked_in_range verified2114 hl hu
private theorem verified2116 : checkRange 2116 2 = true := rfl
private theorem half2116 : P199PureRanges.Between (fun i => check i = true) 2116 2118 := fun _ hl hu => checked_in_range verified2116 hl hu
private theorem verified2118 : checkRange 2118 2 = true := rfl
private theorem half2118 : P199PureRanges.Between (fun i => check i = true) 2118 2120 := fun _ hl hu => checked_in_range verified2118 hl hu
private theorem verified2120 : checkRange 2120 2 = true := rfl
private theorem half2120 : P199PureRanges.Between (fun i => check i = true) 2120 2122 := fun _ hl hu => checked_in_range verified2120 hl hu
private theorem verified2122 : checkRange 2122 2 = true := rfl
private theorem half2122 : P199PureRanges.Between (fun i => check i = true) 2122 2124 := fun _ hl hu => checked_in_range verified2122 hl hu
private theorem verified2124 : checkRange 2124 2 = true := rfl
private theorem half2124 : P199PureRanges.Between (fun i => check i = true) 2124 2126 := fun _ hl hu => checked_in_range verified2124 hl hu
private theorem verified2126 : checkRange 2126 2 = true := rfl
private theorem half2126 : P199PureRanges.Between (fun i => check i = true) 2126 2128 := fun _ hl hu => checked_in_range verified2126 hl hu
private theorem verified2128 : checkRange 2128 2 = true := rfl
private theorem half2128 : P199PureRanges.Between (fun i => check i = true) 2128 2130 := fun _ hl hu => checked_in_range verified2128 hl hu
private theorem verified2130 : checkRange 2130 2 = true := rfl
private theorem half2130 : P199PureRanges.Between (fun i => check i = true) 2130 2132 := fun _ hl hu => checked_in_range verified2130 hl hu
private theorem verified2132 : checkRange 2132 2 = true := rfl
private theorem half2132 : P199PureRanges.Between (fun i => check i = true) 2132 2134 := fun _ hl hu => checked_in_range verified2132 hl hu
private theorem verified2134 : checkRange 2134 2 = true := rfl
private theorem half2134 : P199PureRanges.Between (fun i => check i = true) 2134 2136 := fun _ hl hu => checked_in_range verified2134 hl hu
private theorem verified2136 : checkRange 2136 2 = true := rfl
private theorem half2136 : P199PureRanges.Between (fun i => check i = true) 2136 2138 := fun _ hl hu => checked_in_range verified2136 hl hu
private theorem verified2138 : checkRange 2138 2 = true := rfl
private theorem half2138 : P199PureRanges.Between (fun i => check i = true) 2138 2140 := fun _ hl hu => checked_in_range verified2138 hl hu
private theorem verified2140 : checkRange 2140 2 = true := rfl
private theorem half2140 : P199PureRanges.Between (fun i => check i = true) 2140 2142 := fun _ hl hu => checked_in_range verified2140 hl hu
private theorem verified2142 : checkRange 2142 2 = true := rfl
private theorem half2142 : P199PureRanges.Between (fun i => check i = true) 2142 2144 := fun _ hl hu => checked_in_range verified2142 hl hu
private theorem verified2144 : checkRange 2144 2 = true := rfl
private theorem half2144 : P199PureRanges.Between (fun i => check i = true) 2144 2146 := fun _ hl hu => checked_in_range verified2144 hl hu
private theorem verified2146 : checkRange 2146 2 = true := rfl
private theorem half2146 : P199PureRanges.Between (fun i => check i = true) 2146 2148 := fun _ hl hu => checked_in_range verified2146 hl hu
private theorem verified2148 : checkRange 2148 2 = true := rfl
private theorem half2148 : P199PureRanges.Between (fun i => check i = true) 2148 2150 := fun _ hl hu => checked_in_range verified2148 hl hu
private theorem verified2150 : checkRange 2150 2 = true := rfl
private theorem half2150 : P199PureRanges.Between (fun i => check i = true) 2150 2152 := fun _ hl hu => checked_in_range verified2150 hl hu
private theorem verified2152 : checkRange 2152 2 = true := rfl
private theorem half2152 : P199PureRanges.Between (fun i => check i = true) 2152 2154 := fun _ hl hu => checked_in_range verified2152 hl hu
private theorem verified2154 : checkRange 2154 2 = true := rfl
private theorem half2154 : P199PureRanges.Between (fun i => check i = true) 2154 2156 := fun _ hl hu => checked_in_range verified2154 hl hu
private theorem verified2156 : checkRange 2156 2 = true := rfl
private theorem half2156 : P199PureRanges.Between (fun i => check i = true) 2156 2158 := fun _ hl hu => checked_in_range verified2156 hl hu
private theorem verified2158 : checkRange 2158 2 = true := rfl
private theorem half2158 : P199PureRanges.Between (fun i => check i = true) 2158 2160 := fun _ hl hu => checked_in_range verified2158 hl hu
theorem block2112 : P199PureRanges.Between (fun i => check i = true) 2112 2160 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2112 (P199PureRanges.join half2114 half2116)) (P199PureRanges.join half2118 (P199PureRanges.join half2120 half2122))) (P199PureRanges.join (P199PureRanges.join half2124 (P199PureRanges.join half2126 half2128)) (P199PureRanges.join half2130 (P199PureRanges.join half2132 half2134)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half2136 (P199PureRanges.join half2138 half2140)) (P199PureRanges.join half2142 (P199PureRanges.join half2144 half2146))) (P199PureRanges.join (P199PureRanges.join half2148 (P199PureRanges.join half2150 half2152)) (P199PureRanges.join half2154 (P199PureRanges.join half2156 half2158)))))
end P199.FiniteCarry.Pure
