module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified144 : checkRange 144 2 = true := rfl
private theorem half144 : P199PureRanges.Between (fun i => check i = true) 144 146 := fun _ hl hu => checked_in_range verified144 hl hu
private theorem verified146 : checkRange 146 2 = true := rfl
private theorem half146 : P199PureRanges.Between (fun i => check i = true) 146 148 := fun _ hl hu => checked_in_range verified146 hl hu
private theorem verified148 : checkRange 148 2 = true := rfl
private theorem half148 : P199PureRanges.Between (fun i => check i = true) 148 150 := fun _ hl hu => checked_in_range verified148 hl hu
private theorem verified150 : checkRange 150 2 = true := rfl
private theorem half150 : P199PureRanges.Between (fun i => check i = true) 150 152 := fun _ hl hu => checked_in_range verified150 hl hu
private theorem verified152 : checkRange 152 2 = true := rfl
private theorem half152 : P199PureRanges.Between (fun i => check i = true) 152 154 := fun _ hl hu => checked_in_range verified152 hl hu
private theorem verified154 : checkRange 154 2 = true := rfl
private theorem half154 : P199PureRanges.Between (fun i => check i = true) 154 156 := fun _ hl hu => checked_in_range verified154 hl hu
private theorem verified156 : checkRange 156 2 = true := rfl
private theorem half156 : P199PureRanges.Between (fun i => check i = true) 156 158 := fun _ hl hu => checked_in_range verified156 hl hu
private theorem verified158 : checkRange 158 2 = true := rfl
private theorem half158 : P199PureRanges.Between (fun i => check i = true) 158 160 := fun _ hl hu => checked_in_range verified158 hl hu
private theorem verified160 : checkRange 160 2 = true := rfl
private theorem half160 : P199PureRanges.Between (fun i => check i = true) 160 162 := fun _ hl hu => checked_in_range verified160 hl hu
private theorem verified162 : checkRange 162 2 = true := rfl
private theorem half162 : P199PureRanges.Between (fun i => check i = true) 162 164 := fun _ hl hu => checked_in_range verified162 hl hu
private theorem verified164 : checkRange 164 2 = true := rfl
private theorem half164 : P199PureRanges.Between (fun i => check i = true) 164 166 := fun _ hl hu => checked_in_range verified164 hl hu
private theorem verified166 : checkRange 166 2 = true := rfl
private theorem half166 : P199PureRanges.Between (fun i => check i = true) 166 168 := fun _ hl hu => checked_in_range verified166 hl hu
private theorem verified168 : checkRange 168 2 = true := rfl
private theorem half168 : P199PureRanges.Between (fun i => check i = true) 168 170 := fun _ hl hu => checked_in_range verified168 hl hu
private theorem verified170 : checkRange 170 2 = true := rfl
private theorem half170 : P199PureRanges.Between (fun i => check i = true) 170 172 := fun _ hl hu => checked_in_range verified170 hl hu
private theorem verified172 : checkRange 172 2 = true := rfl
private theorem half172 : P199PureRanges.Between (fun i => check i = true) 172 174 := fun _ hl hu => checked_in_range verified172 hl hu
private theorem verified174 : checkRange 174 2 = true := rfl
private theorem half174 : P199PureRanges.Between (fun i => check i = true) 174 176 := fun _ hl hu => checked_in_range verified174 hl hu
private theorem verified176 : checkRange 176 2 = true := rfl
private theorem half176 : P199PureRanges.Between (fun i => check i = true) 176 178 := fun _ hl hu => checked_in_range verified176 hl hu
private theorem verified178 : checkRange 178 2 = true := rfl
private theorem half178 : P199PureRanges.Between (fun i => check i = true) 178 180 := fun _ hl hu => checked_in_range verified178 hl hu
private theorem verified180 : checkRange 180 2 = true := rfl
private theorem half180 : P199PureRanges.Between (fun i => check i = true) 180 182 := fun _ hl hu => checked_in_range verified180 hl hu
private theorem verified182 : checkRange 182 2 = true := rfl
private theorem half182 : P199PureRanges.Between (fun i => check i = true) 182 184 := fun _ hl hu => checked_in_range verified182 hl hu
private theorem verified184 : checkRange 184 2 = true := rfl
private theorem half184 : P199PureRanges.Between (fun i => check i = true) 184 186 := fun _ hl hu => checked_in_range verified184 hl hu
private theorem verified186 : checkRange 186 2 = true := rfl
private theorem half186 : P199PureRanges.Between (fun i => check i = true) 186 188 := fun _ hl hu => checked_in_range verified186 hl hu
private theorem verified188 : checkRange 188 2 = true := rfl
private theorem half188 : P199PureRanges.Between (fun i => check i = true) 188 190 := fun _ hl hu => checked_in_range verified188 hl hu
private theorem verified190 : checkRange 190 2 = true := rfl
private theorem half190 : P199PureRanges.Between (fun i => check i = true) 190 192 := fun _ hl hu => checked_in_range verified190 hl hu
theorem block144 : P199PureRanges.Between (fun i => check i = true) 144 192 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half144 (P199PureRanges.join half146 half148)) (P199PureRanges.join half150 (P199PureRanges.join half152 half154))) (P199PureRanges.join (P199PureRanges.join half156 (P199PureRanges.join half158 half160)) (P199PureRanges.join half162 (P199PureRanges.join half164 half166)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half168 (P199PureRanges.join half170 half172)) (P199PureRanges.join half174 (P199PureRanges.join half176 half178))) (P199PureRanges.join (P199PureRanges.join half180 (P199PureRanges.join half182 half184)) (P199PureRanges.join half186 (P199PureRanges.join half188 half190)))))
end P199.FiniteCarry.Pure
