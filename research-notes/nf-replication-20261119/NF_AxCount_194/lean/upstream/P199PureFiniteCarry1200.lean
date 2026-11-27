module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified1200 : checkRange 1200 2 = true := rfl
private theorem half1200 : P199PureRanges.Between (fun i => check i = true) 1200 1202 := fun _ hl hu => checked_in_range verified1200 hl hu
private theorem verified1202 : checkRange 1202 2 = true := rfl
private theorem half1202 : P199PureRanges.Between (fun i => check i = true) 1202 1204 := fun _ hl hu => checked_in_range verified1202 hl hu
private theorem verified1204 : checkRange 1204 2 = true := rfl
private theorem half1204 : P199PureRanges.Between (fun i => check i = true) 1204 1206 := fun _ hl hu => checked_in_range verified1204 hl hu
private theorem verified1206 : checkRange 1206 2 = true := rfl
private theorem half1206 : P199PureRanges.Between (fun i => check i = true) 1206 1208 := fun _ hl hu => checked_in_range verified1206 hl hu
private theorem verified1208 : checkRange 1208 2 = true := rfl
private theorem half1208 : P199PureRanges.Between (fun i => check i = true) 1208 1210 := fun _ hl hu => checked_in_range verified1208 hl hu
private theorem verified1210 : checkRange 1210 2 = true := rfl
private theorem half1210 : P199PureRanges.Between (fun i => check i = true) 1210 1212 := fun _ hl hu => checked_in_range verified1210 hl hu
private theorem verified1212 : checkRange 1212 2 = true := rfl
private theorem half1212 : P199PureRanges.Between (fun i => check i = true) 1212 1214 := fun _ hl hu => checked_in_range verified1212 hl hu
private theorem verified1214 : checkRange 1214 2 = true := rfl
private theorem half1214 : P199PureRanges.Between (fun i => check i = true) 1214 1216 := fun _ hl hu => checked_in_range verified1214 hl hu
private theorem verified1216 : checkRange 1216 2 = true := rfl
private theorem half1216 : P199PureRanges.Between (fun i => check i = true) 1216 1218 := fun _ hl hu => checked_in_range verified1216 hl hu
private theorem verified1218 : checkRange 1218 2 = true := rfl
private theorem half1218 : P199PureRanges.Between (fun i => check i = true) 1218 1220 := fun _ hl hu => checked_in_range verified1218 hl hu
private theorem verified1220 : checkRange 1220 2 = true := rfl
private theorem half1220 : P199PureRanges.Between (fun i => check i = true) 1220 1222 := fun _ hl hu => checked_in_range verified1220 hl hu
private theorem verified1222 : checkRange 1222 2 = true := rfl
private theorem half1222 : P199PureRanges.Between (fun i => check i = true) 1222 1224 := fun _ hl hu => checked_in_range verified1222 hl hu
private theorem verified1224 : checkRange 1224 2 = true := rfl
private theorem half1224 : P199PureRanges.Between (fun i => check i = true) 1224 1226 := fun _ hl hu => checked_in_range verified1224 hl hu
private theorem verified1226 : checkRange 1226 2 = true := rfl
private theorem half1226 : P199PureRanges.Between (fun i => check i = true) 1226 1228 := fun _ hl hu => checked_in_range verified1226 hl hu
private theorem verified1228 : checkRange 1228 2 = true := rfl
private theorem half1228 : P199PureRanges.Between (fun i => check i = true) 1228 1230 := fun _ hl hu => checked_in_range verified1228 hl hu
private theorem verified1230 : checkRange 1230 2 = true := rfl
private theorem half1230 : P199PureRanges.Between (fun i => check i = true) 1230 1232 := fun _ hl hu => checked_in_range verified1230 hl hu
private theorem verified1232 : checkRange 1232 2 = true := rfl
private theorem half1232 : P199PureRanges.Between (fun i => check i = true) 1232 1234 := fun _ hl hu => checked_in_range verified1232 hl hu
private theorem verified1234 : checkRange 1234 2 = true := rfl
private theorem half1234 : P199PureRanges.Between (fun i => check i = true) 1234 1236 := fun _ hl hu => checked_in_range verified1234 hl hu
private theorem verified1236 : checkRange 1236 2 = true := rfl
private theorem half1236 : P199PureRanges.Between (fun i => check i = true) 1236 1238 := fun _ hl hu => checked_in_range verified1236 hl hu
private theorem verified1238 : checkRange 1238 2 = true := rfl
private theorem half1238 : P199PureRanges.Between (fun i => check i = true) 1238 1240 := fun _ hl hu => checked_in_range verified1238 hl hu
private theorem verified1240 : checkRange 1240 2 = true := rfl
private theorem half1240 : P199PureRanges.Between (fun i => check i = true) 1240 1242 := fun _ hl hu => checked_in_range verified1240 hl hu
private theorem verified1242 : checkRange 1242 2 = true := rfl
private theorem half1242 : P199PureRanges.Between (fun i => check i = true) 1242 1244 := fun _ hl hu => checked_in_range verified1242 hl hu
private theorem verified1244 : checkRange 1244 2 = true := rfl
private theorem half1244 : P199PureRanges.Between (fun i => check i = true) 1244 1246 := fun _ hl hu => checked_in_range verified1244 hl hu
private theorem verified1246 : checkRange 1246 2 = true := rfl
private theorem half1246 : P199PureRanges.Between (fun i => check i = true) 1246 1248 := fun _ hl hu => checked_in_range verified1246 hl hu
theorem block1200 : P199PureRanges.Between (fun i => check i = true) 1200 1248 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1200 (P199PureRanges.join half1202 half1204)) (P199PureRanges.join half1206 (P199PureRanges.join half1208 half1210))) (P199PureRanges.join (P199PureRanges.join half1212 (P199PureRanges.join half1214 half1216)) (P199PureRanges.join half1218 (P199PureRanges.join half1220 half1222)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1224 (P199PureRanges.join half1226 half1228)) (P199PureRanges.join half1230 (P199PureRanges.join half1232 half1234))) (P199PureRanges.join (P199PureRanges.join half1236 (P199PureRanges.join half1238 half1240)) (P199PureRanges.join half1242 (P199PureRanges.join half1244 half1246)))))
end P199.FiniteCarry.Pure
