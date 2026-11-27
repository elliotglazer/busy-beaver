module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified1248 : checkRange 1248 2 = true := rfl
private theorem half1248 : P199PureRanges.Between (fun i => check i = true) 1248 1250 := fun _ hl hu => checked_in_range verified1248 hl hu
private theorem verified1250 : checkRange 1250 2 = true := rfl
private theorem half1250 : P199PureRanges.Between (fun i => check i = true) 1250 1252 := fun _ hl hu => checked_in_range verified1250 hl hu
private theorem verified1252 : checkRange 1252 2 = true := rfl
private theorem half1252 : P199PureRanges.Between (fun i => check i = true) 1252 1254 := fun _ hl hu => checked_in_range verified1252 hl hu
private theorem verified1254 : checkRange 1254 2 = true := rfl
private theorem half1254 : P199PureRanges.Between (fun i => check i = true) 1254 1256 := fun _ hl hu => checked_in_range verified1254 hl hu
private theorem verified1256 : checkRange 1256 2 = true := rfl
private theorem half1256 : P199PureRanges.Between (fun i => check i = true) 1256 1258 := fun _ hl hu => checked_in_range verified1256 hl hu
private theorem verified1258 : checkRange 1258 2 = true := rfl
private theorem half1258 : P199PureRanges.Between (fun i => check i = true) 1258 1260 := fun _ hl hu => checked_in_range verified1258 hl hu
private theorem verified1260 : checkRange 1260 2 = true := rfl
private theorem half1260 : P199PureRanges.Between (fun i => check i = true) 1260 1262 := fun _ hl hu => checked_in_range verified1260 hl hu
private theorem verified1262 : checkRange 1262 2 = true := rfl
private theorem half1262 : P199PureRanges.Between (fun i => check i = true) 1262 1264 := fun _ hl hu => checked_in_range verified1262 hl hu
private theorem verified1264 : checkRange 1264 2 = true := rfl
private theorem half1264 : P199PureRanges.Between (fun i => check i = true) 1264 1266 := fun _ hl hu => checked_in_range verified1264 hl hu
private theorem verified1266 : checkRange 1266 2 = true := rfl
private theorem half1266 : P199PureRanges.Between (fun i => check i = true) 1266 1268 := fun _ hl hu => checked_in_range verified1266 hl hu
private theorem verified1268 : checkRange 1268 2 = true := rfl
private theorem half1268 : P199PureRanges.Between (fun i => check i = true) 1268 1270 := fun _ hl hu => checked_in_range verified1268 hl hu
private theorem verified1270 : checkRange 1270 2 = true := rfl
private theorem half1270 : P199PureRanges.Between (fun i => check i = true) 1270 1272 := fun _ hl hu => checked_in_range verified1270 hl hu
private theorem verified1272 : checkRange 1272 2 = true := rfl
private theorem half1272 : P199PureRanges.Between (fun i => check i = true) 1272 1274 := fun _ hl hu => checked_in_range verified1272 hl hu
private theorem verified1274 : checkRange 1274 2 = true := rfl
private theorem half1274 : P199PureRanges.Between (fun i => check i = true) 1274 1276 := fun _ hl hu => checked_in_range verified1274 hl hu
private theorem verified1276 : checkRange 1276 2 = true := rfl
private theorem half1276 : P199PureRanges.Between (fun i => check i = true) 1276 1278 := fun _ hl hu => checked_in_range verified1276 hl hu
private theorem verified1278 : checkRange 1278 2 = true := rfl
private theorem half1278 : P199PureRanges.Between (fun i => check i = true) 1278 1280 := fun _ hl hu => checked_in_range verified1278 hl hu
private theorem verified1280 : checkRange 1280 2 = true := rfl
private theorem half1280 : P199PureRanges.Between (fun i => check i = true) 1280 1282 := fun _ hl hu => checked_in_range verified1280 hl hu
private theorem verified1282 : checkRange 1282 2 = true := rfl
private theorem half1282 : P199PureRanges.Between (fun i => check i = true) 1282 1284 := fun _ hl hu => checked_in_range verified1282 hl hu
private theorem verified1284 : checkRange 1284 2 = true := rfl
private theorem half1284 : P199PureRanges.Between (fun i => check i = true) 1284 1286 := fun _ hl hu => checked_in_range verified1284 hl hu
private theorem verified1286 : checkRange 1286 2 = true := rfl
private theorem half1286 : P199PureRanges.Between (fun i => check i = true) 1286 1288 := fun _ hl hu => checked_in_range verified1286 hl hu
private theorem verified1288 : checkRange 1288 2 = true := rfl
private theorem half1288 : P199PureRanges.Between (fun i => check i = true) 1288 1290 := fun _ hl hu => checked_in_range verified1288 hl hu
private theorem verified1290 : checkRange 1290 2 = true := rfl
private theorem half1290 : P199PureRanges.Between (fun i => check i = true) 1290 1292 := fun _ hl hu => checked_in_range verified1290 hl hu
private theorem verified1292 : checkRange 1292 2 = true := rfl
private theorem half1292 : P199PureRanges.Between (fun i => check i = true) 1292 1294 := fun _ hl hu => checked_in_range verified1292 hl hu
private theorem verified1294 : checkRange 1294 2 = true := rfl
private theorem half1294 : P199PureRanges.Between (fun i => check i = true) 1294 1296 := fun _ hl hu => checked_in_range verified1294 hl hu
theorem block1248 : P199PureRanges.Between (fun i => check i = true) 1248 1296 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1248 (P199PureRanges.join half1250 half1252)) (P199PureRanges.join half1254 (P199PureRanges.join half1256 half1258))) (P199PureRanges.join (P199PureRanges.join half1260 (P199PureRanges.join half1262 half1264)) (P199PureRanges.join half1266 (P199PureRanges.join half1268 half1270)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1272 (P199PureRanges.join half1274 half1276)) (P199PureRanges.join half1278 (P199PureRanges.join half1280 half1282))) (P199PureRanges.join (P199PureRanges.join half1284 (P199PureRanges.join half1286 half1288)) (P199PureRanges.join half1290 (P199PureRanges.join half1292 half1294)))))
end P199.FiniteCarry.Pure
