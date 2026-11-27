module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified1920 : checkRange 1920 4 = true := rfl
private theorem half1920 : P199PureRanges.Between (fun i => check i = true) 1920 1924 := fun _ hl hu => checked_in_range verified1920 hl hu
private theorem verified1924 : checkRange 1924 4 = true := rfl
private theorem half1924 : P199PureRanges.Between (fun i => check i = true) 1924 1928 := fun _ hl hu => checked_in_range verified1924 hl hu
private theorem verified1928 : checkRange 1928 4 = true := rfl
private theorem half1928 : P199PureRanges.Between (fun i => check i = true) 1928 1932 := fun _ hl hu => checked_in_range verified1928 hl hu
private theorem verified1932 : checkRange 1932 4 = true := rfl
private theorem half1932 : P199PureRanges.Between (fun i => check i = true) 1932 1936 := fun _ hl hu => checked_in_range verified1932 hl hu
private theorem verified1936 : checkRange 1936 4 = true := rfl
private theorem half1936 : P199PureRanges.Between (fun i => check i = true) 1936 1940 := fun _ hl hu => checked_in_range verified1936 hl hu
private theorem verified1940 : checkRange 1940 4 = true := rfl
private theorem half1940 : P199PureRanges.Between (fun i => check i = true) 1940 1944 := fun _ hl hu => checked_in_range verified1940 hl hu
private theorem verified1944 : checkRange 1944 4 = true := rfl
private theorem half1944 : P199PureRanges.Between (fun i => check i = true) 1944 1948 := fun _ hl hu => checked_in_range verified1944 hl hu
private theorem verified1948 : checkRange 1948 4 = true := rfl
private theorem half1948 : P199PureRanges.Between (fun i => check i = true) 1948 1952 := fun _ hl hu => checked_in_range verified1948 hl hu
private theorem verified1952 : checkRange 1952 4 = true := rfl
private theorem half1952 : P199PureRanges.Between (fun i => check i = true) 1952 1956 := fun _ hl hu => checked_in_range verified1952 hl hu
private theorem verified1956 : checkRange 1956 4 = true := rfl
private theorem half1956 : P199PureRanges.Between (fun i => check i = true) 1956 1960 := fun _ hl hu => checked_in_range verified1956 hl hu
private theorem verified1960 : checkRange 1960 4 = true := rfl
private theorem half1960 : P199PureRanges.Between (fun i => check i = true) 1960 1964 := fun _ hl hu => checked_in_range verified1960 hl hu
private theorem verified1964 : checkRange 1964 4 = true := rfl
private theorem half1964 : P199PureRanges.Between (fun i => check i = true) 1964 1968 := fun _ hl hu => checked_in_range verified1964 hl hu
theorem block1920 : P199PureRanges.Between (fun i => check i = true) 1920 1968 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1920 (P199PureRanges.join half1924 half1928)) (P199PureRanges.join half1932 (P199PureRanges.join half1936 half1940))) (P199PureRanges.join (P199PureRanges.join half1944 (P199PureRanges.join half1948 half1952)) (P199PureRanges.join half1956 (P199PureRanges.join half1960 half1964))))
end P199.ArithmeticReturn.Pure
