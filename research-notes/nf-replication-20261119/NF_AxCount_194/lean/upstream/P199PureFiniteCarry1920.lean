module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified1920 : checkRange 1920 2 = true := rfl
private theorem half1920 : P199PureRanges.Between (fun i => check i = true) 1920 1922 := fun _ hl hu => checked_in_range verified1920 hl hu
private theorem verified1922 : checkRange 1922 2 = true := rfl
private theorem half1922 : P199PureRanges.Between (fun i => check i = true) 1922 1924 := fun _ hl hu => checked_in_range verified1922 hl hu
private theorem verified1924 : checkRange 1924 2 = true := rfl
private theorem half1924 : P199PureRanges.Between (fun i => check i = true) 1924 1926 := fun _ hl hu => checked_in_range verified1924 hl hu
private theorem verified1926 : checkRange 1926 2 = true := rfl
private theorem half1926 : P199PureRanges.Between (fun i => check i = true) 1926 1928 := fun _ hl hu => checked_in_range verified1926 hl hu
private theorem verified1928 : checkRange 1928 2 = true := rfl
private theorem half1928 : P199PureRanges.Between (fun i => check i = true) 1928 1930 := fun _ hl hu => checked_in_range verified1928 hl hu
private theorem verified1930 : checkRange 1930 2 = true := rfl
private theorem half1930 : P199PureRanges.Between (fun i => check i = true) 1930 1932 := fun _ hl hu => checked_in_range verified1930 hl hu
private theorem verified1932 : checkRange 1932 2 = true := rfl
private theorem half1932 : P199PureRanges.Between (fun i => check i = true) 1932 1934 := fun _ hl hu => checked_in_range verified1932 hl hu
private theorem verified1934 : checkRange 1934 2 = true := rfl
private theorem half1934 : P199PureRanges.Between (fun i => check i = true) 1934 1936 := fun _ hl hu => checked_in_range verified1934 hl hu
private theorem verified1936 : checkRange 1936 2 = true := rfl
private theorem half1936 : P199PureRanges.Between (fun i => check i = true) 1936 1938 := fun _ hl hu => checked_in_range verified1936 hl hu
private theorem verified1938 : checkRange 1938 2 = true := rfl
private theorem half1938 : P199PureRanges.Between (fun i => check i = true) 1938 1940 := fun _ hl hu => checked_in_range verified1938 hl hu
private theorem verified1940 : checkRange 1940 2 = true := rfl
private theorem half1940 : P199PureRanges.Between (fun i => check i = true) 1940 1942 := fun _ hl hu => checked_in_range verified1940 hl hu
private theorem verified1942 : checkRange 1942 2 = true := rfl
private theorem half1942 : P199PureRanges.Between (fun i => check i = true) 1942 1944 := fun _ hl hu => checked_in_range verified1942 hl hu
private theorem verified1944 : checkRange 1944 2 = true := rfl
private theorem half1944 : P199PureRanges.Between (fun i => check i = true) 1944 1946 := fun _ hl hu => checked_in_range verified1944 hl hu
private theorem verified1946 : checkRange 1946 2 = true := rfl
private theorem half1946 : P199PureRanges.Between (fun i => check i = true) 1946 1948 := fun _ hl hu => checked_in_range verified1946 hl hu
private theorem verified1948 : checkRange 1948 2 = true := rfl
private theorem half1948 : P199PureRanges.Between (fun i => check i = true) 1948 1950 := fun _ hl hu => checked_in_range verified1948 hl hu
private theorem verified1950 : checkRange 1950 2 = true := rfl
private theorem half1950 : P199PureRanges.Between (fun i => check i = true) 1950 1952 := fun _ hl hu => checked_in_range verified1950 hl hu
private theorem verified1952 : checkRange 1952 2 = true := rfl
private theorem half1952 : P199PureRanges.Between (fun i => check i = true) 1952 1954 := fun _ hl hu => checked_in_range verified1952 hl hu
private theorem verified1954 : checkRange 1954 2 = true := rfl
private theorem half1954 : P199PureRanges.Between (fun i => check i = true) 1954 1956 := fun _ hl hu => checked_in_range verified1954 hl hu
private theorem verified1956 : checkRange 1956 2 = true := rfl
private theorem half1956 : P199PureRanges.Between (fun i => check i = true) 1956 1958 := fun _ hl hu => checked_in_range verified1956 hl hu
private theorem verified1958 : checkRange 1958 2 = true := rfl
private theorem half1958 : P199PureRanges.Between (fun i => check i = true) 1958 1960 := fun _ hl hu => checked_in_range verified1958 hl hu
private theorem verified1960 : checkRange 1960 2 = true := rfl
private theorem half1960 : P199PureRanges.Between (fun i => check i = true) 1960 1962 := fun _ hl hu => checked_in_range verified1960 hl hu
private theorem verified1962 : checkRange 1962 2 = true := rfl
private theorem half1962 : P199PureRanges.Between (fun i => check i = true) 1962 1964 := fun _ hl hu => checked_in_range verified1962 hl hu
private theorem verified1964 : checkRange 1964 2 = true := rfl
private theorem half1964 : P199PureRanges.Between (fun i => check i = true) 1964 1966 := fun _ hl hu => checked_in_range verified1964 hl hu
private theorem verified1966 : checkRange 1966 2 = true := rfl
private theorem half1966 : P199PureRanges.Between (fun i => check i = true) 1966 1968 := fun _ hl hu => checked_in_range verified1966 hl hu
theorem block1920 : P199PureRanges.Between (fun i => check i = true) 1920 1968 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1920 (P199PureRanges.join half1922 half1924)) (P199PureRanges.join half1926 (P199PureRanges.join half1928 half1930))) (P199PureRanges.join (P199PureRanges.join half1932 (P199PureRanges.join half1934 half1936)) (P199PureRanges.join half1938 (P199PureRanges.join half1940 half1942)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1944 (P199PureRanges.join half1946 half1948)) (P199PureRanges.join half1950 (P199PureRanges.join half1952 half1954))) (P199PureRanges.join (P199PureRanges.join half1956 (P199PureRanges.join half1958 half1960)) (P199PureRanges.join half1962 (P199PureRanges.join half1964 half1966)))))
end P199.FiniteCarry.Pure
