module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified1968 : checkRange 1968 2 = true := rfl
private theorem half1968 : P199PureRanges.Between (fun i => check i = true) 1968 1970 := fun _ hl hu => checked_in_range verified1968 hl hu
private theorem verified1970 : checkRange 1970 2 = true := rfl
private theorem half1970 : P199PureRanges.Between (fun i => check i = true) 1970 1972 := fun _ hl hu => checked_in_range verified1970 hl hu
private theorem verified1972 : checkRange 1972 2 = true := rfl
private theorem half1972 : P199PureRanges.Between (fun i => check i = true) 1972 1974 := fun _ hl hu => checked_in_range verified1972 hl hu
private theorem verified1974 : checkRange 1974 2 = true := rfl
private theorem half1974 : P199PureRanges.Between (fun i => check i = true) 1974 1976 := fun _ hl hu => checked_in_range verified1974 hl hu
private theorem verified1976 : checkRange 1976 2 = true := rfl
private theorem half1976 : P199PureRanges.Between (fun i => check i = true) 1976 1978 := fun _ hl hu => checked_in_range verified1976 hl hu
private theorem verified1978 : checkRange 1978 2 = true := rfl
private theorem half1978 : P199PureRanges.Between (fun i => check i = true) 1978 1980 := fun _ hl hu => checked_in_range verified1978 hl hu
private theorem verified1980 : checkRange 1980 2 = true := rfl
private theorem half1980 : P199PureRanges.Between (fun i => check i = true) 1980 1982 := fun _ hl hu => checked_in_range verified1980 hl hu
private theorem verified1982 : checkRange 1982 2 = true := rfl
private theorem half1982 : P199PureRanges.Between (fun i => check i = true) 1982 1984 := fun _ hl hu => checked_in_range verified1982 hl hu
private theorem verified1984 : checkRange 1984 2 = true := rfl
private theorem half1984 : P199PureRanges.Between (fun i => check i = true) 1984 1986 := fun _ hl hu => checked_in_range verified1984 hl hu
private theorem verified1986 : checkRange 1986 2 = true := rfl
private theorem half1986 : P199PureRanges.Between (fun i => check i = true) 1986 1988 := fun _ hl hu => checked_in_range verified1986 hl hu
private theorem verified1988 : checkRange 1988 2 = true := rfl
private theorem half1988 : P199PureRanges.Between (fun i => check i = true) 1988 1990 := fun _ hl hu => checked_in_range verified1988 hl hu
private theorem verified1990 : checkRange 1990 2 = true := rfl
private theorem half1990 : P199PureRanges.Between (fun i => check i = true) 1990 1992 := fun _ hl hu => checked_in_range verified1990 hl hu
private theorem verified1992 : checkRange 1992 2 = true := rfl
private theorem half1992 : P199PureRanges.Between (fun i => check i = true) 1992 1994 := fun _ hl hu => checked_in_range verified1992 hl hu
private theorem verified1994 : checkRange 1994 2 = true := rfl
private theorem half1994 : P199PureRanges.Between (fun i => check i = true) 1994 1996 := fun _ hl hu => checked_in_range verified1994 hl hu
private theorem verified1996 : checkRange 1996 2 = true := rfl
private theorem half1996 : P199PureRanges.Between (fun i => check i = true) 1996 1998 := fun _ hl hu => checked_in_range verified1996 hl hu
private theorem verified1998 : checkRange 1998 2 = true := rfl
private theorem half1998 : P199PureRanges.Between (fun i => check i = true) 1998 2000 := fun _ hl hu => checked_in_range verified1998 hl hu
private theorem verified2000 : checkRange 2000 2 = true := rfl
private theorem half2000 : P199PureRanges.Between (fun i => check i = true) 2000 2002 := fun _ hl hu => checked_in_range verified2000 hl hu
private theorem verified2002 : checkRange 2002 2 = true := rfl
private theorem half2002 : P199PureRanges.Between (fun i => check i = true) 2002 2004 := fun _ hl hu => checked_in_range verified2002 hl hu
private theorem verified2004 : checkRange 2004 2 = true := rfl
private theorem half2004 : P199PureRanges.Between (fun i => check i = true) 2004 2006 := fun _ hl hu => checked_in_range verified2004 hl hu
private theorem verified2006 : checkRange 2006 2 = true := rfl
private theorem half2006 : P199PureRanges.Between (fun i => check i = true) 2006 2008 := fun _ hl hu => checked_in_range verified2006 hl hu
private theorem verified2008 : checkRange 2008 2 = true := rfl
private theorem half2008 : P199PureRanges.Between (fun i => check i = true) 2008 2010 := fun _ hl hu => checked_in_range verified2008 hl hu
private theorem verified2010 : checkRange 2010 2 = true := rfl
private theorem half2010 : P199PureRanges.Between (fun i => check i = true) 2010 2012 := fun _ hl hu => checked_in_range verified2010 hl hu
private theorem verified2012 : checkRange 2012 2 = true := rfl
private theorem half2012 : P199PureRanges.Between (fun i => check i = true) 2012 2014 := fun _ hl hu => checked_in_range verified2012 hl hu
private theorem verified2014 : checkRange 2014 2 = true := rfl
private theorem half2014 : P199PureRanges.Between (fun i => check i = true) 2014 2016 := fun _ hl hu => checked_in_range verified2014 hl hu
theorem block1968 : P199PureRanges.Between (fun i => check i = true) 1968 2016 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1968 (P199PureRanges.join half1970 half1972)) (P199PureRanges.join half1974 (P199PureRanges.join half1976 half1978))) (P199PureRanges.join (P199PureRanges.join half1980 (P199PureRanges.join half1982 half1984)) (P199PureRanges.join half1986 (P199PureRanges.join half1988 half1990)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1992 (P199PureRanges.join half1994 half1996)) (P199PureRanges.join half1998 (P199PureRanges.join half2000 half2002))) (P199PureRanges.join (P199PureRanges.join half2004 (P199PureRanges.join half2006 half2008)) (P199PureRanges.join half2010 (P199PureRanges.join half2012 half2014)))))
end P199.FiniteCarry.Pure
