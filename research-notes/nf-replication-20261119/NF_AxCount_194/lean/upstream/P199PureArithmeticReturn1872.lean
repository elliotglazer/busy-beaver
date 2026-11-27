module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.ArithmeticReturn.Pure
private theorem verified1872 : checkRange 1872 4 = true := rfl
private theorem half1872 : P199PureRanges.Between (fun i => check i = true) 1872 1876 := fun _ hl hu => checked_in_range verified1872 hl hu
private theorem verified1876 : checkRange 1876 4 = true := rfl
private theorem half1876 : P199PureRanges.Between (fun i => check i = true) 1876 1880 := fun _ hl hu => checked_in_range verified1876 hl hu
private theorem verified1880 : checkRange 1880 4 = true := rfl
private theorem half1880 : P199PureRanges.Between (fun i => check i = true) 1880 1884 := fun _ hl hu => checked_in_range verified1880 hl hu
private theorem verified1884 : checkRange 1884 4 = true := rfl
private theorem half1884 : P199PureRanges.Between (fun i => check i = true) 1884 1888 := fun _ hl hu => checked_in_range verified1884 hl hu
private theorem verified1888 : checkRange 1888 4 = true := rfl
private theorem half1888 : P199PureRanges.Between (fun i => check i = true) 1888 1892 := fun _ hl hu => checked_in_range verified1888 hl hu
private theorem verified1892 : checkRange 1892 4 = true := rfl
private theorem half1892 : P199PureRanges.Between (fun i => check i = true) 1892 1896 := fun _ hl hu => checked_in_range verified1892 hl hu
private theorem verified1896 : checkRange 1896 4 = true := rfl
private theorem half1896 : P199PureRanges.Between (fun i => check i = true) 1896 1900 := fun _ hl hu => checked_in_range verified1896 hl hu
private theorem verified1900 : checkRange 1900 4 = true := rfl
private theorem half1900 : P199PureRanges.Between (fun i => check i = true) 1900 1904 := fun _ hl hu => checked_in_range verified1900 hl hu
private theorem verified1904 : checkRange 1904 4 = true := rfl
private theorem half1904 : P199PureRanges.Between (fun i => check i = true) 1904 1908 := fun _ hl hu => checked_in_range verified1904 hl hu
private theorem verified1908 : checkRange 1908 4 = true := rfl
private theorem half1908 : P199PureRanges.Between (fun i => check i = true) 1908 1912 := fun _ hl hu => checked_in_range verified1908 hl hu
private theorem verified1912 : checkRange 1912 4 = true := rfl
private theorem half1912 : P199PureRanges.Between (fun i => check i = true) 1912 1916 := fun _ hl hu => checked_in_range verified1912 hl hu
private theorem verified1916 : checkRange 1916 4 = true := rfl
private theorem half1916 : P199PureRanges.Between (fun i => check i = true) 1916 1920 := fun _ hl hu => checked_in_range verified1916 hl hu
theorem block1872 : P199PureRanges.Between (fun i => check i = true) 1872 1920 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1872 (P199PureRanges.join half1876 half1880)) (P199PureRanges.join half1884 (P199PureRanges.join half1888 half1892))) (P199PureRanges.join (P199PureRanges.join half1896 (P199PureRanges.join half1900 half1904)) (P199PureRanges.join half1908 (P199PureRanges.join half1912 half1916))))
end P199.ArithmeticReturn.Pure
