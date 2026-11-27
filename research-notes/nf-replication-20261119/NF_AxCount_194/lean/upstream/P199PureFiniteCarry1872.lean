module
public import P199PureRanges
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace P199.FiniteCarry.Pure
private theorem verified1872 : checkRange 1872 2 = true := rfl
private theorem half1872 : P199PureRanges.Between (fun i => check i = true) 1872 1874 := fun _ hl hu => checked_in_range verified1872 hl hu
private theorem verified1874 : checkRange 1874 2 = true := rfl
private theorem half1874 : P199PureRanges.Between (fun i => check i = true) 1874 1876 := fun _ hl hu => checked_in_range verified1874 hl hu
private theorem verified1876 : checkRange 1876 2 = true := rfl
private theorem half1876 : P199PureRanges.Between (fun i => check i = true) 1876 1878 := fun _ hl hu => checked_in_range verified1876 hl hu
private theorem verified1878 : checkRange 1878 2 = true := rfl
private theorem half1878 : P199PureRanges.Between (fun i => check i = true) 1878 1880 := fun _ hl hu => checked_in_range verified1878 hl hu
private theorem verified1880 : checkRange 1880 2 = true := rfl
private theorem half1880 : P199PureRanges.Between (fun i => check i = true) 1880 1882 := fun _ hl hu => checked_in_range verified1880 hl hu
private theorem verified1882 : checkRange 1882 2 = true := rfl
private theorem half1882 : P199PureRanges.Between (fun i => check i = true) 1882 1884 := fun _ hl hu => checked_in_range verified1882 hl hu
private theorem verified1884 : checkRange 1884 2 = true := rfl
private theorem half1884 : P199PureRanges.Between (fun i => check i = true) 1884 1886 := fun _ hl hu => checked_in_range verified1884 hl hu
private theorem verified1886 : checkRange 1886 2 = true := rfl
private theorem half1886 : P199PureRanges.Between (fun i => check i = true) 1886 1888 := fun _ hl hu => checked_in_range verified1886 hl hu
private theorem verified1888 : checkRange 1888 2 = true := rfl
private theorem half1888 : P199PureRanges.Between (fun i => check i = true) 1888 1890 := fun _ hl hu => checked_in_range verified1888 hl hu
private theorem verified1890 : checkRange 1890 2 = true := rfl
private theorem half1890 : P199PureRanges.Between (fun i => check i = true) 1890 1892 := fun _ hl hu => checked_in_range verified1890 hl hu
private theorem verified1892 : checkRange 1892 2 = true := rfl
private theorem half1892 : P199PureRanges.Between (fun i => check i = true) 1892 1894 := fun _ hl hu => checked_in_range verified1892 hl hu
private theorem verified1894 : checkRange 1894 2 = true := rfl
private theorem half1894 : P199PureRanges.Between (fun i => check i = true) 1894 1896 := fun _ hl hu => checked_in_range verified1894 hl hu
private theorem verified1896 : checkRange 1896 2 = true := rfl
private theorem half1896 : P199PureRanges.Between (fun i => check i = true) 1896 1898 := fun _ hl hu => checked_in_range verified1896 hl hu
private theorem verified1898 : checkRange 1898 2 = true := rfl
private theorem half1898 : P199PureRanges.Between (fun i => check i = true) 1898 1900 := fun _ hl hu => checked_in_range verified1898 hl hu
private theorem verified1900 : checkRange 1900 2 = true := rfl
private theorem half1900 : P199PureRanges.Between (fun i => check i = true) 1900 1902 := fun _ hl hu => checked_in_range verified1900 hl hu
private theorem verified1902 : checkRange 1902 2 = true := rfl
private theorem half1902 : P199PureRanges.Between (fun i => check i = true) 1902 1904 := fun _ hl hu => checked_in_range verified1902 hl hu
private theorem verified1904 : checkRange 1904 2 = true := rfl
private theorem half1904 : P199PureRanges.Between (fun i => check i = true) 1904 1906 := fun _ hl hu => checked_in_range verified1904 hl hu
private theorem verified1906 : checkRange 1906 2 = true := rfl
private theorem half1906 : P199PureRanges.Between (fun i => check i = true) 1906 1908 := fun _ hl hu => checked_in_range verified1906 hl hu
private theorem verified1908 : checkRange 1908 2 = true := rfl
private theorem half1908 : P199PureRanges.Between (fun i => check i = true) 1908 1910 := fun _ hl hu => checked_in_range verified1908 hl hu
private theorem verified1910 : checkRange 1910 2 = true := rfl
private theorem half1910 : P199PureRanges.Between (fun i => check i = true) 1910 1912 := fun _ hl hu => checked_in_range verified1910 hl hu
private theorem verified1912 : checkRange 1912 2 = true := rfl
private theorem half1912 : P199PureRanges.Between (fun i => check i = true) 1912 1914 := fun _ hl hu => checked_in_range verified1912 hl hu
private theorem verified1914 : checkRange 1914 2 = true := rfl
private theorem half1914 : P199PureRanges.Between (fun i => check i = true) 1914 1916 := fun _ hl hu => checked_in_range verified1914 hl hu
private theorem verified1916 : checkRange 1916 2 = true := rfl
private theorem half1916 : P199PureRanges.Between (fun i => check i = true) 1916 1918 := fun _ hl hu => checked_in_range verified1916 hl hu
private theorem verified1918 : checkRange 1918 2 = true := rfl
private theorem half1918 : P199PureRanges.Between (fun i => check i = true) 1918 1920 := fun _ hl hu => checked_in_range verified1918 hl hu
theorem block1872 : P199PureRanges.Between (fun i => check i = true) 1872 1920 := (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1872 (P199PureRanges.join half1874 half1876)) (P199PureRanges.join half1878 (P199PureRanges.join half1880 half1882))) (P199PureRanges.join (P199PureRanges.join half1884 (P199PureRanges.join half1886 half1888)) (P199PureRanges.join half1890 (P199PureRanges.join half1892 half1894)))) (P199PureRanges.join (P199PureRanges.join (P199PureRanges.join half1896 (P199PureRanges.join half1898 half1900)) (P199PureRanges.join half1902 (P199PureRanges.join half1904 half1906))) (P199PureRanges.join (P199PureRanges.join half1908 (P199PureRanges.join half1910 half1912)) (P199PureRanges.join half1914 (P199PureRanges.join half1916 half1918)))))
end P199.FiniteCarry.Pure
