import Range
namespace Wall
set_option maxRecDepth 20000
set_option maxHeartbeats 60000000
theorem t768 : Span program 768 16 := span (by decide +kernel)
theorem t784 : Span program 784 16 := span (by decide +kernel)
theorem t800 : Span program 800 16 := span (by decide +kernel)
theorem t816 : Span program 816 16 := span (by decide +kernel)
theorem t832 : Span program 832 16 := span (by decide +kernel)
theorem t848 : Span program 848 16 := span (by decide +kernel)
theorem t864 : Span program 864 16 := span (by decide +kernel)
theorem t880 : Span program 880 16 := span (by decide +kernel)
theorem r768 : Span program 768 128 := (glue (s:=768) (m:=64) (n:=64) (glue (s:=768) (m:=32) (n:=32) (glue (s:=768) (m:=16) (n:=16) t768 t784) (glue (s:=800) (m:=16) (n:=16) t800 t816)) (glue (s:=832) (m:=32) (n:=32) (glue (s:=832) (m:=16) (n:=16) t832 t848) (glue (s:=864) (m:=16) (n:=16) t864 t880)))
#print axioms r768
end Wall
