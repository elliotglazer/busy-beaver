import Range
namespace Wall
set_option maxRecDepth 20000
set_option maxHeartbeats 60000000
theorem t128 : Span program 128 16 := span (by decide +kernel)
theorem t144 : Span program 144 16 := span (by decide +kernel)
theorem t160 : Span program 160 16 := span (by decide +kernel)
theorem t176 : Span program 176 16 := span (by decide +kernel)
theorem t192 : Span program 192 16 := span (by decide +kernel)
theorem t208 : Span program 208 16 := span (by decide +kernel)
theorem t224 : Span program 224 16 := span (by decide +kernel)
theorem t240 : Span program 240 16 := span (by decide +kernel)
theorem r128 : Span program 128 128 := (glue (s:=128) (m:=64) (n:=64) (glue (s:=128) (m:=32) (n:=32) (glue (s:=128) (m:=16) (n:=16) t128 t144) (glue (s:=160) (m:=16) (n:=16) t160 t176)) (glue (s:=192) (m:=32) (n:=32) (glue (s:=192) (m:=16) (n:=16) t192 t208) (glue (s:=224) (m:=16) (n:=16) t224 t240)))
#print axioms r128
end Wall
