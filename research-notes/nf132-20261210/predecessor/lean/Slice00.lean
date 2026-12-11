import Range
namespace Wall
set_option maxRecDepth 20000
set_option maxHeartbeats 60000000
theorem t0 : Span program 0 16 := span (by decide +kernel)
theorem t16 : Span program 16 16 := span (by decide +kernel)
theorem t32 : Span program 32 16 := span (by decide +kernel)
theorem t48 : Span program 48 16 := span (by decide +kernel)
theorem t64 : Span program 64 16 := span (by decide +kernel)
theorem t80 : Span program 80 16 := span (by decide +kernel)
theorem t96 : Span program 96 16 := span (by decide +kernel)
theorem t112 : Span program 112 16 := span (by decide +kernel)
theorem r0 : Span program 0 128 := (glue (s:=0) (m:=64) (n:=64) (glue (s:=0) (m:=32) (n:=32) (glue (s:=0) (m:=16) (n:=16) t0 t16) (glue (s:=32) (m:=16) (n:=16) t32 t48)) (glue (s:=64) (m:=32) (n:=32) (glue (s:=64) (m:=16) (n:=16) t64 t80) (glue (s:=96) (m:=16) (n:=16) t96 t112)))
#print axioms r0
end Wall
