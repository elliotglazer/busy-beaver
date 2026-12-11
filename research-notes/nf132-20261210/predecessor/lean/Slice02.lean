import Range
namespace Wall
set_option maxRecDepth 20000
set_option maxHeartbeats 60000000
theorem t256 : Span program 256 16 := span (by decide +kernel)
theorem t272 : Span program 272 16 := span (by decide +kernel)
theorem t288 : Span program 288 16 := span (by decide +kernel)
theorem t304 : Span program 304 16 := span (by decide +kernel)
theorem t320 : Span program 320 16 := span (by decide +kernel)
theorem t336 : Span program 336 16 := span (by decide +kernel)
theorem t352 : Span program 352 16 := span (by decide +kernel)
theorem t368 : Span program 368 16 := span (by decide +kernel)
theorem r256 : Span program 256 128 := (glue (s:=256) (m:=64) (n:=64) (glue (s:=256) (m:=32) (n:=32) (glue (s:=256) (m:=16) (n:=16) t256 t272) (glue (s:=288) (m:=16) (n:=16) t288 t304)) (glue (s:=320) (m:=32) (n:=32) (glue (s:=320) (m:=16) (n:=16) t320 t336) (glue (s:=352) (m:=16) (n:=16) t352 t368)))
#print axioms r256
end Wall
