import Range
namespace Wall
set_option maxRecDepth 20000
set_option maxHeartbeats 60000000
theorem t1280 : Span program 1280 16 := span (by decide +kernel)
theorem t1296 : Span program 1296 16 := span (by decide +kernel)
theorem t1312 : Span program 1312 16 := span (by decide +kernel)
theorem t1328 : Span program 1328 16 := span (by decide +kernel)
theorem t1344 : Span program 1344 16 := span (by decide +kernel)
theorem t1360 : Span program 1360 16 := span (by decide +kernel)
theorem t1376 : Span program 1376 16 := span (by decide +kernel)
theorem t1392 : Span program 1392 16 := span (by decide +kernel)
theorem r1280 : Span program 1280 128 := (glue (s:=1280) (m:=64) (n:=64) (glue (s:=1280) (m:=32) (n:=32) (glue (s:=1280) (m:=16) (n:=16) t1280 t1296) (glue (s:=1312) (m:=16) (n:=16) t1312 t1328)) (glue (s:=1344) (m:=32) (n:=32) (glue (s:=1344) (m:=16) (n:=16) t1344 t1360) (glue (s:=1376) (m:=16) (n:=16) t1376 t1392)))
#print axioms r1280
end Wall
