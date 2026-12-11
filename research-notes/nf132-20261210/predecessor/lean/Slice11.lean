import Range
namespace Wall
set_option maxRecDepth 20000
set_option maxHeartbeats 60000000
theorem t1408 : Span program 1408 16 := span (by decide +kernel)
theorem t1424 : Span program 1424 16 := span (by decide +kernel)
theorem t1440 : Span program 1440 16 := span (by decide +kernel)
theorem t1456 : Span program 1456 16 := span (by decide +kernel)
theorem t1472 : Span program 1472 16 := span (by decide +kernel)
theorem t1488 : Span program 1488 16 := span (by decide +kernel)
theorem t1504 : Span program 1504 12 := span (by decide +kernel)
theorem r1408 : Span program 1408 108 := (glue (s:=1408) (m:=48) (n:=60) (glue (s:=1408) (m:=16) (n:=32) t1408 (glue (s:=1424) (m:=16) (n:=16) t1424 t1440)) (glue (s:=1456) (m:=32) (n:=28) (glue (s:=1456) (m:=16) (n:=16) t1456 t1472) (glue (s:=1488) (m:=16) (n:=12) t1488 t1504)))
#print axioms r1408
end Wall
