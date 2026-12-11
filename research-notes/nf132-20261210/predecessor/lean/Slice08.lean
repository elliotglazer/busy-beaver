import Range
namespace Wall
set_option maxRecDepth 20000
set_option maxHeartbeats 60000000
theorem t1024 : Span program 1024 16 := span (by decide +kernel)
theorem t1040 : Span program 1040 16 := span (by decide +kernel)
theorem t1056 : Span program 1056 16 := span (by decide +kernel)
theorem t1072 : Span program 1072 16 := span (by decide +kernel)
theorem t1088 : Span program 1088 16 := span (by decide +kernel)
theorem t1104 : Span program 1104 16 := span (by decide +kernel)
theorem t1120 : Span program 1120 16 := span (by decide +kernel)
theorem t1136 : Span program 1136 16 := span (by decide +kernel)
theorem r1024 : Span program 1024 128 := (glue (s:=1024) (m:=64) (n:=64) (glue (s:=1024) (m:=32) (n:=32) (glue (s:=1024) (m:=16) (n:=16) t1024 t1040) (glue (s:=1056) (m:=16) (n:=16) t1056 t1072)) (glue (s:=1088) (m:=32) (n:=32) (glue (s:=1088) (m:=16) (n:=16) t1088 t1104) (glue (s:=1120) (m:=16) (n:=16) t1120 t1136)))
#print axioms r1024
end Wall
