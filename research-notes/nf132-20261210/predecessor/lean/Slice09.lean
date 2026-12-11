import Range
namespace Wall
set_option maxRecDepth 20000
set_option maxHeartbeats 60000000
theorem t1152 : Span program 1152 16 := span (by decide +kernel)
theorem t1168 : Span program 1168 16 := span (by decide +kernel)
theorem t1184 : Span program 1184 16 := span (by decide +kernel)
theorem t1200 : Span program 1200 16 := span (by decide +kernel)
theorem t1216 : Span program 1216 16 := span (by decide +kernel)
theorem t1232 : Span program 1232 16 := span (by decide +kernel)
theorem t1248 : Span program 1248 16 := span (by decide +kernel)
theorem t1264 : Span program 1264 16 := span (by decide +kernel)
theorem r1152 : Span program 1152 128 := (glue (s:=1152) (m:=64) (n:=64) (glue (s:=1152) (m:=32) (n:=32) (glue (s:=1152) (m:=16) (n:=16) t1152 t1168) (glue (s:=1184) (m:=16) (n:=16) t1184 t1200)) (glue (s:=1216) (m:=32) (n:=32) (glue (s:=1216) (m:=16) (n:=16) t1216 t1232) (glue (s:=1248) (m:=16) (n:=16) t1248 t1264)))
#print axioms r1152
end Wall
