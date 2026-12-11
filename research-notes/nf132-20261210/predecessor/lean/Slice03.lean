import Range
namespace Wall
set_option maxRecDepth 20000
set_option maxHeartbeats 60000000
theorem t384 : Span program 384 16 := span (by decide +kernel)
theorem t400 : Span program 400 16 := span (by decide +kernel)
theorem t416 : Span program 416 16 := span (by decide +kernel)
theorem t432 : Span program 432 16 := span (by decide +kernel)
theorem t448 : Span program 448 16 := span (by decide +kernel)
theorem t464 : Span program 464 16 := span (by decide +kernel)
theorem t480 : Span program 480 16 := span (by decide +kernel)
theorem t496 : Span program 496 16 := span (by decide +kernel)
theorem r384 : Span program 384 128 := (glue (s:=384) (m:=64) (n:=64) (glue (s:=384) (m:=32) (n:=32) (glue (s:=384) (m:=16) (n:=16) t384 t400) (glue (s:=416) (m:=16) (n:=16) t416 t432)) (glue (s:=448) (m:=32) (n:=32) (glue (s:=448) (m:=16) (n:=16) t448 t464) (glue (s:=480) (m:=16) (n:=16) t480 t496)))
#print axioms r384
end Wall
