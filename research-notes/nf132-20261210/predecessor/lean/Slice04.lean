import Range
namespace Wall
set_option maxRecDepth 20000
set_option maxHeartbeats 60000000
theorem t512 : Span program 512 16 := span (by decide +kernel)
theorem t528 : Span program 528 16 := span (by decide +kernel)
theorem t544 : Span program 544 16 := span (by decide +kernel)
theorem t560 : Span program 560 16 := span (by decide +kernel)
theorem t576 : Span program 576 16 := span (by decide +kernel)
theorem t592 : Span program 592 16 := span (by decide +kernel)
theorem t608 : Span program 608 16 := span (by decide +kernel)
theorem t624 : Span program 624 16 := span (by decide +kernel)
theorem r512 : Span program 512 128 := (glue (s:=512) (m:=64) (n:=64) (glue (s:=512) (m:=32) (n:=32) (glue (s:=512) (m:=16) (n:=16) t512 t528) (glue (s:=544) (m:=16) (n:=16) t544 t560)) (glue (s:=576) (m:=32) (n:=32) (glue (s:=576) (m:=16) (n:=16) t576 t592) (glue (s:=608) (m:=16) (n:=16) t608 t624)))
#print axioms r512
end Wall
