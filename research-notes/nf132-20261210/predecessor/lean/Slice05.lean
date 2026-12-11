import Range
namespace Wall
set_option maxRecDepth 20000
set_option maxHeartbeats 60000000
theorem t640 : Span program 640 16 := span (by decide +kernel)
theorem t656 : Span program 656 16 := span (by decide +kernel)
theorem t672 : Span program 672 16 := span (by decide +kernel)
theorem t688 : Span program 688 16 := span (by decide +kernel)
theorem t704 : Span program 704 16 := span (by decide +kernel)
theorem t720 : Span program 720 16 := span (by decide +kernel)
theorem t736 : Span program 736 16 := span (by decide +kernel)
theorem t752 : Span program 752 16 := span (by decide +kernel)
theorem r640 : Span program 640 128 := (glue (s:=640) (m:=64) (n:=64) (glue (s:=640) (m:=32) (n:=32) (glue (s:=640) (m:=16) (n:=16) t640 t656) (glue (s:=672) (m:=16) (n:=16) t672 t688)) (glue (s:=704) (m:=32) (n:=32) (glue (s:=704) (m:=16) (n:=16) t704 t720) (glue (s:=736) (m:=16) (n:=16) t736 t752)))
#print axioms r640
end Wall
