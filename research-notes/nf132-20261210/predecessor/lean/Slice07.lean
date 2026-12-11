import Range
namespace Wall
set_option maxRecDepth 20000
set_option maxHeartbeats 60000000
theorem t896 : Span program 896 16 := span (by decide +kernel)
theorem t912 : Span program 912 16 := span (by decide +kernel)
theorem t928 : Span program 928 16 := span (by decide +kernel)
theorem t944 : Span program 944 16 := span (by decide +kernel)
theorem t960 : Span program 960 16 := span (by decide +kernel)
theorem t976 : Span program 976 16 := span (by decide +kernel)
theorem t992 : Span program 992 16 := span (by decide +kernel)
theorem t1008 : Span program 1008 16 := span (by decide +kernel)
theorem r896 : Span program 896 128 := (glue (s:=896) (m:=64) (n:=64) (glue (s:=896) (m:=32) (n:=32) (glue (s:=896) (m:=16) (n:=16) t896 t912) (glue (s:=928) (m:=16) (n:=16) t928 t944)) (glue (s:=960) (m:=32) (n:=32) (glue (s:=960) (m:=16) (n:=16) t960 t976) (glue (s:=992) (m:=16) (n:=16) t992 t1008)))
#print axioms r896
end Wall
