import Slice00
import Slice01
import Slice02
import Slice03
import Slice04
import Slice05
import Slice06
import Slice07
import Slice08
import Slice09
import Slice10
import Slice11
namespace Wall
theorem ready : Closed program := full (glue (s:=0) (m:=768) (n:=748) (glue (s:=0) (m:=384) (n:=384) (glue (s:=0) (m:=128) (n:=256) r0 (glue (s:=128) (m:=128) (n:=128) r128 r256)) (glue (s:=384) (m:=128) (n:=256) r384 (glue (s:=512) (m:=128) (n:=128) r512 r640))) (glue (s:=768) (m:=384) (n:=364) (glue (s:=768) (m:=128) (n:=256) r768 (glue (s:=896) (m:=128) (n:=128) r896 r1024)) (glue (s:=1152) (m:=128) (n:=236) r1152 (glue (s:=1280) (m:=128) (n:=108) r1280 r1408))))
#print axioms ready
end Wall
