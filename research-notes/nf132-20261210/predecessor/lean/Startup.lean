import Trail00
import Trail01
import Trail02
import Trail03
import Trail04
import Trail05
import Trail06
import Trail07
import Trail08
import Trail09
import Trail10
import Trail11
import Trail12
import Trail13
import Trail14
import Trail15
import Trail16
namespace Boot
set_option maxRecDepth 20000
theorem entire : Cut 311720 ⟨0,0,0,0⟩ ⟨128,-10,274713872420538041864322368655432125715868481986559110888568080741498517253055788670630615155913272997802689326576923634784597684376617934965963220,9891⟩ :=
  (cat (cat (cat (cat prefix0 prefix19200) (cat prefix38400 prefix57600)) (cat (cat prefix76800 prefix96000) (cat prefix115200 prefix134400))) (cat (cat (cat prefix153600 prefix172800) (cat prefix192000 prefix211200)) (cat (cat prefix230400 prefix249600) (cat prefix268800 (cat prefix288000 prefix307200)))))
theorem startup : run 311720 ⟨0,0,0,0⟩ = ⟨128,-10,274713872420538041864322368655432125715868481986559110888568080741498517253055788670630615155913272997802689326576923634784597684376617934965963220,9891⟩ := entire.result
#print axioms startup
end Boot
