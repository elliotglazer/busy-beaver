module
public import P198ArithmeticReturnFinite
public import P198MachineBitsWord
public import P198MachineSelectorRoundtrip
@[expose] public section
namespace P198.ArithmeticReturn
open NF210 NF210.TM P198.KernelRightShift
theorem checked_return {s : Source.Site} {selected : Bool} (h : Spec s selected) :
    let word := stageWord s selected
    WordRun returnState CS198.Table.decoderRoot word word (initialHead s selected : Int)
      (finalHead s selected : Int) (duration s selected) := by
  dsimp only
  constructor
  · rfl
  · intro anchor outside
    have run := (NF192.KernelBits.run_sound CS198.Table.machine _ anchor outside _ _ _ h.1 h.2).2
    simpa only [NF192.KernelBits.embed, BitsWord.tape_encode, configuration] using run

end P198.ArithmeticReturn
