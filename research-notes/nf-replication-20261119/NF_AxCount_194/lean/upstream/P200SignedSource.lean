module
public import P200MachineSource
public meta import P200MachineSource
public import C200Raw
public meta import C200Raw
public import Q200SourceChunks
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P200.Source
/-- Every raw decoded register command is compared to the total CFG used by the logic proof. -/
theorem eq_raw (pc : Nat) (h : pc < siteCount) : program pc = C200.Raw.program pc := literal_decode_all pc h
end P200.Source
#print axioms P200.Source.eq_raw
