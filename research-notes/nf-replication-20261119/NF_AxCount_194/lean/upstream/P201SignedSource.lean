module
public import P201MachineSource
public meta import P201MachineSource
public import C201Raw
public meta import C201Raw
public import Q201SourceChunks
@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace P201.Source
/-- Every raw decoded register command is compared to the total CFG used by the logic proof. -/
theorem eq_raw (pc : Nat) (h : pc < siteCount) : program pc = C201.Raw.program pc := literal_decode_all pc h
end P201.Source
#print axioms P201.Source.eq_raw
