module
public import P200MachineSource
public import P199MachineSourceData

@[expose] public section
namespace P199.Source
export P200.Source (Registers setReg Command Config lowKey highKey searchLeaf destination findBit cutOnce cut plus decode program execute step advance advance_add)
end P199.Source
namespace P199.Source.Command
export P200.Source.Command (inc dec jump)
end P199.Source.Command
namespace P199.Source.Config
export P200.Source.Config (active halted)
end P199.Source.Config
