module
public import P200MachineSourceData

@[expose] public section
namespace P199.Source
export P200.Source (Primitive Site packedSites siteCount siteAt)
end P199.Source
namespace P199.Source.Primitive
export P200.Source.Primitive (inc dec brk cont)
end P199.Source.Primitive
