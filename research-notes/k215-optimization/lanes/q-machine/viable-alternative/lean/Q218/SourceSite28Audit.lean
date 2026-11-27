module
public import Q218.SourceSite28

#print axioms Q218.SourceSite28.checked
#print axioms Q218.SourceSite28.literal_reach
#print axioms Q218.SourceSite28.register_effect
#print axioms Q218.SourceSite28.source_effect
#check Q218.SourceSite28.literal_reach
#check Q218.SourceSite28.source_effect

-- A different physical register effect must not validate as this instruction.
example : Q218.RuntimeContracts.check 240
    ⟨none, Q218.RuntimeContracts.rootFrame Q218.SourceSite28.sourcePath,
      Q218.RuntimeContracts.rootFrame Q218.SourceSite28.targetPath 0 (.inc 2)⟩ = false := by
  decide +kernel
