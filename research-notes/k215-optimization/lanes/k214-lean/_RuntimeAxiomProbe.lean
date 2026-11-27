module
public import PA196.PhysicalEndpoint

/-! Transient read-only audit of the shared, pinned runtime.
No new definitions or proof targets. Delete after root records the exact output. -/
#print axioms M6.Zip.run_add
#print axioms M6.Zip.zR
#print axioms M6.Zip.not_halts_of_positive_invariant
#print axioms M6.Runtime.exec_sound
#print axioms M6.Runtime.sMatches_conc
#print axioms PA196.RuntimeContracts.sound
#print axioms PA196.RuntimeContracts.halt_sound
#print axioms PA196.Frame.rootFrame_effect
#print axioms M6.Source.readFile_incr
#print axioms M6.Source.readFile_decr
#print axioms M6.Source.readFile_increment_with_spare
#print axioms M6.Source.cycle_prefix_halting_iff
#print axioms PA196.PrimitiveSimulation.implements_inc
#print axioms PA196.PrimitiveSimulation.implements_dec
#print axioms PA196.PrimitiveSimulation.implements_halt
#print axioms PA196.CompilerCorrectness.source_nonhalt_to_physical
#print axioms PA196.Coverage.complete
#print axioms PA196.Startup.startup_exact
#print axioms PA196.PhysicalEndpoint.blank_nonhalting_of_source
#print axioms PA196.PhysicalEndpoint.source_halt_to_physical
#print axioms PA196.PhysicalEndpoint.blank_halting_iff_source
