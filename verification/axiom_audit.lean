import LeanAllPapers

/-!
Axiom audit for representative theorems.

Run with `lake env lean verification/axiom_audit.lean`, or through
`python3 verification/check_axioms.py`, which fails if any audited theorem
depends on an axiom outside Lean's standard set
(`propext`, `Classical.choice`, `Quot.sound`) — in particular on
`sorryAx` or `Lean.trustCompiler`.
-/

#print axioms LeanAllPapers.StructuralBalance.balancedIffPartition
#print axioms LeanAllPapers.Consistency.SixConstraints.consistent
#print axioms LeanAllPapers.Consistency.PerformanceFee.reward_le_cap
#print axioms LeanAllPapers.Consistency.SophaxisGate.violation_iff_some_missing
#print axioms LeanAllPapers.Antinatalism.Universalization.universal_compliance_consistent
#print axioms LeanAllPapers.Antinatalism.Universalization.extinction_objection_with_bridges
#print axioms LeanAllPapers.PopulationEthics.Paradoxes.repugnant_from_total
#print axioms LeanAllPapers.PopulationEthics.Agreement.consistency_does_not_pick_principle
#print axioms LeanAllPapers.Universalization.BoysSchoolsUniversal.universal_boys_only_contradicts_provision
#print axioms LeanAllPapers.Universalization.SelfCorrectionUniversal.universal_correction_preserves_history
