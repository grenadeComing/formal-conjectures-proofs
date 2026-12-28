module

public import FormalConjecturesProofs

/-!
# Axiom Audit

Prints the transitive axioms of every formalized target theorem.
Expected output for all theorems: strictly a subset of
`[propext, Classical.choice, Quot.sound]`.
-/

#print axioms Arxiv.«0805.3777».isGenericRank_of_gt_critical
#print axioms Arxiv.«0805.3777».isGenericRank_of_eq_critical
#print axioms Arxiv.«0805.3777».isMaxRank_two
#print axioms EnomotoOtaConjecture.enomoto_ota_conjecture.variants.k_eq_one
#print axioms SandsSauerWoodrow.sands_sauer_woodrow.variants.two_colours_at_each_vertex
#print axioms Wall40.Flow.forced_core_of_minimum_fvs
#print axioms Wall40.Block.eight_full
#print axioms Wall40.Block.counterexample_fourteen_signature
#print axioms Arxiv.«2603.29973».integrality_two
#print axioms FC.forestCut29
#print axioms FC.forestCut_large
#print axioms FC.forestCut_small
#print axioms FC.forestCut_recovers19
#print axioms PostCorrespondenceProblem.pcp_two_decidable
#print axioms ErdosHanani.erdos_hanani_packing
#print axioms NakaiConjecture.mount_villamayor_curve_theorem
#print axioms OpenQuantumProblem18.qubit_binegativity
