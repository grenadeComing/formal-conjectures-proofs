module

public import FormalConjecturesProofs

/-!
# Axiom Audit

Prints the transitive axioms of every formalized target theorem.
Expected output for all theorems: strictly a subset of
`[propext, Classical.choice, Quot.sound]`.
-/

#print axioms Arxiv.«0805.3777».isGenericRank_of_gt_critical
#print axioms EnomotoOtaConjecture.enomoto_ota_conjecture.variants.k_eq_one
#print axioms SandsSauerWoodrow.sands_sauer_woodrow.variants.two_colours_at_each_vertex
#print axioms Wall40.Flow.forced_core_of_minimum_fvs
