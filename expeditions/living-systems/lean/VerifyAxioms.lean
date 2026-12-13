/-
Prints the axioms each theorem depends on. Expected: nothing beyond
`propext` and `Quot.sound` anywhere (many print "does not depend on any
axioms"). In particular no `Classical.choice`, no `sorryAx`, and no
`Lean.ofReduceBool` / `Lean.trustCompiler` (compiled evaluation is not used).
-/
import LifeIdentities
import GeneticCode

#print axioms Bi0.price
#print axioms Bi0.variance_nonneg
#print axioms Bi0.mean_fitness_does_not_fall
#print axioms Bi0.two_level_selection
#print axioms Bi0.moebius_minor
#print axioms Bi0.cross_ratio_invariant
#print axioms Bi0.moebius_compose
#print axioms Bi0.hill2_breaks_cross_ratio
#print axioms Bi0.hardy_weinberg_alleles_kept
#print axioms Bi0.hardy_weinberg_after_one_round
#print axioms Bi0.hardy_weinberg_fixed
#print axioms Bi0.scaling_comparison_unit_free
#print axioms Bi0.Code.std_length
#print axioms Bi0.Code.fourfold_count
#print axioms Bi0.Code.rumer_exchange
#print axioms Bi0.Code.rumer_count
#print axioms Bi0.Code.rumer_same_at_both
#print axioms Bi0.Code.third_base_T_C
#print axioms Bi0.Code.third_base_A_G
#print axioms Bi0.Code.nbrs_count
#print axioms Bi0.Code.std_witness
#print axioms Bi0.Code.std_not_lumpable
#print axioms Bi0.Code.first_base_code_lumpable
