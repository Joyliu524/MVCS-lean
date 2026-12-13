import MVCS

/-! Axiom audit: every main theorem should depend only on the three standard axioms
`propext`, `Classical.choice`, `Quot.sound` (no `sorryAx`). -/

-- Proposition 2.1 (corrected)
#print axioms MVCS.optimal_value_shift
#print axioms MVCS.shiftConst_ne_zero
#print axioms MVCS.minimizer_sigma_eq_k
#print axioms MVCS.minimizer_recovery
#print axioms MVCS.optimal_value_shift_lp
#print axioms MVCS.optimal_value_log_form
#print axioms MVCS.cor24_single_norm
-- DC decomposition / convex relaxation (Appendix A)
#print axioms MVCS.topSum_isLeast
#print axioms MVCS.rthLargest_eq_topSum_sub
#print axioms MVCS.convexOn_topSum_comp
#print axioms MVCS.convexOn_topSum_scores
-- Lemma 4.1
#print axioms MVCS.coverage_eq_of_exchangeable
#print axioms MVCS.conformal_coverage
#print axioms MVCS.mvcs_conformal_coverage
#print axioms MVCS.conformal_coverage_iid
#print axioms MVCS.conformal_coverage_lower
