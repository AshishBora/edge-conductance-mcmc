import EdgeConductance

/-!
# Statements — Edge Conductance Estimation Using MCMC (Bora–Borkar–Garg–Sundaresan, Allerton 2016)

1-to-1 index of all formalized definitions, lemmas, theorems, corollaries, and
non-vacuity witnesses, matching `paper.pdf` section by section.
-/

namespace EdgeConductance.Statements

-- Section I-A: Graph, Random Walk, Stationary Distribution, Conductance Identities
#check @EdgeConductance.FiniteGraph.twoMNat_eq_two_mul_numEdgesNat
#check @EdgeConductance.FiniteGraph.sum_deg_eq_two_mul_numEdges
#check @EdgeConductance.FiniteGraph.sum_stationary
#check @EdgeConductance.FiniteGraph.detailed_balance
#check @EdgeConductance.FiniteGraph.stationary_invariant
#check @EdgeConductance.FiniteGraph.dAvg_eq_sum_sq_div_two_m
#check @EdgeConductance.FiniteGraph.dMin_le_dAvg
#check @EdgeConductance.FiniteGraph.dAvg_le_dMax
#check @EdgeConductance.FiniteGraph.abs_subset_diff_le_dTV
#check @EdgeConductance.FiniteGraph.conductance_avg_identity
#check @EdgeConductance.FiniteGraph.conductance_ge_one

-- Section II: Algorithm VisitBeforeReturn, Eq. (4), Work & Space Complexity
#check @EdgeConductance.VBR.conductanceEstimate_ge_one
#check @EdgeConductance.VBR.visitCount_eq_count
#check @EdgeConductance.VBR.eq4_edge_invariant
#check @EdgeConductance.VBR.eq4_running_average
#check @EdgeConductance.VBR.totalWork_le_worst_case
#check @EdgeConductance.VBR.expect_totalWork_stationary
#check @EdgeConductance.VBR.space_num_variables_le
#check @EdgeConductance.VBR.visitCount_le_length

-- Foundations: Unconditional Hoeffding's Inequality & Analytic Threshold Lemmas
#check @EdgeConductance.FinProb.hoeffding_mgf_bound
#check @EdgeConductance.FinProb.hoeffding_ineq
#check @EdgeConductance.R.cosh_le_exp_half_sq
#check @EdgeConductance.R.mul_exp_neg_le
#check @EdgeConductance.R.c2_mul_T_exp_le
#check @EdgeConductance.R.two_exp_le
#check @EdgeConductance.R.interval_count_le

-- Appendix A: Lemma 2 (External Bridge), Lemma 3 (Eq. 6), Lemma 4 (Eq. 7)
#check @EdgeConductance.PaulinMcDiarmid
#check @EdgeConductance.visitFreq_lipschitz
#check @EdgeConductance.visitFreq_expect_stationary
#check @EdgeConductance.lemma3_visit_concentration
#check @EdgeConductance.lemma4_phat_concentration

-- Section II & Appendix A: Theorem 1 & Explicit Sample Complexity
#check @EdgeConductance.conductance_error_le
#check @EdgeConductance.prob_conductance_error_le_union
#check @EdgeConductance.phat_scaled_bound_half_delta
#check @EdgeConductance.theorem1_visitBeforeReturn
#check @EdgeConductance.theorem1_sample_complexity_bound

-- Section II: Corollaries 1–3 (Resistance Relative Error & Union Bound Over Edges)
#check @EdgeConductance.resistance_rel_error_le
#check @EdgeConductance.corollary1_resistance_relative_error
#check @EdgeConductance.corollary2_union_bound_all_edges
#check @EdgeConductance.corollary3_all_edges_resistance_relative_error

-- Non-Vacuity Witness (Concrete Triangle Graph K_3)
#check @EdgeConductance.triangleGraph
#check @EdgeConductance.triangleGraph_degNat
#check @EdgeConductance.triangleGraph_numEdgesNat
#check @EdgeConductance.triangleGraph_regime_inhabited

-- Cross-Area Synthesis: Optimal Transport (Ollivier–Ricci) ↔ Electrical Networks ↔ Topology/UST ↔ MCMC
#check @EdgeConductance.dirichletEnergy_ge_one_add_half_triangles
#check @EdgeConductance.effectiveConductance_ge_one_add_half_triangles
#check @EdgeConductance.effectiveConductance_le_degree_bound
#check @EdgeConductance.couplingCost_ge_one_sub_triangles_div_dMaxPair
#check @EdgeConductance.ollivierRicci_le_triangles_div_dMaxPair
#check @EdgeConductance.dMaxPair_mul_kplus_le_triangles
#check @EdgeConductance.theoremA_curvature_conductance_sandwich
#check @EdgeConductance.completeGraph_effectiveConductance
#check @EdgeConductance.completeGraph_ollivierRicci
#check @EdgeConductance.theoremB_foster_ollivier_sum
#check @EdgeConductance.theoremB_betti_curvature_ceiling
#check @EdgeConductance.theoremB_regular_curvature_ceiling
#check @EdgeConductance.theoremB_ust_suppression
#check @EdgeConductance.abs_rmax_le_sub_le
#check @EdgeConductance.resistance_rel_error_le_div_L
#check @EdgeConductance.T1_thresh_curvature_scaling
#check @EdgeConductance.T2_thresh_curvature_scaling
#check @EdgeConductance.theoremC_curvature_amplified_vbr

end EdgeConductance.Statements
