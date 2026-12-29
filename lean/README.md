# Edge Conductance Estimation Using MCMC — Lean 4 Formalization

Zero-dependency Lean 4 (`leanprover/lean4:v4.23.0`) formalization of the theoretical results in:

> Ashish Bora, Vivek S. Borkar, Dinesh Garg, and Rajesh Sundaresan,
> *Edge Conductance Estimation Using MCMC*,
> 54th Annual Allerton Conference on Communication, Control, and Computing, 2016.

## Build & Verification

```bash
lake build
lake env lean Statements.lean
```

- **Toolchain:** `leanprover/lean4:v4.23.0`
- **External dependencies:** None (zero Mathlib / Batteries; self-contained `Q`, Cauchy `R`, Taylor `exp`, bisection `log`, finite probability spaces, Hoeffding's inequality, and graph theory).
- **Axioms:** Strictly standard Lean axioms (`[propext, Classical.choice, Quot.sound]` or subset); zero `sorry`, zero custom `axiom`s, zero `Lean.ofReduceBool` / `Lean.trustCompiler`.

## Module Architecture

| Module | Contents |
|---|---|
| `EdgeConductance/Rat.lean` | Quotient rationals `Q`, ordered field, `abs`, `pow`, Archimedean property |
| `EdgeConductance/Real.lean` | Cauchy reals `R`, ordered field, Cauchy completeness (`exists_limit`), `natSum`/`finSum`, `natCeil`/`natFloor` |
| `EdgeConductance/ExpLog.lean` | Taylor-series `exp`, bisection `log`, `cosh_le_exp_half_sq`, and the paper's analytic threshold lemmas (`c2_mul_T_exp_le`, `two_exp_le`, `interval_count_le`) |
| `EdgeConductance/FinProb.lean` | Finite probability spaces, expectation, union bounds, Markov's inequality, and **unconditional Hoeffding's inequality** |
| `EdgeConductance/Graph.lean` | Finite undirected graphs, Handshaking Lemma, stationary distribution `π_i = d_i/(2m)`, detailed balance, `d_avg`, `d_TV`, conductance identities |
| `EdgeConductance/Algorithm.lean` | Executable `VisitBeforeReturn`, Eq. (4) running-average invariant, average/worst-case work and space complexity bounds |
| `EdgeConductance/Concentration.lean` | Lemma 2 (`PaulinMcDiarmid` external bridge), Lemma 3 (Eq. 6), Lemma 4 (Eq. 7, repaired counting) |
| `EdgeConductance/Main.lean` | Theorem 1, explicit sample-complexity bound, Corollaries 1–3, and concrete `K_3` non-vacuity witness |
| `EdgeConductance/CurvatureBridge.lean` | Cross-area bridge: Ollivier–Ricci curvature ↔ Dirichlet effective conductance sandwich (Theorem A + `K_n` sharpness), Foster–Ollivier Betti-number ceiling & UST suppression (Theorem B), and curvature-amplified `VisitBeforeReturn` quadratic sample-complexity reduction (Theorem C) + `K_4` non-vacuity witnesses |
| `Statements.lean` | 1-to-1 paper-to-Lean index of all headline declarations |

## 1-to-1 Paper-to-Lean Mapping

| Paper Reference | Mathematical Statement | Lean Declaration | Status |
|---|---|---|---|
| Sec. I-A | Handshaking lemma `∑ d_i = 2m` | `FiniteGraph.sum_deg_eq_two_mul_numEdges` | Unconditional |
| Sec. I-A | Stationary distribution `∑ π_i = 1`, detailed balance, invariance | `FiniteGraph.sum_stationary`, `FiniteGraph.detailed_balance`, `FiniteGraph.stationary_invariant` | Unconditional |
| Sec. I-A | Average degree `d_avg = (∑ d_i^2)/(2m)`, `d_min ≤ d_avg ≤ d_max` | `FiniteGraph.dAvg_eq_sum_sq_div_two_m`, `FiniteGraph.dMin_le_dAvg`, `FiniteGraph.dAvg_le_dMax` | Unconditional |
| Sec. I-A | Total variation bound `|P(A) - Q(A)| ≤ d_TV(P, Q)` | `FiniteGraph.abs_subset_diff_le_dTV` | Unconditional |
| Sec. I-A, Eq. (1) | `G_ij = (d_i/2)p_ij + (d_j/2)p_ji` and `G_ij ≥ 1` | `FiniteGraph.conductance_avg_identity`, `FiniteGraph.conductance_ge_one` | Unconditional |
| Sec. II, Alg. & Eq. (4) | `VisitBeforeReturn` running average `p_hat_ij = (∑ p_tilde_ij^k) / N_i` | `VBR.eq4_edge_invariant`, `VBR.eq4_running_average`, `VBR.visitCount_eq_count` | Unconditional |
| Sec. II, Thm. 1 (Work/Space) | `O(d_avg T)` average, `O(d_max T)` worst-case, `O(m log T)` space | `VBR.expect_totalWork_stationary`, `VBR.totalWork_le_worst_case`, `VBR.space_num_variables_le`, `VBR.visitCount_le_length` | Unconditional |
| App. A, Lemma 2 (Eq. 5) | Markov-chain McDiarmid (Paulin [10] Cor. 2.11, cited without proof) | `PaulinMcDiarmid` | External bridge hypothesis |
| App. A, Lemma 3 (Eq. 6) | `P(|N_i/T - π_i| ≥ ε) ≤ 2 exp(-2Tε^2 / (9 t_mix))` | `lemma3_visit_concentration` | Proved from Lemma 2 |
| App. A, Hoeffding [11] | `P(|S_K/K| ≥ ε) ≤ 2 exp(-Kε^2 / 2)` for i.i.d. `X_k ∈ [-1, 1]` | `FinProb.hoeffding_ineq` | Unconditional (proved from scratch) |
| App. A, Lemma 4 (Eq. 7) | `P(|p_hat_ij - p_ij| ≥ ε) ≤ 2 exp(-2Tε^2/(9 t_mix)) + 8εT exp(-ε^2 T π_i / 4)` | `lemma4_phat_concentration` | Proved from Lemma 3 + Hoeffding (repaired) |
| App. A, Eq. (9)–(10) | Error decomposition & scaled union bound | `conductance_error_le`, `prob_conductance_error_le_union`, `phat_scaled_bound_half_delta` | Unconditional / from Lemma 4 |
| Sec. II & App. A, **Theorem 1** | `P(|G_hat_ij - G_ij| ≥ ε) ≤ δ` for `T ≥ max{d_i/ε, d_j/ε, T_1^i, T_2^i, T_1^j, T_2^j}` | `theorem1_visitBeforeReturn`, `theorem1_sample_complexity_bound` | Proved from Lemma 4 |
| Sec. II, **Corollary 1** | Relative error on effective resistance `P(|R_hat_ij - R_ij|/R_ij ≥ ε) ≤ δ` | `resistance_rel_error_le`, `corollary1_resistance_relative_error` | Unconditional |
| Sec. II, **Corollary 2** | Union bound over all edges `P(∃ e ∈ E, |G_hat_e - G_e| ≥ ε) ≤ δ` | `corollary2_union_bound_all_edges` | Unconditional |
| Sec. II, **Corollary 3** | Simultaneous relative resistance bound over all edges | `corollary3_all_edges_resistance_relative_error` | Unconditional |
| Audit witness | Non-vacuity of graph and parameter regime `0 < ε < d_ij^2/(4m)` | `triangleGraph`, `triangleGraph_regime_inhabited` | Unconditional |
| Cross-area, **Theorem A** | Optimal-transport to Dirichlet conductance sandwich `1 + (D_ij/2)κ_+ ≤ 1 + t_ij/2 ≤ G_ij ≤ 1 + (d_i-1)(d_j-1)/(d_i+d_j-2)` + `K_n` sharpness | `theoremA_curvature_conductance_sandwich`, `completeGraph_effectiveConductance`, `completeGraph_ollivierRicci` | Unconditional |
| Cross-area, **Theorem B** | Foster–Ollivier sum, Betti-number ceiling `c ≤ 2(M - (n-1))/(n-1)`, regular ceiling `κ_0 ≤ n/(n-1) - 2/d`, UST inclusion suppression | `theoremB_foster_ollivier_sum`, `theoremB_betti_curvature_ceiling`, `theoremB_regular_curvature_ceiling`, `theoremB_ust_suppression` | Unconditional (given Foster/Kirchhoff identities) |
| Cross-area, **Theorem C** | Curvature-clipped `VisitBeforeReturn` quadratic `L^2 = (1 + (D_ij/2)κ_+)^2` sample-complexity reduction for relative resistance error | `resistance_rel_error_le_div_L`, `T1_thresh_curvature_scaling`, `T2_thresh_curvature_scaling`, `theoremC_curvature_amplified_vbr` | Proved from Theorem A + Lemma 4 |

## Mathematical Audit Notes

1. **Off-by-one bug in Lemma 4's intermediate counting step (p. 7):** The paper bounds the number of integers in `[⌈T(π_i - ε)⌉, ⌊T(π_i + ε)⌋]` by `2⌈εT⌉`, which fails when both endpoints are integers (e.g., `Tπ_i = 10, εT = 2` has 5 integers vs. `2⌈2⌉ = 4`). In `R.interval_count_le` and `lemma4_phat_concentration`, we prove the exact bound `⌊b⌋ - ⌈a⌉ + 1 ≤ 2εT + 1 ≤ 3εT ≤ 4εT` for `εT ≥ 1`, recovering the paper's final `8εT exp(-ε^2 T π_i / 4)` cleanly and also relaxing `T > 1/ε` to `T ≥ 1/ε` (matching Theorem 1's `T = max{d_i/ε, ...}`).
2. **Typo in Lemma 4 (p. 6):** `"T(π_i - ε) ≥ π_i/2"` omits the factor `T`; the proof actually uses `T(π_i - ε) ≥ Tπ_i/2`, which we prove cleanly.
3. **First-excursion model subtlety (p. 2 & p. 6):** Since `VisitBeforeReturn` initializes `X_1 ~ π` and `p_tilde_ij = 0`, the very first excursion `k = 1` before the first visit to `i` is not identically distributed to `Bernoulli(p_ij)` (subsequent excursions `k ≥ 2` are i.i.d. by the strong Markov property). We formalize both the exact online invariant (Eq. 4) in `EdgeConductance/Algorithm.lean` and the paper's i.i.d. excursion model in `EdgeConductance/Concentration.lean`.
4. **External bridge transparency:** Lemma 2 (Paulin [10] Cor. 2.11) is cited without proof in the paper and is modeled explicitly as the `PaulinMcDiarmid` hypothesis structure rather than a global Lean `axiom`.
