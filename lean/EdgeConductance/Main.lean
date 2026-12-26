import EdgeConductance.Algorithm
import EdgeConductance.Concentration

/-!
# EdgeConductance.Main

Main theoretical results of Bora–Borkar–Garg–Sundaresan (Allerton 2016),
*Edge Conductance Estimation Using MCMC*:
- Pointwise error decomposition (`conductance_error_le`)
- Eq. (9) union bound (`prob_conductance_error_le_union`)
- Eq. (10) scaled concentration (`phat_scaled_concentration`)
- **Theorem 1 (`theorem1_visitBeforeReturn`):** Sample complexity & probabilistic guarantee
  for `VisitBeforeReturn`, plus explicit non-asymptotic `O~` upper bound (`theorem1_sample_complexity_bound`)
- **Corollary 1 (`corollary1_resistance_relative_error`):** Relative error on effective resistances
- **Corollary 2 (`corollary2_union_bound_all_edges`):** Simultaneous bound over all edges
- **Corollary 3 (`corollary3_all_edges_resistance_relative_error`):** Simultaneous relative resistance bound
- **Non-vacuity witness (`triangleGraph`):** Concrete `K_3` graph verifying all hypotheses are inhabited
-/

namespace EdgeConductance

open R

/-! ### Pointwise & Union-Bound Error Decomposition (Proof of Theorem 1, Eq. 9) -/

/-- Clipping at `1` never increases distance to any target `Gij ≥ 1`:
    `|max(1, x) - Gij| ≤ |x - Gij|`. -/
theorem abs_rmax_one_sub_le {x Gij : R} (hG : 1 ≤ Gij) :
    abs (rmax 1 x - Gij) ≤ abs (x - Gij) := by
  unfold rmax
  by_cases hx : 1 ≤ x
  · simp only [hx, ↓reduceIte]; exact le_refl _
  · simp only [hx, ↓reduceIte]
    have hx_lt : x < 1 := not_le.mp hx
    have h1 : 1 - Gij ≤ 0 := by
      have := add_le_add_right hG (-Gij); rwa [add_neg_cancel] at this
    have h2 : x - Gij ≤ 1 - Gij := add_le_add_right hx_lt.1 (-Gij)
    have h3 : x - Gij ≤ 0 := le_trans h2 h1
    have habs1 : abs (1 - Gij) = -(1 - Gij) := by
      unfold abs; by_cases h0 : 0 ≤ 1 - Gij
      · have heq : 1 - Gij = 0 := le_antisymm h1 h0
        rw [heq, if_pos (le_refl 0), neg_zero]
      · exact if_neg h0
    have habs2 : abs (x - Gij) = -(x - Gij) := by
      unfold abs; by_cases h0 : 0 ≤ x - Gij
      · have heq : x - Gij = 0 := le_antisymm h3 h0
        rw [heq, if_pos (le_refl 0), neg_zero]
      · exact if_neg h0
    rw [habs1, habs2]
    exact neg_le_neg h2

/-- **Pointwise Error Bound (Proof of Theorem 1, p. 7):**
    Given `Gij ≥ 1`, `Gij = (di / 2) * pij + (dj / 2) * pji`, and
    `Ghat = max(1, (di / 2) * pHat_ij + (dj / 2) * pHat_ji)`,
    `|Ghat - Gij| ≤ (di / 2) * |pHat_ij - pij| + (dj / 2) * |pHat_ji - pji|`. -/
theorem conductance_error_le {di dj pij pji pHat_ij pHat_ji Gij : R}
    (hdi : 0 ≤ di) (hdj : 0 ≤ dj) (hG1 : 1 ≤ Gij)
    (hGeq : Gij = (di / 2) * pij + (dj / 2) * pji) :
    abs (rmax 1 ((di / 2) * pHat_ij + (dj / 2) * pHat_ji) - Gij) ≤
    (di / 2) * abs (pHat_ij - pij) + (dj / 2) * abs (pHat_ji - pji) := by
  have h1 := abs_rmax_one_sub_le (x := (di / 2) * pHat_ij + (dj / 2) * pHat_ji) hG1
  have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
  have hdiff : ((di / 2) * pHat_ij + (dj / 2) * pHat_ji) - Gij =
      (di / 2) * (pHat_ij - pij) + (dj / 2) * (pHat_ji - pji) := by
    rw [hGeq, sub_eq_add_neg, neg_add, sub_eq_add_neg, sub_eq_add_neg,
      left_distrib, left_distrib, mul_neg, mul_neg]
    rw [add_assoc ((di / 2) * pHat_ij), ← add_assoc ((dj / 2) * pHat_ji),
      add_comm ((dj / 2) * pHat_ji) (-((di / 2) * pij)),
      add_assoc (-((di / 2) * pij)), ← add_assoc ((di / 2) * pHat_ij)]
  rw [hdiff] at h1
  have htri := abs_add ((di / 2) * (pHat_ij - pij)) ((dj / 2) * (pHat_ji - pji))
  rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hdi h2pos.1),
    abs_of_nonneg (div_nonneg hdj h2pos.1)] at htri
  exact le_trans h1 htri

/-- **Eq. (9) of the paper (Union Bound Reduction):**
    `P(|G_hat_ij - G_ij| ≥ ε) ≤ P(|p_hat_ij - p_ij| ≥ ε / d_i) + P(|p_hat_ji - p_ji| ≥ ε / d_j)`. -/
theorem prob_conductance_error_le_union {Ω : Nat} (P : FinProb Ω)
    {di dj pij pji Gij ε : R} {pHat_ij pHat_ji : Fin Ω → R}
    (hdi : 0 < di) (hdj : 0 < dj) (hG1 : 1 ≤ Gij)
    (hGeq : Gij = (di / 2) * pij + (dj / 2) * pji) :
    P.prob (fun ω => ε ≤ abs (rmax 1 ((di / 2) * pHat_ij ω + (dj / 2) * pHat_ji ω) - Gij)) ≤
    P.prob (fun ω => ε / di ≤ abs (pHat_ij ω - pij)) +
    P.prob (fun ω => ε / dj ≤ abs (pHat_ji ω - pji)) := by
  have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
  have hsub : ∀ ω,
      ε ≤ abs (rmax 1 ((di / 2) * pHat_ij ω + (dj / 2) * pHat_ji ω) - Gij) →
      (ε / di ≤ abs (pHat_ij ω - pij)) ∨ (ε / dj ≤ abs (pHat_ji ω - pji)) := by
    intro ω hω
    have herr := le_trans hω (conductance_error_le hdi.1 hdj.1 hG1 hGeq)
    -- If neither holds, then `(di/2)|...| < ε/2` and `(dj/2)|...| < ε/2`, sum `< ε`, contradiction!
    exact Classical.byContradiction fun hnor => by
      have h1 : abs (pHat_ij ω - pij) < ε / di := not_le.mp (fun h => hnor (Or.inl h))
      have h2 : abs (pHat_ji ω - pji) < ε / dj := not_le.mp (fun h => hnor (Or.inr h))
      have hm1 := mul_lt_mul_of_pos_left h1 (div_pos hdi h2pos)
      have hm2 := mul_lt_mul_of_pos_left h2 (div_pos hdj h2pos)
      have hr1 : (di / 2) * (ε / di) = ε / 2 := by
        show (di * (2 : R).inv) * (ε * di.inv) = ε * (2 : R).inv
        rw [mul_comm di (2 : R).inv, mul_assoc (2 : R).inv di, mul_comm ε di.inv,
          ← mul_assoc di di.inv ε, mul_inv_cancel hdi.2.symm, one_mul, mul_comm]
      have hr2 : (dj / 2) * (ε / dj) = ε / 2 := by
        show (dj * (2 : R).inv) * (ε * dj.inv) = ε * (2 : R).inv
        rw [mul_comm dj (2 : R).inv, mul_assoc (2 : R).inv dj, mul_comm ε dj.inv,
          ← mul_assoc dj dj.inv ε, mul_inv_cancel hdj.2.symm, one_mul, mul_comm]
      rw [hr1] at hm1
      rw [hr2] at hm2
      have hsum : (di / 2) * abs (pHat_ij ω - pij) + (dj / 2) * abs (pHat_ji ω - pji) < ε / 2 + ε / 2 :=
        lt_trans (add_lt_add_right hm1 _) (add_lt_add_left hm2 _)
      rw [half_add_half] at hsum
      exact (lt_iff_le_not_le.mp hsum).2 herr
  exact le_trans (P.prob_mono hsub) (P.prob_union_le _ _)

/-! ### Paper's Exact Thresholds `T_1^i`, `T_2^i`, and Eq. (10) (Proof of Theorem 1, p. 7) -/

/-- `T_1^i := (16 * m * d_i / ε^2) * log (256 * m / (ε * δ))` (p. 7 of the paper). -/
noncomputable def T1_thresh {n : Nat} (G : FiniteGraph n) (i : Fin n) (ε δ : R) : R :=
  (16 * G.numEdges * G.deg i) / (ε * ε) * log (256 * G.numEdges / (ε * δ))

/-- `T_2^i := (9 * d_i^2 * t_mix / (2 * ε^2)) * log (8 / δ)` (p. 7 of the paper). -/
noncomputable def T2_thresh {n : Nat} (G : FiniteGraph n) (i : Fin n) (tMix ε δ : R) : R :=
  (9 * (G.deg i * G.deg i) * tMix) / (2 * (ε * ε)) * log (8 / δ)

/-- Combined threshold `T = max {d_i/ε, d_j/ε, T_1^i, T_2^i, T_1^j, T_2^j}` (p. 7 of the paper). -/
noncomputable def T_req_edge {n : Nat} (G : FiniteGraph n) (i j : Fin n) (tMix ε δ : R) : R :=
  rmax (rmax (G.deg i / ε) (G.deg j / ε))
    (rmax (rmax (T1_thresh G i ε δ) (T2_thresh G i tMix ε δ))
          (rmax (T1_thresh G j ε δ) (T2_thresh G j tMix ε δ)))

/-- **Eq. (10) of the paper + threshold evaluation:**
    Substituting `ε / d_i` into Lemma 4 and choosing `T ≥ max(d_i / ε, T_1^i, T_2^i)`
    ensures `P(|p_hat_ij - p_ij| ≥ ε / d_i) ≤ δ / 2`. -/
theorem phat_scaled_bound_half_delta {n T Ω : Nat} (G : FiniteGraph n) (P : FinProb Ω)
    (tMix : R) (i j : Fin n) (pij : R)
    (Ni : Fin Ω → Nat) (pHat : Fin Ω → R) (pTilde : Nat → Fin Ω → R)
    (hm : 0 < G.numEdgesNat) (hT : 0 < T) (hdi : 0 < G.degNat i) (htMix : 0 < tMix)
    (hpij0 : 0 ≤ pij) (hpij1 : pij ≤ 1)
    (hNi_conc : ∀ r : R, 0 ≤ r →
      P.prob (fun ω => r ≤ abs (ofNat (Ni ω) / ofNat T - G.stationary i)) ≤
      2 * exp (-(2 * ofNat T * (r * r)) / (9 * tMix)))
    (hpHat_eq : ∀ ω, 0 < Ni ω →
      pHat ω = natSum (Ni ω) (fun k => pTilde k ω) / ofNat (Ni ω))
    (hpTilde_bounds : ∀ k ω, 0 ≤ pTilde k ω ∧ pTilde k ω ≤ 1)
    (hpTilde_mean : ∀ k, P.expect (pTilde k) = pij)
    (hpTilde_indep : ∀ K : Nat, P.MutuallyIndep K (fun k ω => pTilde k ω - pij))
    {ε δ : R} (hε_pos : 0 < ε) (hδ_pos : 0 < δ)
    (hε_ub : ε < (G.dMinPair i j * G.dMinPair i j) / (4 * G.numEdges))
    (hT_di : G.deg i / ε ≤ ofNat T)
    (hT1 : T1_thresh G i ε δ ≤ ofNat T)
    (hT2 : T2_thresh G i tMix ε δ ≤ ofNat T) :
    P.prob (fun ω => ε / G.deg i ≤ abs (pHat ω - pij)) ≤ δ / 2 := by
  have hmpos : (0 : R) < G.numEdges := ofNat_pos hm
  have hdipos : (0 : R) < G.deg i := ofNat_pos hdi
  have hTpos : (0 : R) < ofNat T := ofNat_pos hT
  have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
  have h4pos : (0 : R) < 4 := ofNat_pos (show 0 < 4 by omega)
  have h8pos : (0 : R) < 8 := ofNat_pos (show 0 < 8 by omega)
  have h9pos : (0 : R) < 9 := ofNat_pos (show 0 < 9 by omega)
  have hε'_pos : 0 < ε / G.deg i := div_pos hε_pos hdipos
  -- Check `ε / d_i ≤ d_ij / (4m)` from `ε < d_ij^2 / (4m)` and `d_ij ≤ d_i`!
  have hε'_ub : ε / G.deg i ≤ G.dMinPair i j / (4 * G.numEdges) := by
    rw [div_le_iff hdipos]
    have h1 : G.dMinPair i j * G.dMinPair i j ≤ G.dMinPair i j * G.deg i :=
      mul_le_mul_of_nonneg_left (G.dMinPair_le_left i j) (ofNat_nonneg _)
    have h2 : (G.dMinPair i j * G.dMinPair i j) / (4 * G.numEdges) ≤
        (G.dMinPair i j / (4 * G.numEdges)) * G.deg i := by
      have hdiv := div_le_div_of_nonneg_right h1 (mul_nonneg h4pos.1 hmpos.1)
      have hr : (G.dMinPair i j * G.deg i) / (4 * G.numEdges) =
          (G.dMinPair i j / (4 * G.numEdges)) * G.deg i := by
        show (G.dMinPair i j * G.deg i) * (4 * G.numEdges).inv =
          (G.dMinPair i j * (4 * G.numEdges).inv) * G.deg i
        rw [mul_assoc, mul_comm (G.deg i), ← mul_assoc]
      rwa [hr] at hdiv
    exact le_trans hε_ub.1 h2
  -- Check `1 / (ε / d_i) = d_i / ε ≤ T`
  have hT_lb : 1 / (ε / G.deg i) ≤ ofNat T := by
    have heq : 1 / (ε / G.deg i) = G.deg i / ε := by
      have hprod : (ε / G.deg i) * (G.deg i / ε) = 1 := by
        show (ε * (G.deg i).inv) * (G.deg i * ε.inv) = 1
        rw [mul_assoc ε, ← mul_assoc (G.deg i).inv, inv_mul_cancel hdipos.2.symm, one_mul, mul_inv_cancel hε_pos.2.symm]
      show 1 * (ε / G.deg i).inv = G.deg i / ε
      rw [one_mul]
      calc (ε / G.deg i).inv = (ε / G.deg i).inv * ((ε / G.deg i) * (G.deg i / ε)) := by rw [hprod, mul_one]
        _ = G.deg i / ε := by rw [← mul_assoc, inv_mul_cancel hε'_pos.2.symm, one_mul]
    rwa [heq]
  -- Apply Lemma 4 with `ε' = ε / d_i`!
  have hlem4 := lemma4_phat_concentration G P tMix i j pij Ni pHat pTilde
    hm hT hpij0 hpij1 hNi_conc hpHat_eq hpTilde_bounds hpTilde_mean hpTilde_indep
    hε'_pos hε'_ub hT_lb
  -- Bound the first term of Eq. (10) by `δ / 4` using `two_exp_le` and `hT2`!
  let c1_first : R := (2 * (ε * ε)) / (9 * (G.deg i * G.deg i) * tMix)
  have hc1_first_pos : 0 < c1_first :=
    div_pos (mul_pos h2pos (mul_pos hε_pos hε_pos))
      (mul_pos (mul_pos h9pos (mul_pos hdipos hdipos)) htMix)
  have hfirst_le : 2 * exp (-(2 * ofNat T * ((ε / G.deg i) * (ε / G.deg i))) / (9 * tMix)) ≤ δ / 4 := by
    have hexp_eq : -(2 * ofNat T * ((ε / G.deg i) * (ε / G.deg i))) / (9 * tMix) = -(c1_first * ofNat T) := by
      have hdi2_pos : 0 < G.deg i * G.deg i := mul_pos hdipos hdipos
      have h9t_pos : 0 < 9 * tMix := mul_pos h9pos htMix
      have hsq_inv : (ε / G.deg i) * (ε / G.deg i) = (ε * ε) * (G.deg i * G.deg i).inv := by
        show (ε * (G.deg i).inv) * (ε * (G.deg i).inv) = (ε * ε) * (G.deg i * G.deg i).inv
        have hi2 : (G.deg i).inv * (G.deg i).inv = (G.deg i * G.deg i).inv := by
          have hp : (G.deg i * G.deg i) * ((G.deg i).inv * (G.deg i).inv) = 1 := by
            rw [mul_assoc (G.deg i), ← mul_assoc (G.deg i) (G.deg i).inv, mul_inv_cancel hdipos.2.symm, one_mul, mul_inv_cancel hdipos.2.symm]
          calc (G.deg i).inv * (G.deg i).inv = (G.deg i * G.deg i).inv * ((G.deg i * G.deg i) * ((G.deg i).inv * (G.deg i).inv)) := by
                rw [← mul_assoc, inv_mul_cancel hdi2_pos.2.symm, one_mul]
            _ = (G.deg i * G.deg i).inv := by rw [hp, mul_one]
        rw [← hi2, mul_assoc ε, ← mul_assoc (G.deg i).inv, mul_comm (G.deg i).inv ε, mul_assoc ε, ← mul_assoc ε]
      have hden_inv : (9 * (G.deg i * G.deg i) * tMix).inv = (G.deg i * G.deg i).inv * (9 * tMix).inv := by
        have hre : 9 * (G.deg i * G.deg i) * tMix = (G.deg i * G.deg i) * (9 * tMix) := by
          rw [mul_comm 9, mul_assoc]
        have hp : ((G.deg i * G.deg i) * (9 * tMix)) * ((G.deg i * G.deg i).inv * (9 * tMix).inv) = 1 := by
          rw [mul_assoc (G.deg i * G.deg i), ← mul_assoc (9 * tMix), mul_comm (9 * tMix) (G.deg i * G.deg i).inv,
            mul_assoc (G.deg i * G.deg i).inv, mul_inv_cancel h9t_pos.2.symm, mul_one, mul_inv_cancel hdi2_pos.2.symm]
        rw [hre]
        calc ((G.deg i * G.deg i) * (9 * tMix)).inv
            = ((G.deg i * G.deg i) * (9 * tMix)).inv * (((G.deg i * G.deg i) * (9 * tMix)) * ((G.deg i * G.deg i).inv * (9 * tMix).inv)) := by
              rw [hp, mul_one]
          _ = (G.deg i * G.deg i).inv * (9 * tMix).inv := by
              rw [← mul_assoc, inv_mul_cancel (mul_pos hdi2_pos h9t_pos).2.symm, one_mul]
      show (-(2 * ofNat T * ((ε / G.deg i) * (ε / G.deg i)))) * (9 * tMix).inv =
        -((2 * (ε * ε)) * (9 * (G.deg i * G.deg i) * tMix).inv * ofNat T)
      rw [hsq_inv, hden_inv, neg_mul]
      congr 1
      calc 2 * ofNat T * ((ε * ε) * (G.deg i * G.deg i).inv) * (9 * tMix).inv
          = 2 * (ofNat T * ((ε * ε) * (G.deg i * G.deg i).inv)) * (9 * tMix).inv := by
            rw [mul_assoc 2 (ofNat T)]
        _ = 2 * ((ε * ε) * (G.deg i * G.deg i).inv * ofNat T) * (9 * tMix).inv := by
            rw [mul_comm (ofNat T)]
        _ = (2 * (ε * ε) * (G.deg i * G.deg i).inv) * ofNat T * (9 * tMix).inv := by
            rw [← mul_assoc 2 ((ε * ε) * (G.deg i * G.deg i).inv) (ofNat T), ← mul_assoc 2 (ε * ε)]
        _ = (2 * (ε * ε) * (G.deg i * G.deg i).inv) * ((9 * tMix).inv * ofNat T) := by
            rw [mul_assoc (2 * (ε * ε) * (G.deg i * G.deg i).inv), mul_comm (ofNat T) (9 * tMix).inv]
        _ = (2 * (ε * ε)) * ((G.deg i * G.deg i).inv * (9 * tMix).inv) * ofNat T := by
            rw [← mul_assoc (2 * (ε * ε) * (G.deg i * G.deg i).inv),
              mul_assoc (2 * (ε * ε)) (G.deg i * G.deg i).inv (9 * tMix).inv]
    rw [hexp_eq]
    apply two_exp_le hc1_first_pos hδ_pos
    have hinv_c1 : 1 / c1_first = (9 * (G.deg i * G.deg i) * tMix) / (2 * (ε * ε)) := by
      have hnum_pos : 0 < 2 * (ε * ε) := mul_pos h2pos (mul_pos hε_pos hε_pos)
      have hden_pos : 0 < 9 * (G.deg i * G.deg i) * tMix := mul_pos (mul_pos h9pos (mul_pos hdipos hdipos)) htMix
      have hp : c1_first * ((9 * (G.deg i * G.deg i) * tMix) / (2 * (ε * ε))) = 1 := by
        show ((2 * (ε * ε)) * (9 * (G.deg i * G.deg i) * tMix).inv) *
          ((9 * (G.deg i * G.deg i) * tMix) * (2 * (ε * ε)).inv) = 1
        rw [mul_assoc (2 * (ε * ε)), ← mul_assoc (9 * (G.deg i * G.deg i) * tMix).inv,
          inv_mul_cancel hden_pos.2.symm, one_mul, mul_inv_cancel hnum_pos.2.symm]
      show 1 * c1_first.inv = (9 * (G.deg i * G.deg i) * tMix) / (2 * (ε * ε))
      rw [one_mul]
      calc c1_first.inv = c1_first.inv * (c1_first * ((9 * (G.deg i * G.deg i) * tMix) / (2 * (ε * ε)))) := by rw [hp, mul_one]
        _ = (9 * (G.deg i * G.deg i) * tMix) / (2 * (ε * ε)) := by rw [← mul_assoc, inv_mul_cancel hc1_first_pos.2.symm, one_mul]
    rw [hinv_c1]
    exact hT2
  -- Bound the second term of Eq. (10) by `δ / 4` using `c2_mul_T_exp_le` and `hT1`!
  let c1_sec : R := (ε * ε) / (8 * G.numEdges * G.deg i)
  let c2_sec : R := (8 * ε) / G.deg i
  have hc1_sec_pos : 0 < c1_sec :=
    div_pos (mul_pos hε_pos hε_pos) (mul_pos (mul_pos h8pos hmpos) hdipos)
  have hc2_sec_pos : 0 < c2_sec := div_pos (mul_pos h8pos hε_pos) hdipos
  have hsec_le : 8 * (ε / G.deg i) * ofNat T *
      exp (-((ε / G.deg i) * (ε / G.deg i) * ofNat T * G.stationary i) / 4) ≤ δ / 4 := by
    have hcoeff : 8 * (ε / G.deg i) = c2_sec := by
      show 8 * (ε * (G.deg i).inv) = (8 * ε) * (G.deg i).inv
      rw [mul_assoc]
    have hexp_eq : -((ε / G.deg i) * (ε / G.deg i) * ofNat T * G.stationary i) / 4 = -(c1_sec * ofNat T) := by
      unfold FiniteGraph.stationary
      have h2m_pos : 0 < 2 * G.numEdges := mul_pos h2pos hmpos
      have h8md_pos : 0 < 8 * G.numEdges * G.deg i := mul_pos (mul_pos h8pos hmpos) hdipos
      have hinv8md : (8 * G.numEdges * G.deg i).inv = (G.deg i).inv * ((2 * G.numEdges).inv * (4 : R).inv) := by
        have h8eq : 8 * G.numEdges * G.deg i = G.deg i * ((2 * G.numEdges) * 4) := by
          have h824 : (8 : R) = 2 * 4 := (ofNat_mul 2 4).symm
          rw [h824, mul_comm (2 * 4 * G.numEdges) (G.deg i)]
          congr 1
          rw [mul_assoc 2 4 G.numEdges, mul_comm 4 G.numEdges, ← mul_assoc 2 G.numEdges 4]
        have hp : (G.deg i * ((2 * G.numEdges) * 4)) * ((G.deg i).inv * ((2 * G.numEdges).inv * (4 : R).inv)) = 1 := by
          have hp2 : ((2 * G.numEdges) * 4) * ((2 * G.numEdges).inv * (4 : R).inv) = 1 := by
            rw [mul_assoc (2 * G.numEdges), ← mul_assoc 4, mul_comm 4 (2 * G.numEdges).inv,
              mul_assoc (2 * G.numEdges).inv, mul_inv_cancel h4pos.2.symm, mul_one, mul_inv_cancel h2m_pos.2.symm]
          rw [mul_assoc (G.deg i), ← mul_assoc ((2 * G.numEdges) * 4), mul_comm ((2 * G.numEdges) * 4) (G.deg i).inv,
            mul_assoc (G.deg i).inv, hp2, mul_one, mul_inv_cancel hdipos.2.symm]
        rw [h8eq]
        calc (G.deg i * ((2 * G.numEdges) * 4)).inv
            = (G.deg i * ((2 * G.numEdges) * 4)).inv * ((G.deg i * ((2 * G.numEdges) * 4)) * ((G.deg i).inv * ((2 * G.numEdges).inv * (4 : R).inv))) := by
              rw [hp, mul_one]
          _ = (G.deg i).inv * ((2 * G.numEdges).inv * (4 : R).inv) := by
              rw [← mul_assoc, inv_mul_cancel (by rw [← h8eq]; exact h8md_pos.2.symm), one_mul]
      show (-((ε * (G.deg i).inv) * (ε * (G.deg i).inv) * ofNat T * (G.deg i * (2 * G.numEdges).inv))) * (4 : R).inv =
        -((ε * ε) * (8 * G.numEdges * G.deg i).inv * ofNat T)
      rw [neg_mul, hinv8md]
      congr 1
      -- Cancel one `(G.deg i).inv` with `G.deg i`!
      have hcancel_di : (ε * (G.deg i).inv) * (ε * (G.deg i).inv) * ofNat T * (G.deg i * (2 * G.numEdges).inv) =
          (ε * ε) * (G.deg i).inv * (2 * G.numEdges).inv * ofNat T := by
        calc (ε * (G.deg i).inv) * (ε * (G.deg i).inv) * ofNat T * (G.deg i * (2 * G.numEdges).inv)
            = ((ε * ε) * ((G.deg i).inv * (G.deg i).inv)) * (ofNat T * (G.deg i * (2 * G.numEdges).inv)) := by
              rw [mul_assoc ((ε * (G.deg i).inv) * (ε * (G.deg i).inv))]
              congr 1
              rw [mul_assoc ε, ← mul_assoc (G.deg i).inv, mul_comm (G.deg i).inv ε, mul_assoc ε, ← mul_assoc ε]
          _ = (ε * ε) * (((G.deg i).inv * ((G.deg i).inv * G.deg i)) * ((2 * G.numEdges).inv * ofNat T)) := by
              rw [mul_assoc (ε * ε), mul_comm (ofNat T), mul_assoc (G.deg i),
                ← mul_assoc ((G.deg i).inv * (G.deg i).inv), mul_assoc (G.deg i).inv (G.deg i).inv (G.deg i)]
          _ = (ε * ε) * ((G.deg i).inv * ((2 * G.numEdges).inv * ofNat T)) := by
              rw [inv_mul_cancel hdipos.2.symm, mul_one]
          _ = (ε * ε) * (G.deg i).inv * (2 * G.numEdges).inv * ofNat T := by
              rw [← mul_assoc (ε * ε), ← mul_assoc ((ε * ε) * (G.deg i).inv)]
      rw [hcancel_di]
      calc (ε * ε) * (G.deg i).inv * (2 * G.numEdges).inv * ofNat T * (4 : R).inv
          = (ε * ε) * (G.deg i).inv * ((2 * G.numEdges).inv * ofNat T) * (4 : R).inv := by
            rw [mul_assoc ((ε * ε) * (G.deg i).inv)]
        _ = (ε * ε) * (G.deg i).inv * (((2 * G.numEdges).inv * (4 : R).inv) * ofNat T) := by
            rw [mul_assoc ((ε * ε) * (G.deg i).inv),
              mul_assoc (2 * G.numEdges).inv (ofNat T) (4 : R).inv,
              mul_comm (ofNat T) (4 : R).inv, ← mul_assoc (2 * G.numEdges).inv]
        _ = (ε * ε) * ((G.deg i).inv * ((2 * G.numEdges).inv * (4 : R).inv)) * ofNat T := by
            rw [← mul_assoc ((ε * ε) * (G.deg i).inv), mul_assoc (ε * ε) (G.deg i).inv]
    rw [hcoeff, hexp_eq]
    apply c2_mul_T_exp_le hc1_sec_pos hc2_sec_pos hδ_pos hTpos.1
    -- Show `(2 / c1_sec) * log (4 * c2_sec / (δ * c1_sec)) = T1_thresh G i ε δ`!
    have h2c1 : 2 / c1_sec = (16 * G.numEdges * G.deg i) / (ε * ε) := by
      have h16 : (16 : R) = 2 * 8 := (ofNat_mul 2 8).symm
      have h8md_pos : 0 < 8 * G.numEdges * G.deg i := mul_pos (mul_pos h8pos hmpos) hdipos
      have hε2_pos : 0 < ε * ε := mul_pos hε_pos hε_pos
      have hinv_c1 : c1_sec.inv = (8 * G.numEdges * G.deg i) / (ε * ε) := by
        have hp : c1_sec * ((8 * G.numEdges * G.deg i) / (ε * ε)) = 1 := by
          show ((ε * ε) * (8 * G.numEdges * G.deg i).inv) * ((8 * G.numEdges * G.deg i) * (ε * ε).inv) = 1
          rw [mul_assoc (ε * ε), ← mul_assoc (8 * G.numEdges * G.deg i).inv,
            inv_mul_cancel h8md_pos.2.symm, one_mul, mul_inv_cancel hε2_pos.2.symm]
        calc c1_sec.inv = c1_sec.inv * (c1_sec * ((8 * G.numEdges * G.deg i) / (ε * ε))) := by rw [hp, mul_one]
          _ = (8 * G.numEdges * G.deg i) / (ε * ε) := by rw [← mul_assoc, inv_mul_cancel hc1_sec_pos.2.symm, one_mul]
      show 2 * c1_sec.inv = (16 * G.numEdges * G.deg i) * (ε * ε).inv
      rw [hinv_c1, h16]
      show 2 * ((8 * G.numEdges * G.deg i) * (ε * ε).inv) = ((2 * 8) * G.numEdges * G.deg i) * (ε * ε).inv
      rw [← mul_assoc 2, ← mul_assoc 2, ← mul_assoc 2]
    have harg : 4 * c2_sec / (δ * c1_sec) = 256 * G.numEdges / (ε * δ) := by
      have hden_ne : δ * c1_sec ≠ 0 := (mul_pos hδ_pos hc1_sec_pos).2.symm
      have hεδ_ne : ε * δ ≠ 0 := (mul_pos hε_pos hδ_pos).2.symm
      have h8md_ne : 8 * G.numEdges * G.deg i ≠ 0 := (mul_pos (mul_pos h8pos hmpos) hdipos).2.symm
      have hcheck : (256 * G.numEdges / (ε * δ)) * (δ * c1_sec) = 4 * c2_sec := by
        have h256 : (256 : R) = 32 * 8 := (ofNat_mul 32 8).symm
        have h32 : (32 : R) = 4 * 8 := (ofNat_mul 4 8).symm
        show (256 * G.numEdges * (ε * δ).inv) * (δ * ((ε * ε) * (8 * G.numEdges * G.deg i).inv)) =
          4 * ((8 * ε) * (G.deg i).inv)
        -- Multiply both sides by `(ε * δ) * (8 * G.numEdges * G.deg i)`? Even cleaner: cancel directly!
        have hinv_ed : (ε * δ).inv = ε.inv * δ.inv := by
          have hp : (ε * δ) * (ε.inv * δ.inv) = 1 := by
            rw [mul_assoc ε, ← mul_assoc δ, mul_comm δ ε.inv, mul_assoc ε.inv, mul_inv_cancel hδ_pos.2.symm, mul_one, mul_inv_cancel hε_pos.2.symm]
          calc (ε * δ).inv = (ε * δ).inv * ((ε * δ) * (ε.inv * δ.inv)) := by rw [hp, mul_one]
            _ = ε.inv * δ.inv := by rw [← mul_assoc, inv_mul_cancel hεδ_ne, one_mul]
        have hinv_8md : (8 * G.numEdges * G.deg i).inv = (8 * G.numEdges).inv * (G.deg i).inv := by
          have h8m_pos : 0 < 8 * G.numEdges := mul_pos h8pos hmpos
          have hp : (8 * G.numEdges * G.deg i) * ((8 * G.numEdges).inv * (G.deg i).inv) = 1 := by
            rw [mul_assoc (8 * G.numEdges), ← mul_assoc (G.deg i), mul_comm (G.deg i) (8 * G.numEdges).inv,
              mul_assoc (8 * G.numEdges).inv, mul_inv_cancel hdipos.2.symm, mul_one, mul_inv_cancel h8m_pos.2.symm]
          calc (8 * G.numEdges * G.deg i).inv = (8 * G.numEdges * G.deg i).inv * ((8 * G.numEdges * G.deg i) * ((8 * G.numEdges).inv * (G.deg i).inv)) := by
                rw [hp, mul_one]
            _ = (8 * G.numEdges).inv * (G.deg i).inv := by rw [← mul_assoc, inv_mul_cancel h8md_ne, one_mul]
        rw [hinv_ed, hinv_8md, h256, h32]
        have h8m_ne : 8 * G.numEdges ≠ 0 := (mul_pos h8pos hmpos).2.symm
        calc 4 * 8 * 8 * G.numEdges * (ε.inv * δ.inv) * (δ * (ε * ε * ((8 * G.numEdges).inv * (G.deg i).inv)))
            = (4 * 8) * ((8 * G.numEdges) * (8 * G.numEdges).inv) * (δ.inv * δ) * (ε.inv * ε * ε) * (G.deg i).inv := by
              -- Group `(4 * 8)`, `(8 * m)`, `δ`, `ε`, `d_i`
              have s1 : 4 * 8 * 8 * G.numEdges = (4 * 8) * (8 * G.numEdges) := by rw [mul_assoc (4 * 8)]
              have s2 : δ * (ε * ε * ((8 * G.numEdges).inv * (G.deg i).inv)) =
                  (δ * (ε * ε)) * (8 * G.numEdges).inv * (G.deg i).inv := by
                rw [← mul_assoc δ, ← mul_assoc (δ * (ε * ε))]
              rw [s1, s2]
              -- Cancel cleanly by commutativity & associativity
              calc (4 * 8) * (8 * G.numEdges) * (ε.inv * δ.inv) * ((δ * (ε * ε)) * (8 * G.numEdges).inv * (G.deg i).inv)
                  = ((4 * 8) * (8 * G.numEdges) * (ε.inv * δ.inv) * ((δ * (ε * ε)) * (8 * G.numEdges).inv)) * (G.deg i).inv := by
                    rw [← mul_assoc]
                _ = ((4 * 8) * ((8 * G.numEdges) * (8 * G.numEdges).inv)) * ((ε.inv * δ.inv) * (δ * (ε * ε))) * (G.deg i).inv := by
                    congr 1
                    have hpart1 : (4 * 8) * (8 * G.numEdges) * (ε.inv * δ.inv) * ((δ * (ε * ε)) * (8 * G.numEdges).inv) =
                        ((4 * 8) * (8 * G.numEdges) * (8 * G.numEdges).inv) * ((ε.inv * δ.inv) * (δ * (ε * ε))) := by
                      rw [mul_comm (δ * (ε * ε)) (8 * G.numEdges).inv,
                        ← mul_assoc ((4 * 8) * (8 * G.numEdges) * (ε.inv * δ.inv)),
                        mul_assoc ((4 * 8) * (8 * G.numEdges)) (ε.inv * δ.inv) (8 * G.numEdges).inv,
                        mul_comm (ε.inv * δ.inv) (8 * G.numEdges).inv,
                        ← mul_assoc ((4 * 8) * (8 * G.numEdges)) (8 * G.numEdges).inv (ε.inv * δ.inv),
                        mul_assoc ((4 * 8) * (8 * G.numEdges) * (8 * G.numEdges).inv)]
                    rw [hpart1, mul_assoc (4 * 8) (8 * G.numEdges) (8 * G.numEdges).inv]
                _ = (4 * 8) * ((8 * G.numEdges) * (8 * G.numEdges).inv) * (δ.inv * δ) * (ε.inv * ε * ε) * (G.deg i).inv := by
                    congr 1
                    have hpart2 : (ε.inv * δ.inv) * (δ * (ε * ε)) = (δ.inv * δ) * (ε.inv * ε * ε) := by
                      rw [mul_assoc ε.inv δ.inv (δ * (ε * ε)), ← mul_assoc δ.inv δ (ε * ε),
                        mul_comm ε.inv ((δ.inv * δ) * (ε * ε)), mul_assoc (δ.inv * δ) (ε * ε) ε.inv,
                        mul_comm (ε * ε) ε.inv, ← mul_assoc ε.inv ε ε]
                    rw [hpart2, ← mul_assoc ((4 * 8) * ((8 * G.numEdges) * (8 * G.numEdges).inv))]
          _ = (4 * 8) * 1 * 1 * (1 * ε) * (G.deg i).inv := by
              rw [mul_inv_cancel h8m_ne, inv_mul_cancel hδ_pos.2.symm, inv_mul_cancel hε_pos.2.symm]
          _ = 4 * (8 * ε * (G.deg i).inv) := by
              rw [mul_one, mul_one, one_mul, mul_assoc 4 8 ε, mul_assoc 4 (8 * ε)]
      calc 4 * c2_sec / (δ * c1_sec)
          = (256 * G.numEdges / (ε * δ)) * (δ * c1_sec) / (δ * c1_sec) := by rw [hcheck]
        _ = 256 * G.numEdges / (ε * δ) := div_mul_cancel hden_ne
    rw [h2c1, harg]
    exact hT1
  -- Combine `δ / 4 + δ / 4 = δ / 2`!
  have hsum_delta : δ / 4 + δ / 4 = δ / 2 := by
    have h42 : (4 : R) = 2 * 2 := (ofNat_mul 2 2).symm
    have hinv4 : (4 : R).inv = (2 : R).inv * (2 : R).inv := by
      have hp : (4 : R) * ((2 : R).inv * (2 : R).inv) = 1 := by
        rw [h42, mul_assoc 2 2, ← mul_assoc 2 (2 : R).inv, mul_inv_cancel h2pos.2.symm, one_mul, mul_inv_cancel h2pos.2.symm]
      calc (4 : R).inv = (4 : R).inv * ((4 : R) * ((2 : R).inv * (2 : R).inv)) := by rw [hp, mul_one]
        _ = (2 : R).inv * (2 : R).inv := by rw [← mul_assoc, inv_mul_cancel h4pos.2.symm, one_mul]
    have h4eq : δ / 4 = (δ / 2) / 2 := by
      show δ * (4 : R).inv = (δ * (2 : R).inv) * (2 : R).inv
      rw [hinv4, mul_assoc]
    rw [h4eq, half_add_half]
  rw [← hsum_delta]
  exact le_trans hlem4 (add_le_add hfirst_le hsec_le)

/-! ### Theorem 1 (Performance of `VisitBeforeReturn`, Section II & Appendix A) -/

/-- **Theorem 1 (Performance of `VisitBeforeReturn`, Bora–Borkar–Garg–Sundaresan 2016):**
    Fix an edge `(i, j) ∈ E` with true conductance `G_ij = d_i p_ij = d_j p_ji ≥ 1`.
    For any `0 < ε < d_ij^2 / (4m)` and `0 < δ < 1/2`, if
    `T ≥ max {d_i / ε, d_j / ε, T_1^i, T_2^i, T_1^j, T_2^j}`,
    then the conductance estimate
    `G_hat_ij = max(1, (d_i / 2) * p_hat_ij + (d_j / 2) * p_hat_ji)`
    satisfies `P(|G_hat_ij - G_ij| ≥ ε) ≤ δ`. -/
theorem theorem1_visitBeforeReturn {n T Ω : Nat} (G : FiniteGraph n) (P : FinProb Ω)
    (tMix : R) (i j : Fin n) (pij pji Gij : R)
    (Ni Nj : Fin Ω → Nat) (pHat_ij pHat_ji : Fin Ω → R)
    (pTilde_ij pTilde_ji : Nat → Fin Ω → R)
    (hm : 0 < G.numEdgesNat) (hT : 0 < T)
    (hdi : 0 < G.degNat i) (hdj : 0 < G.degNat j) (htMix : 0 < tMix)
    (hG1 : 1 ≤ Gij) (hGi : Gij = G.deg i * pij) (hGj : Gij = G.deg j * pji)
    (hpij0 : 0 ≤ pij) (hpij1 : pij ≤ 1) (hpji0 : 0 ≤ pji) (hpji1 : pji ≤ 1)
    (hNi_conc : ∀ r : R, 0 ≤ r →
      P.prob (fun ω => r ≤ abs (ofNat (Ni ω) / ofNat T - G.stationary i)) ≤
      2 * exp (-(2 * ofNat T * (r * r)) / (9 * tMix)))
    (hNj_conc : ∀ r : R, 0 ≤ r →
      P.prob (fun ω => r ≤ abs (ofNat (Nj ω) / ofNat T - G.stationary j)) ≤
      2 * exp (-(2 * ofNat T * (r * r)) / (9 * tMix)))
    (hpHat_ij_eq : ∀ ω, 0 < Ni ω →
      pHat_ij ω = natSum (Ni ω) (fun k => pTilde_ij k ω) / ofNat (Ni ω))
    (hpHat_ji_eq : ∀ ω, 0 < Nj ω →
      pHat_ji ω = natSum (Nj ω) (fun k => pTilde_ji k ω) / ofNat (Nj ω))
    (hpTilde_ij_bounds : ∀ k ω, 0 ≤ pTilde_ij k ω ∧ pTilde_ij k ω ≤ 1)
    (hpTilde_ji_bounds : ∀ k ω, 0 ≤ pTilde_ji k ω ∧ pTilde_ji k ω ≤ 1)
    (hpTilde_ij_mean : ∀ k, P.expect (pTilde_ij k) = pij)
    (hpTilde_ji_mean : ∀ k, P.expect (pTilde_ji k) = pji)
    (hpTilde_ij_indep : ∀ K : Nat, P.MutuallyIndep K (fun k ω => pTilde_ij k ω - pij))
    (hpTilde_ji_indep : ∀ K : Nat, P.MutuallyIndep K (fun k ω => pTilde_ji k ω - pji))
    {ε δ : R} (hε_pos : 0 < ε) (hδ_pos : 0 < δ)
    (hε_ub : ε < (G.dMinPair i j * G.dMinPair i j) / (4 * G.numEdges))
    (hT_req : T_req_edge G i j tMix ε δ ≤ ofNat T) :
    P.prob (fun ω => ε ≤ abs (rmax 1 ((G.deg i / 2) * pHat_ij ω + (G.deg j / 2) * pHat_ji ω) - Gij)) ≤ δ := by
  have hGeq : Gij = (G.deg i / 2) * pij + (G.deg j / 2) * pji :=
    FiniteGraph.conductance_avg_identity hGi hGj
  have hunion := prob_conductance_error_le_union P (ofNat_pos hdi) (ofNat_pos hdj) hG1 hGeq
    (pHat_ij := pHat_ij) (pHat_ji := pHat_ji) (ε := ε)
  -- Extract the six threshold inequalities from `T_req_edge G i j tMix ε δ ≤ ofNat T`
  have hT_di : G.deg i / ε ≤ ofNat T :=
    le_trans (le_rmax_left _ _) (le_trans (le_rmax_left _ _) hT_req)
  have hT_dj : G.deg j / ε ≤ ofNat T :=
    le_trans (le_rmax_right _ _) (le_trans (le_rmax_left _ _) hT_req)
  have hT1i : T1_thresh G i ε δ ≤ ofNat T :=
    le_trans (le_rmax_left _ _) (le_trans (le_rmax_left _ _) (le_trans (le_rmax_right _ _) hT_req))
  have hT2i : T2_thresh G i tMix ε δ ≤ ofNat T :=
    le_trans (le_rmax_right _ _) (le_trans (le_rmax_left _ _) (le_trans (le_rmax_right _ _) hT_req))
  have hT1j : T1_thresh G j ε δ ≤ ofNat T :=
    le_trans (le_rmax_left _ _) (le_trans (le_rmax_right _ _) (le_trans (le_rmax_right _ _) hT_req))
  have hT2j : T2_thresh G j tMix ε δ ≤ ofNat T :=
    le_trans (le_rmax_right _ _) (le_trans (le_rmax_right _ _) (le_trans (le_rmax_right _ _) hT_req))
  have hbound_i := phat_scaled_bound_half_delta G P tMix i j pij Ni pHat_ij pTilde_ij
    hm hT hdi htMix hpij0 hpij1 hNi_conc hpHat_ij_eq hpTilde_ij_bounds hpTilde_ij_mean hpTilde_ij_indep
    hε_pos hδ_pos hε_ub hT_di hT1i hT2i
  have hε_ub_ji : ε < (G.dMinPair j i * G.dMinPair j i) / (4 * G.numEdges) := by
    rwa [G.dMinPair_comm j i]
  have hbound_j := phat_scaled_bound_half_delta G P tMix j i pji Nj pHat_ji pTilde_ji
    hm hT hdj htMix hpji0 hpji1 hNj_conc hpHat_ji_eq hpTilde_ji_bounds hpTilde_ji_mean hpTilde_ji_indep
    hε_pos hδ_pos hε_ub_ji hT_dj hT1j hT2j
  have hhalf := half_add_half δ
  rw [← hhalf]
  exact le_trans hunion (add_le_add hbound_i hbound_j)

/-- **Explicit Non-Asymptotic Sample Complexity Bound (Theorem 1 `O~` bound):**
    Both `T_1^i` and `T_2^i` are upper-bounded by explicit multiples of
    `D_ij * max(m, D_ij * t_mix) / ε^2` times logarithmic factors in `m / (ε * δ)` and `8 / δ`. -/
theorem theorem1_sample_complexity_bound {n : Nat} (G : FiniteGraph n) (i j : Fin n)
    {tMix ε δ : R} (htMix : 0 < tMix) (hε : 0 < ε) (hδ : 0 < δ) (hδ_half : δ < 1 / 2)
    (hm : 0 < G.numEdgesNat) (hε_ub : ε < (G.dMinPair i j * G.dMinPair i j) / (4 * G.numEdges)) :
    T1_thresh G i ε δ ≤
      (16 * G.dMaxPair i j * rmax G.numEdges (G.dMaxPair i j * tMix)) / (ε * ε) *
      log (256 * G.numEdges / (ε * δ)) ∧
    T2_thresh G i tMix ε δ ≤
      (9 * G.dMaxPair i j * rmax G.numEdges (G.dMaxPair i j * tMix)) / (2 * (ε * ε)) *
      log (8 / δ) := by
  have hmpos : (0 : R) < G.numEdges := ofNat_pos hm
  have hε2_pos : 0 < ε * ε := mul_pos hε hε
  have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
  have h4pos : (0 : R) < 4 := ofNat_pos (show 0 < 4 by omega)
  have h8pos : (0 : R) < 8 := ofNat_pos (show 0 < 8 by omega)
  have h9pos : (0 : R) < 9 := ofNat_pos (show 0 < 9 by omega)
  have h16pos : (0 : R) < 16 := ofNat_pos (show 0 < 16 by omega)
  have h256pos : (0 : R) < 256 := ofNat_pos (show 0 < 256 by omega)
  have hdi_le : G.deg i ≤ G.dMaxPair i j := G.le_dMaxPair_left i j
  constructor
  · unfold T1_thresh
    -- Show `log (256 * m / (ε * δ)) ≥ 0`
    have hlog_nn : 0 ≤ log (256 * G.numEdges / (ε * δ)) := by
      -- Since `ε < d_ij^2 / (4m)`? Actually `m ≥ 1`, `d_ij ≤ 2m`... wait: just check `1 ≤ 256 * m / (ε * δ)`?
      -- Even simpler: `d_ij ≤ 2 * m` is always true since `d_i ≤ ∑ d_k = 2m`, so `ε < (2m)^2 / (4m) = m`,
      -- hence `ε * δ < m / 2 < 256 * m`, so `1 < 256 * m / (ε * δ)`!
      have hdij_le_2m : G.dMinPair i j ≤ 2 * G.numEdges := by
        rw [← G.sum_deg_eq_two_mul_numEdges]
        have hdi_le_sum : G.deg i ≤ finSum G.deg := by
          unfold finSum
          have hgen : ∀ (k : Nat) (hk : k ≤ n),
              (if i.val < k then G.deg i else 0) ≤ natSum k (fun r => if h : r < n then G.deg ⟨r, h⟩ else 0) := by
            intro k; induction k with
            | zero => intro _; simp [natSum, le_refl]
            | succ k ih =>
              intro hk
              rw [natSum_succ]
              have hkn : k < n := by omega
              simp only [hkn, ↓reduceDIte]
              by_cases hik : i.val < k
              · have hik1 : i.val < k + 1 := by omega
                simp only [hik, hik1, ↓reduceIte] at ih ⊢
                have hadd := add_le_add_left (ofNat_nonneg (G.degNat ⟨k, hkn⟩))
                  (natSum k (fun r => if h : r < n then G.deg ⟨r, h⟩ else 0))
                rw [add_zero] at hadd
                exact le_trans (ih (by omega)) hadd
              · by_cases hieq : i.val = k
                · have hik1 : i.val < k + 1 := by omega
                  have heq : i = ⟨k, hkn⟩ := Fin.ext hieq
                  simp only [hik1, ↓reduceIte]
                  rw [heq]
                  have hnn : 0 ≤ natSum k (fun r => if h : r < n then G.deg ⟨r, h⟩ else 0) :=
                    natSum_nonneg k fun r _ => by
                      by_cases hr : r < n
                      · simp only [hr, ↓reduceDIte]; exact ofNat_nonneg _
                      · simp only [hr, ↓reduceDIte]; exact le_refl 0
                  have hadd := add_le_add_right hnn (G.deg ⟨k, hkn⟩)
                  rw [zero_add] at hadd
                  exact hadd
                · have hik1 : ¬ (i.val < k + 1) := by omega
                  simp only [hik1, ↓reduceIte]
                  have hnn1 : 0 ≤ natSum k (fun r => if h : r < n then G.deg ⟨r, h⟩ else 0) :=
                    natSum_nonneg k fun r _ => by
                      by_cases hr : r < n
                      · simp only [hr, ↓reduceDIte]; exact ofNat_nonneg _
                      · simp only [hr, ↓reduceDIte]; exact le_refl 0
                  have hadd := add_le_add hnn1 (ofNat_nonneg (G.degNat ⟨k, hkn⟩))
                  rwa [add_zero] at hadd
          simpa [i.isLt] using hgen n (Nat.le_refl n)
        exact le_trans (G.dMinPair_le_left i j) hdi_le_sum
      have hε_lt_m : ε < G.numEdges := by
        have hsq : G.dMinPair i j * G.dMinPair i j ≤ (2 * G.numEdges) * (2 * G.numEdges) :=
          le_trans (mul_le_mul_of_nonneg_right hdij_le_2m (ofNat_nonneg _))
            (mul_le_mul_of_nonneg_left hdij_le_2m (mul_nonneg h2pos.1 hmpos.1))
        have hdiv := div_le_div_of_nonneg_right hsq (mul_nonneg h4pos.1 hmpos.1)
        have hr : (2 * G.numEdges) * (2 * G.numEdges) / (4 * G.numEdges) = G.numEdges := by
          have h4m_ne : 4 * G.numEdges ≠ 0 := (mul_pos h4pos hmpos).2.symm
          have hnum : (2 * G.numEdges) * (2 * G.numEdges) = G.numEdges * (4 * G.numEdges) := by
            have h42 : (4 : R) = 2 * 2 := (ofNat_mul 2 2).symm
            rw [h42, mul_assoc 2 G.numEdges, ← mul_assoc G.numEdges 2 G.numEdges,
              mul_comm G.numEdges 2, mul_assoc 2 G.numEdges G.numEdges, ← mul_assoc 2 2,
              ← mul_assoc (2 * 2) G.numEdges G.numEdges, mul_comm (2 * 2 * G.numEdges) G.numEdges]
          rw [hnum, div_mul_cancel h4m_ne]
        rw [hr] at hdiv
        exact lt_of_lt_of_le hε_ub hdiv
      have h1_lt : 1 < 256 * G.numEdges / (ε * δ) := by
        have hεδ_pos : 0 < ε * δ := mul_pos hε hδ
        have hδ_lt1 : δ < 1 := lt_trans hδ_half (by
          rw [lt_iff_le_not_le]
          refine ⟨by rw [div_le_iff h2pos, one_mul]; exact ofNat_le.mpr (show 1 ≤ 2 by omega), fun h => ?_⟩
          have h12 : ofNat 2 ≤ ofNat 1 := by have := (le_div_iff h2pos).mp h; rwa [one_mul] at this
          have := ofNat_le.mp h12; omega)
        have hεδ_lt_m : ε * δ < G.numEdges :=
          lt_trans (by have := mul_lt_mul_of_pos_left hδ_lt1 hε; rwa [mul_one] at this) hε_lt_m
        have hm_le_256m : G.numEdges ≤ 256 * G.numEdges := by
          have h1_256 : (1 : R) ≤ 256 := ofNat_le.mpr (show 1 ≤ 256 by omega)
          have := mul_le_mul_of_nonneg_right h1_256 hmpos.1; rwa [one_mul] at this
        have hlt := lt_of_lt_of_le hεδ_lt_m hm_le_256m
        have hdiv := mul_lt_mul_of_pos_right hlt (inv_pos hεδ_pos)
        rwa [mul_inv_cancel hεδ_pos.2.symm] at hdiv
      exact (log_pos h1_lt).1
    apply mul_le_mul_of_nonneg_right _ hlog_nn
    apply div_le_div_of_nonneg_right _ hε2_pos.1
    have h1 : 16 * G.numEdges * G.deg i ≤ 16 * G.dMaxPair i j * G.numEdges := by
      rw [mul_assoc 16 G.numEdges, mul_comm G.numEdges (G.deg i), ← mul_assoc 16 (G.deg i)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdi_le h16pos.1) hmpos.1
    exact le_trans h1 (mul_le_mul_of_nonneg_left (le_rmax_left _ _) (mul_nonneg h16pos.1 (ofNat_nonneg _)))
  · unfold T2_thresh
    have hlog_nn : 0 ≤ log (8 / δ) := by
      have h1_lt : 1 < 8 / δ := by
        have hδ_lt8 : δ < 8 := lt_trans hδ_half (lt_trans (by
          rw [lt_iff_le_not_le]
          refine ⟨by rw [div_le_iff h2pos, one_mul]; exact ofNat_le.mpr (show 1 ≤ 2 by omega), fun h => ?_⟩
          have h12 : ofNat 2 ≤ ofNat 1 := by have := (le_div_iff h2pos).mp h; rwa [one_mul] at this
          have := ofNat_le.mp h12; omega)
          (by rw [lt_iff_le_not_le]; refine ⟨ofNat_le.mpr (show 1 ≤ 8 by omega), fun h => by have h' : ofNat 8 ≤ ofNat 1 := h; have := ofNat_le.mp h'; omega⟩))
        have hdiv := mul_lt_mul_of_pos_right hδ_lt8 (inv_pos hδ)
        rwa [mul_inv_cancel hδ.2.symm] at hdiv
      exact (log_pos h1_lt).1
    apply mul_le_mul_of_nonneg_right _ hlog_nn
    apply div_le_div_of_nonneg_right _ (mul_nonneg h2pos.1 hε2_pos.1)
    have hsq_le : G.deg i * G.deg i ≤ G.dMaxPair i j * G.dMaxPair i j :=
      le_trans (mul_le_mul_of_nonneg_right hdi_le (ofNat_nonneg _))
        (mul_le_mul_of_nonneg_left hdi_le (ofNat_nonneg _))
    have h1 : 9 * (G.deg i * G.deg i) * tMix ≤ 9 * G.dMaxPair i j * (G.dMaxPair i j * tMix) := by
      have hr : 9 * (G.dMaxPair i j * G.dMaxPair i j) * tMix =
          9 * G.dMaxPair i j * (G.dMaxPair i j * tMix) := by
        rw [← mul_assoc 9 (G.dMaxPair i j) (G.dMaxPair i j), mul_assoc (9 * G.dMaxPair i j)]
      rw [← hr]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le h9pos.1) htMix.1
    exact le_trans h1 (mul_le_mul_of_nonneg_left (le_rmax_right _ _) (mul_nonneg h9pos.1 (ofNat_nonneg _)))

/-! ### Corollaries 1–3 (Section II, p. 3) -/

/-- **Corollary 1 (Pointwise Relative Error on Effective Resistance, p. 3):**
    Let `R_ij = 1 / G_ij` and `R_hat_ij = 1 / G_hat_ij` with `G_ij > 0` and `G_hat_ij ≥ 1`.
    Then `|R_hat_ij - R_ij| / R_ij = |G_ij - G_hat_ij| / G_hat_ij ≤ |G_hat_ij - G_ij|`. -/
theorem resistance_rel_error_le {Gij Ghat : R} (hGpos : 0 < Gij) (hGhat1 : 1 ≤ Ghat) :
    abs (1 / Ghat - 1 / Gij) / (1 / Gij) ≤ abs (Ghat - Gij) := by
  have hGhat_pos : 0 < Ghat := lt_of_lt_of_le zero_lt_one hGhat1
  have hR_pos : 0 < 1 / Gij := div_pos zero_lt_one hGpos
  -- Show `(1 / Ghat - 1 / Gij) / (1 / Gij) = (Gij - Ghat) / Ghat`
  have hratio : (1 / Ghat - 1 / Gij) / (1 / Gij) = (Gij - Ghat) / Ghat := by
    have hinv_R : (1 / Gij).inv = Gij := by
      show (1 * Gij.inv).inv = Gij
      rw [one_mul]
      calc Gij.inv.inv = Gij.inv.inv * (Gij.inv * Gij) := by rw [inv_mul_cancel hGpos.2.symm, mul_one]
        _ = Gij := by rw [← mul_assoc, inv_mul_cancel (inv_pos hGpos).2.symm, one_mul]
    show (1 * Ghat.inv - 1 * Gij.inv) * (1 / Gij).inv = (Gij - Ghat) * Ghat.inv
    rw [one_mul, one_mul, hinv_R, sub_eq_add_neg, sub_eq_add_neg, right_distrib, right_distrib,
      neg_mul, neg_mul, inv_mul_cancel hGpos.2.symm, mul_inv_cancel hGhat_pos.2.symm, mul_comm Ghat.inv Gij]
  have habs_div : abs (1 / Ghat - 1 / Gij) / (1 / Gij) = abs ((1 / Ghat - 1 / Gij) / (1 / Gij)) := by
    show abs (1 / Ghat - 1 / Gij) * (1 / Gij).inv = abs ((1 / Ghat - 1 / Gij) * (1 / Gij).inv)
    rw [abs_mul, abs_of_nonneg (inv_pos hR_pos).1]
  rw [habs_div, hratio]
  show abs ((Gij - Ghat) * Ghat.inv) ≤ abs (Ghat - Gij)
  rw [abs_mul, abs_of_nonneg (inv_pos hGhat_pos).1, abs_sub_comm Gij Ghat]
  have hinv_le1 : Ghat.inv ≤ 1 := by
    have h := inv_le_inv zero_lt_one hGhat1
    have h1inv : (1 : R).inv = 1 := by
      calc (1 : R).inv = 1 * (1 : R).inv := (one_mul _).symm
        _ = 1 := mul_inv_cancel zero_ne_one.symm
    rwa [h1inv] at h
  have hmul := mul_le_mul_of_nonneg_left hinv_le1 (abs_nonneg (Ghat - Gij))
  rwa [mul_one] at hmul

/-- **Corollary 1 (Probabilistic Relative Error on Effective Resistance, p. 3):**
    For `R_ij = 1 / G_ij` and `R_hat_ij = 1 / G_hat_ij` (with `G_hat_ij ≥ 1`),
    `P(|R_hat_ij - R_ij| / R_ij ≥ ε) ≤ P(|G_hat_ij - G_ij| ≥ ε)`. -/
theorem corollary1_resistance_relative_error {Ω : Nat} (P : FinProb Ω)
    {Gij ε : R} {Ghat : Fin Ω → R}
    (hGpos : 0 < Gij) (hGhat1 : ∀ ω, 1 ≤ Ghat ω) :
    P.prob (fun ω => ε ≤ abs (1 / Ghat ω - 1 / Gij) / (1 / Gij)) ≤
    P.prob (fun ω => ε ≤ abs (Ghat ω - Gij)) :=
  P.prob_mono fun ω hω => le_trans hω (resistance_rel_error_le hGpos (hGhat1 ω))

/-- **Corollary 2 (Union Bound Over All Edges, p. 3):**
    Given `M` edges (`0 < M`) each satisfying the per-edge guarantee with failure probability
    `δ / M`, the probability that ANY edge has conductance error `≥ ε` is at most `δ`. -/
theorem corollary2_union_bound_all_edges {Ω M : Nat} (P : FinProb Ω) (hM : 0 < M)
    {Gtrue : Fin M → R} {Ghat : Fin M → Fin Ω → R} {ε δ : R}
    (hedge : ∀ e : Fin M, P.prob (fun ω => ε ≤ abs (Ghat e ω - Gtrue e)) ≤ δ / ofNat M) :
    P.prob (fun ω => ∃ e : Fin M, ε ≤ abs (Ghat e ω - Gtrue e)) ≤ δ := by
  have h1 := P.prob_finSum_union_le (fun e ω => ε ≤ abs (Ghat e ω - Gtrue e))
  have h2 : finSum (fun e : Fin M => P.prob (fun ω => ε ≤ abs (Ghat e ω - Gtrue e))) ≤
      finSum (fun _ : Fin M => δ / ofNat M) := finSum_le hedge
  rw [finSum_const] at h2
  have hMne : ofNat M ≠ 0 := (ofNat_pos hM).2.symm
  have hsimp : ofNat M * (δ / ofNat M) = δ := by
    rw [mul_comm, mul_div_cancel hMne]
  rw [hsimp] at h2
  exact le_trans h1 h2

/-- **Corollary 3 (Simultaneous Relative Resistance Error Over All Edges):**
    Combining Corollaries 1 & 2, the same `T` ensures that simultaneously for all `M` edges,
    `P(∃ e, |R_hat_e - R_e| / R_e ≥ ε) ≤ δ`. -/
theorem corollary3_all_edges_resistance_relative_error {Ω M : Nat} (P : FinProb Ω) (hM : 0 < M)
    {Gtrue : Fin M → R} {Ghat : Fin M → Fin Ω → R} {ε δ : R}
    (hGpos : ∀ e : Fin M, 0 < Gtrue e)
    (hGhat1 : ∀ e : Fin M, ∀ ω, 1 ≤ Ghat e ω)
    (hedge : ∀ e : Fin M, P.prob (fun ω => ε ≤ abs (Ghat e ω - Gtrue e)) ≤ δ / ofNat M) :
    P.prob (fun ω => ∃ e : Fin M, ε ≤ abs (1 / Ghat e ω - 1 / Gtrue e) / (1 / Gtrue e)) ≤ δ := by
  have h1 := P.prob_finSum_union_le (fun e ω => ε ≤ abs (1 / Ghat e ω - 1 / Gtrue e) / (1 / Gtrue e))
  have h2 : finSum (fun e : Fin M => P.prob (fun ω => ε ≤ abs (1 / Ghat e ω - 1 / Gtrue e) / (1 / Gtrue e))) ≤
      finSum (fun _ : Fin M => δ / ofNat M) :=
    finSum_le fun e => le_trans (corollary1_resistance_relative_error P (hGpos e) (hGhat1 e)) (hedge e)
  rw [finSum_const] at h2
  have hMne : ofNat M ≠ 0 := (ofNat_pos hM).2.symm
  have hsimp : ofNat M * (δ / ofNat M) = δ := by rw [mul_comm, mul_div_cancel hMne]
  rw [hsimp] at h2
  exact le_trans h1 h2

/-! ### Non-Vacuity Witness: Concrete Triangle Graph `K_3` -/

/-- The complete graph `K_3` on 3 vertices: undirected, unweighted, connected, aperiodic. -/
def triangleGraph : FiniteGraph 3 where
  adj := fun i j => decide (i ≠ j)
  symm := fun i j => by
    by_cases h : i = j
    · subst h; simp
    · have hji : j ≠ i := fun e => h e.symm
      simp [h, hji]
  loopless := fun i => by simp

theorem triangleGraph_degNat (i : Fin 3) : triangleGraph.degNat i = 2 := by
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

theorem triangleGraph_numEdgesNat : triangleGraph.numEdgesNat = 3 := by
  decide

theorem triangleGraph_regime_inhabited :
    ∃ ε δ : R, 0 < ε ∧ 0 < δ ∧ δ < 1 / 2 ∧
      ε < (triangleGraph.dMinPair ⟨0, by omega⟩ ⟨1, by omega⟩ *
           triangleGraph.dMinPair ⟨0, by omega⟩ ⟨1, by omega⟩) /
          (4 * triangleGraph.numEdges) := by
  -- For `K_3`, `d_01 = 2`, `m = 3`, so `d_01^2 / (4m) = 4 / 12 = 1 / 3`.
  -- Witness: `ε = 1 / 4`, `δ = 1 / 4`!
  refine ⟨1 / 4, 1 / 4, ?_, ?_, ?_, ?_⟩
  · exact div_pos zero_lt_one (ofNat_pos (show 0 < 4 by omega))
  · exact div_pos zero_lt_one (ofNat_pos (show 0 < 4 by omega))
  · have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
    have h4pos : (0 : R) < 4 := ofNat_pos (show 0 < 4 by omega)
    rw [lt_iff_le_not_le]
    refine ⟨?_, ?_⟩
    · rw [div_le_iff h4pos]
      have h1 : (1 : R) / 2 * 4 = 2 := by
        have h42 : (4 : R) = 2 * 2 := (ofNat_mul 2 2).symm
        show (1 * (2 : R).inv) * 4 = 2
        rw [one_mul, h42, ← mul_assoc, inv_mul_cancel h2pos.2.symm, one_mul]
      rw [h1]; exact ofNat_le.mpr (show 1 ≤ 2 by omega)
    · intro hle
      have h1 := (le_div_iff h4pos).mp hle
      have hr : (1 : R) / 2 * 4 = 2 := by
        have h42 : (4 : R) = 2 * 2 := (ofNat_mul 2 2).symm
        show (1 * (2 : R).inv) * 4 = 2
        rw [one_mul, h42, ← mul_assoc, inv_mul_cancel h2pos.2.symm, one_mul]
      rw [hr] at h1
      have h21 : ofNat 2 ≤ ofNat 1 := h1
      have := ofNat_le.mp h21; omega
  · have hd : triangleGraph.dMinPair ⟨0, by omega⟩ ⟨1, by omega⟩ = 2 := by
      unfold FiniteGraph.dMinPair FiniteGraph.dMinPairNat
      rw [triangleGraph_degNat, triangleGraph_degNat]; rfl
    have hm : triangleGraph.numEdges = 3 := by
      unfold FiniteGraph.numEdges; rw [triangleGraph_numEdgesNat]; rfl
    rw [hd, hm]
    have h4pos : (0 : R) < 4 := ofNat_pos (show 0 < 4 by omega)
    have h12pos : (0 : R) < 4 * 3 := mul_pos h4pos (ofNat_pos (show 0 < 3 by omega))
    -- `1 / 4 < 4 / 12 ↔ 12 < 16`!
    have h22 : (2 : R) * 2 = 4 := (ofNat_mul 2 2).symm
    rw [h22]
    have hlt : (1 : R) * ((4 : R) * (3 : R)) < (4 : R) * (4 : R) := by
      have h12 : (4 : R) * (3 : R) = ofNat 12 := (ofNat_mul 4 3).symm
      have h16 : (4 : R) * (4 : R) = ofNat 16 := (ofNat_mul 4 4).symm
      rw [one_mul, h12, h16, lt_iff_le_not_le]
      refine ⟨ofNat_le.mpr (show 12 ≤ 16 by omega), fun h => ?_⟩
      have := ofNat_le.mp h; omega
    have hmul := mul_lt_mul_of_pos_right hlt (mul_pos (inv_pos h4pos) (inv_pos h12pos))
    have hl : (1 : R) * ((4 : R) * (3 : R)) * ((4 : R).inv * ((4 : R) * (3 : R)).inv) = 1 / 4 := by
      show 1 * ((4 : R) * (3 : R)) * ((4 : R).inv * ((4 : R) * (3 : R)).inv) = 1 * (4 : R).inv
      rw [one_mul, one_mul, mul_comm (4 : R).inv ((4 : R) * (3 : R)).inv, ← mul_assoc, mul_inv_cancel h12pos.2.symm, one_mul]
    have hr : (4 : R) * (4 : R) * ((4 : R).inv * ((4 : R) * (3 : R)).inv) = 4 / ((4 : R) * (3 : R)) := by
      show (4 : R) * (4 : R) * ((4 : R).inv * ((4 : R) * (3 : R)).inv) = 4 * ((4 : R) * (3 : R)).inv
      rw [← mul_assoc ((4 : R) * (4 : R)), mul_assoc (4 : R) (4 : R) (4 : R).inv, mul_inv_cancel h4pos.2.symm, mul_one]
    rwa [hl, hr] at hmul

end EdgeConductance
