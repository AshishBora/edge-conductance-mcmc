import EdgeConductance.Graph
import EdgeConductance.FinProb

/-!
# EdgeConductance.Concentration

Appendix A of the paper:
- **Lemma 2 (`PaulinMcDiarmid`):** External bridge hypothesis citing Paulin [10] Cor. 2.11
  (McDiarmid's inequality for Markov chains), cited without proof in the paper.
- **Lemma 3 (Eq. 6):** Concentration of visit counts `N_i / T` around `π_i`, proved
  unconditionally from `PaulinMcDiarmid`, Lipschitz continuity of `N_i / T`, and stationarity.
- **Lemma 4 (Eq. 7):** Concentration of `p_hat_ij` around `p_ij`, proved unconditionally from
  Lemma 3 + our proved `FinProb.hoeffding_ineq` + our repaired `R.interval_count_le`
  (fixing the paper's `2⌈εT⌉` off-by-one intermediate step and relaxing `T > 1/ε` to `T ≥ 1/ε`).
-/

namespace EdgeConductance

open R

/-- **Lemma 2 (Paulin [10], Cor. 2.11 — External Bridge Hypothesis):**
    McDiarmid's inequality for a Markov chain `(X_1, ..., X_T)` with mixing time `t_mix`
    started at stationarity. Cited without proof as Lemma 2 in Appendix A of the paper. -/
structure PaulinMcDiarmid {n T Ω : Nat} (G : FiniteGraph n) (P : FinProb Ω)
    (walk : Fin Ω → Fin T → Fin n) (tMix : R) : Prop where
  tMix_pos : 0 < tMix
  concentrate : ∀ (f : (Fin T → Fin n) → R) (c : Fin T → R),
    (∀ t : Fin T, 0 ≤ c t) →
    (∀ x y : Fin T → Fin n, f x - f y ≤ finSum (fun t => if x t ≠ y t then c t else 0)) →
    ∀ ε : R, 0 ≤ ε →
    P.prob (fun ω => ε ≤ abs (f (walk ω) - P.expect (fun ω' => f (walk ω')))) ≤
    2 * exp (-(2 * (ε * ε)) / (9 * finSum (fun t => c t * c t) * tMix))

/-- Visit count `N_i = ∑_{t=1}^T I[X_t = i]` as a real number. -/
def visitCountWalk {n T : Nat} (i : Fin n) (x : Fin T → Fin n) : R :=
  finSum (fun t : Fin T => if x t = i then 1 else 0)

/-- Visit frequency `f(x) = N_i / T` used in the proof of Lemma 3. -/
noncomputable def visitFreq {n T : Nat} (i : Fin n) (x : Fin T → Fin n) : R :=
  visitCountWalk i x / ofNat T

/-- Lipschitz condition Eq. (5) for `f(x) = N_i / T` with `c_t = 1 / T`. -/
theorem visitFreq_lipschitz {n T : Nat} (hT : 0 < T) (i : Fin n) (x y : Fin T → Fin n) :
    visitFreq i x - visitFreq i y ≤
    finSum (fun t : Fin T => if x t ≠ y t then (1 : R) / ofNat T else 0) := by
  unfold visitFreq visitCountWalk
  have hTpos : (0 : R) < ofNat T := ofNat_pos hT
  have hsub : finSum (fun t : Fin T => if x t = i then (1 : R) else 0) / ofNat T -
      finSum (fun t : Fin T => if y t = i then (1 : R) else 0) / ofNat T =
      finSum (fun t : Fin T =>
        ((if x t = i then (1 : R) else 0) - (if y t = i then (1 : R) else 0)) / ofNat T) := by
    have hdiv_sum : ∀ g : Fin T → R, finSum g / ofNat T = finSum (fun t => g t / ofNat T) := by
      intro g
      show finSum g * (ofNat T).inv = finSum (fun t => g t * (ofNat T).inv)
      rw [mul_comm, ← finSum_mul_left]
      congr 1; funext t; exact mul_comm _ _
    rw [hdiv_sum, hdiv_sum]
    have hneg : -finSum (fun t : Fin T => (if y t = i then (1 : R) else 0) / ofNat T) =
        finSum (fun t : Fin T => -((if y t = i then (1 : R) else 0) / ofNat T)) := by
      have h1 := (finSum_mul_left (-1) (fun t : Fin T => (if y t = i then (1 : R) else 0) / ofNat T)).symm
      rw [neg_mul, one_mul] at h1
      rw [h1]; congr 1; funext t; rw [neg_mul, one_mul]
    rw [sub_eq_add_neg, hneg, ← finSum_add]
    congr 1; funext t
    show (if x t = i then (1 : R) else 0) * (ofNat T).inv + -((if y t = i then (1 : R) else 0) * (ofNat T).inv) =
      ((if x t = i then (1 : R) else 0) + -(if y t = i then (1 : R) else 0)) * (ofNat T).inv
    rw [right_distrib, neg_mul]
  rw [hsub]
  apply finSum_le
  intro t
  by_cases hxy : x t = y t
  · rw [hxy, sub_self]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    show 0 * (ofNat T).inv ≤ 0
    rw [zero_mul]; exact le_refl 0
  · simp only [ne_eq, hxy, not_false_eq_true, ↓reduceIte]
    apply div_le_div_of_nonneg_right _ hTpos.1
    by_cases hxi : x t = i <;> by_cases hyi : y t = i
    · exfalso; exact hxy (hxi.trans hyi.symm)
    · simp only [hxi, hyi, ↓reduceIte, sub_eq_add_neg, neg_zero, add_zero]; exact le_refl 1
    · simp only [hxi, hyi, ↓reduceIte, sub_eq_add_neg, zero_add]
      exact le_trans (neg_le_neg zero_lt_one.1 |> fun h => by rwa [neg_zero] at h) zero_lt_one.1
    · simp only [hxi, hyi, ↓reduceIte, sub_self]; exact zero_lt_one.1

/-- Expected visit frequency at stationarity: `E[N_i / T] = π_i`. -/
theorem visitFreq_expect_stationary {n T Ω : Nat} (G : FiniteGraph n) (P : FinProb Ω)
    (walk : Fin Ω → Fin T → Fin n) (hT : 0 < T) (i : Fin n)
    (hstat : ∀ t : Fin T, P.prob (fun ω => walk ω t = i) = G.stationary i) :
    P.expect (fun ω => visitFreq i (walk ω)) = G.stationary i := by
  unfold visitFreq visitCountWalk
  have hTpos : (0 : R) < ofNat T := ofNat_pos hT
  have h1 : P.expect (fun ω => finSum (fun t : Fin T => if walk ω t = i then (1 : R) else 0) / ofNat T) =
      (ofNat T).inv * P.expect (fun ω => finSum (fun t : Fin T => if walk ω t = i then (1 : R) else 0)) := by
    rw [← P.expect_mul_const]
    congr 1; funext ω; exact mul_comm _ _
  rw [h1]
  have hswap : P.expect (fun ω => finSum (fun t : Fin T => if walk ω t = i then (1 : R) else 0)) =
      finSum (fun t : Fin T => P.prob (fun ω => walk ω t = i)) := by
    unfold finSum
    rw [P.expect_natSum]
    apply natSum_congr
    intro k hk
    simp only [hk, ↓reduceDIte]
    unfold FinProb.prob
    apply P.expect_congr; intro ω
    by_cases he : walk ω ⟨k, hk⟩ = i <;> simp [he]
  rw [hswap]
  have hconst : finSum (fun t : Fin T => P.prob (fun ω => walk ω t = i)) =
      finSum (fun _ : Fin T => G.stationary i) := by
    congr 1; funext t; exact hstat t
  rw [hconst, finSum_const, ← mul_assoc, inv_mul_cancel hTpos.2.symm, one_mul]

/-- **Lemma 3 (Eq. 6 of the paper — Visit-Count Concentration):**
    Let `(X_1, ..., X_T)` be a random walk on `G` with mixing time `t_mix` started at
    stationarity `π`, satisfying Paulin's Markov-chain McDiarmid inequality (`Lemma 2`).
    Then for any `i ∈ V` and `ε ≥ 0`,
    `P(|N_i / T - π_i| ≥ ε) ≤ 2 * exp (-(2 * T * ε^2) / (9 * t_mix))`. -/
theorem lemma3_visit_concentration {n T Ω : Nat} (G : FiniteGraph n) (P : FinProb Ω)
    (walk : Fin Ω → Fin T → Fin n) (tMix : R) (hT : 0 < T)
    (hpaulin : PaulinMcDiarmid G P walk tMix)
    (i : Fin n)
    (hstat : ∀ t : Fin T, P.prob (fun ω => walk ω t = i) = G.stationary i)
    {ε : R} (hε : 0 ≤ ε) :
    P.prob (fun ω => ε ≤ abs (visitFreq i (walk ω) - G.stationary i)) ≤
    2 * exp (-(2 * ofNat T * (ε * ε)) / (9 * tMix)) := by
  have hTpos : (0 : R) < ofNat T := ofNat_pos hT
  have h1 := hpaulin.concentrate (visitFreq i) (fun _ => (1 : R) / ofNat T)
    (fun _ => div_nonneg zero_lt_one.1 hTpos.1)
    (visitFreq_lipschitz hT i) ε hε
  rw [visitFreq_expect_stationary G P walk hT i hstat] at h1
  -- Simplify `finSum (fun _ : Fin T => (1/T) * (1/T)) = 1/T` and the exponent!
  have hnorm : finSum (fun _ : Fin T => ((1 : R) / ofNat T) * ((1 : R) / ofNat T)) = (ofNat T).inv := by
    rw [finSum_const]
    show ofNat T * ((1 * (ofNat T).inv) * (1 * (ofNat T).inv)) = (ofNat T).inv
    rw [one_mul, ← mul_assoc, mul_inv_cancel hTpos.2.symm, one_mul]
  rw [hnorm] at h1
  have hexp_eq : -(2 * (ε * ε)) / (9 * (ofNat T).inv * tMix) =
      -(2 * ofNat T * (ε * ε)) / (9 * tMix) := by
    have h9t_pos : 0 < 9 * tMix := mul_pos (ofNat_pos (show 0 < 9 by omega)) hpaulin.tMix_pos
    have hden_eq : 9 * (ofNat T).inv * tMix = (9 * tMix) * (ofNat T).inv := by
      rw [mul_assoc 9, mul_comm (ofNat T).inv tMix, ← mul_assoc]
    have hinv_eq : ((9 * tMix) * (ofNat T).inv).inv = (9 * tMix).inv * ofNat T := by
      have hp : ((9 * tMix) * (ofNat T).inv) * ((9 * tMix).inv * ofNat T) = 1 := by
        rw [mul_assoc (9 * tMix), ← mul_assoc (ofNat T).inv, mul_comm (ofNat T).inv (9 * tMix).inv,
          mul_assoc (9 * tMix).inv, inv_mul_cancel hTpos.2.symm, mul_one, mul_inv_cancel h9t_pos.2.symm]
      have hne : (9 * tMix) * (ofNat T).inv ≠ 0 :=
        (mul_pos h9t_pos (inv_pos hTpos)).2.symm
      calc ((9 * tMix) * (ofNat T).inv).inv
          = ((9 * tMix) * (ofNat T).inv).inv * (((9 * tMix) * (ofNat T).inv) * ((9 * tMix).inv * ofNat T)) := by
            rw [hp, mul_one]
        _ = (9 * tMix).inv * ofNat T := by rw [← mul_assoc, inv_mul_cancel hne, one_mul]
    show -(2 * (ε * ε)) * (9 * (ofNat T).inv * tMix).inv = -(2 * ofNat T * (ε * ε)) * (9 * tMix).inv
    rw [hden_eq, hinv_eq, neg_mul, neg_mul]
    congr 1
    rw [← mul_assoc (2 * (ε * ε)), mul_comm (2 * (ε * ε)) (9 * tMix).inv,
      mul_assoc (9 * tMix).inv, mul_comm (9 * tMix).inv, mul_assoc 2, mul_comm (ε * ε) (ofNat T), ← mul_assoc 2]
  rwa [hexp_eq] at h1

/-- **Lemma 4 (Eq. 7 of the paper — Concentration of `p_hat_ij`):**
    Repaired proof avoiding the paper's `2⌈εT⌉` off-by-one intermediate step and
    weakening `T > 1/ε` to `T ≥ 1/ε` (matching Theorem 1's `T = max{d_i/ε, ...}`).
    For any `(i, j) ∈ E`, `0 < ε ≤ d_ij / (4m)`, and `1 / ε ≤ T`,
    given visit-count concentration (Lemma 3) and mutually independent excursion
    indicators `pTilde k ∈ [0, 1]` with mean `p_ij`,
    `P(|p_hat_ij - p_ij| ≥ ε) ≤ 2 * exp (-(2 * T * ε^2) / (9 * t_mix)) + 8 * ε * T * exp (-(ε^2 * T * π_i) / 4)`. -/
theorem lemma4_phat_concentration {n T Ω : Nat} (G : FiniteGraph n) (P : FinProb Ω)
    (tMix : R) (i j : Fin n) (pij : R)
    (Ni : Fin Ω → Nat) (pHat : Fin Ω → R) (pTilde : Nat → Fin Ω → R)
    (hm : 0 < G.numEdgesNat) (hT : 0 < T)
    (hpij0 : 0 ≤ pij) (hpij1 : pij ≤ 1)
    (hNi_conc : ∀ δ : R, 0 ≤ δ →
      P.prob (fun ω => δ ≤ abs (ofNat (Ni ω) / ofNat T - G.stationary i)) ≤
      2 * exp (-(2 * ofNat T * (δ * δ)) / (9 * tMix)))
    (hpHat_eq : ∀ ω, 0 < Ni ω →
      pHat ω = natSum (Ni ω) (fun k => pTilde k ω) / ofNat (Ni ω))
    (hpTilde_bounds : ∀ k ω, 0 ≤ pTilde k ω ∧ pTilde k ω ≤ 1)
    (hpTilde_mean : ∀ k, P.expect (pTilde k) = pij)
    (hpTilde_indep : ∀ K : Nat, P.MutuallyIndep K (fun k ω => pTilde k ω - pij))
    {ε : R} (hε_pos : 0 < ε) (hε_ub : ε ≤ G.dMinPair i j / (4 * G.numEdges))
    (hT_lb : 1 / ε ≤ ofNat T) :
    P.prob (fun ω => ε ≤ abs (pHat ω - pij)) ≤
    2 * exp (-(2 * ofNat T * (ε * ε)) / (9 * tMix)) +
    8 * ε * ofNat T * exp (-(ε * ε * ofNat T * G.stationary i) / 4) := by
  have hTpos : (0 : R) < ofNat T := ofNat_pos hT
  have hmpos : (0 : R) < G.numEdges := ofNat_pos hm
  have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
  have h4pos : (0 : R) < 4 := ofNat_pos (show 0 < 4 by omega)
  -- Step 1: Partition into `|N_i / T - π_i| ≥ ε` and `|N_i / T - π_i| < ε` (Eq. 8).
  have hpart := P.prob_partition
    (fun ω => ε ≤ abs (pHat ω - pij))
    (fun ω => ε ≤ abs (ofNat (Ni ω) / ofNat T - G.stationary i))
  rw [hpart]
  -- First term is bounded by `P(|N_i / T - π_i| ≥ ε) ≤ 2 * exp (-2 T ε^2 / (9 t_mix))`.
  have hterm1 : P.prob (fun ω => ε ≤ abs (pHat ω - pij) ∧ ε ≤ abs (ofNat (Ni ω) / ofNat T - G.stationary i)) ≤
      2 * exp (-(2 * ofNat T * (ε * ε)) / (9 * tMix)) :=
    le_trans (P.prob_mono fun _ h => h.2) (hNi_conc ε hε_pos.1)
  -- Step 2: Analyze `π_i - ε ≥ π_i / 2` and `ε * T ≥ 1`.
  have hε_half_pi : ε ≤ G.stationary i / 2 := by
    have h1 : G.dMinPair i j / (4 * G.numEdges) ≤ G.deg i / (4 * G.numEdges) :=
      div_le_div_of_nonneg_right (G.dMinPair_le_left i j) (mul_nonneg h4pos.1 hmpos.1)
    have h2 : G.deg i / (4 * G.numEdges) = G.stationary i / 2 := by
      unfold FiniteGraph.stationary
      have h4m : 4 * G.numEdges = (2 * G.numEdges) * 2 := by
        have h42 : (4 : R) = 2 * 2 := (ofNat_mul 2 2).symm
        rw [h42, mul_assoc 2 2 G.numEdges, mul_comm 2 G.numEdges, ← mul_assoc 2 G.numEdges 2, mul_comm G.numEdges 2]
      have h2m_pos : 0 < 2 * G.numEdges := mul_pos h2pos hmpos
      have hinv : ((2 * G.numEdges) * 2).inv = (2 * G.numEdges).inv * (2 : R).inv := by
        have hp : ((2 * G.numEdges) * 2) * ((2 * G.numEdges).inv * (2 : R).inv) = 1 := by
          rw [mul_assoc (2 * G.numEdges), ← mul_assoc 2, mul_comm 2 (2 * G.numEdges).inv,
            mul_assoc (2 * G.numEdges).inv, mul_inv_cancel h2pos.2.symm, mul_one, mul_inv_cancel h2m_pos.2.symm]
        have hne : (2 * G.numEdges) * 2 ≠ 0 := (mul_pos h2m_pos h2pos).2.symm
        calc ((2 * G.numEdges) * 2).inv
            = ((2 * G.numEdges) * 2).inv * (((2 * G.numEdges) * 2) * ((2 * G.numEdges).inv * (2 : R).inv)) := by
              rw [hp, mul_one]
          _ = (2 * G.numEdges).inv * (2 : R).inv := by rw [← mul_assoc, inv_mul_cancel hne, one_mul]
      show G.deg i * (4 * G.numEdges).inv = (G.deg i * (2 * G.numEdges).inv) * (2 : R).inv
      rw [h4m, hinv, mul_assoc]
    exact le_trans hε_ub (h2 ▸ h1)
  have hpi_sub_ge : G.stationary i / 2 ≤ G.stationary i - ε := by
    have h1 := add_le_add_left (neg_le_neg hε_half_pi) (G.stationary i)
    have hr : G.stationary i + -(G.stationary i / 2) = G.stationary i / 2 := by
      calc G.stationary i + -(G.stationary i / 2)
          = (G.stationary i / 2 + G.stationary i / 2) + -(G.stationary i / 2) := by rw [half_add_half]
        _ = G.stationary i / 2 := by rw [add_assoc, add_neg_cancel, add_zero]
    rwa [hr] at h1
  have hεT_ge1 : 1 ≤ ε * ofNat T := by
    have := mul_le_mul_of_nonneg_left hT_lb hε_pos.1
    have hl : ε * (1 / ε) = 1 := by
      show ε * (1 * ε.inv) = 1; rw [one_mul, mul_inv_cancel hε_pos.2.symm]
    rwa [hl] at this
  have hpi_sub_pos : 0 < G.stationary i - ε :=
    lt_of_lt_of_le (lt_of_lt_of_le hε_pos hε_half_pi) hpi_sub_ge
  let a := ofNat T * (G.stationary i - ε)
  let b := ofNat T * (G.stationary i + ε)
  have ha_pos : 0 < a := mul_pos hTpos hpi_sub_pos
  have ha_ge1 : 1 ≤ a := by
    have h1 : ε ≤ G.stationary i - ε := le_trans hε_half_pi hpi_sub_ge
    exact le_trans hεT_ge1 (by rw [mul_comm ε]; exact mul_le_mul_of_nonneg_left h1 hTpos.1)
  have hab : a ≤ b := by
    apply mul_le_mul_of_nonneg_left _ hTpos.1
    have h1 : -ε ≤ ε := le_trans (neg_le_neg hε_pos.1 |> fun h => by rwa [neg_zero] at h) hε_pos.1
    exact add_le_add_left h1 (G.stationary i)
  let lo := natCeil a
  let hi := natFloor b
  let count := hi - lo + 1
  -- On the event `¬ (ε ≤ |N_i/T - π_i|)`, we have `lo ≤ Ni ω ≤ hi` and `0 < Ni ω`!
  have hgood_range : ∀ ω, ¬ (ε ≤ abs (ofNat (Ni ω) / ofNat T - G.stationary i)) →
      lo ≤ Ni ω ∧ Ni ω ≤ hi ∧ 0 < Ni ω := by
    intro ω hlt_neg
    have hlt : abs (ofNat (Ni ω) / ofNat T - G.stationary i) < ε := not_le.mp hlt_neg
    have hbounds := abs_le.mp hlt.1
    have hlo_R : a ≤ ofNat (Ni ω) := by
      have h1 := add_le_add_right hbounds.1 (G.stationary i)
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, add_comm (-ε)] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hTpos.1
      rw [mul_comm (ofNat T) (ofNat (Ni ω) / ofNat T), mul_div_cancel hTpos.2.symm] at h2
      exact h2
    have hhi_R : ofNat (Ni ω) ≤ b := by
      have h1 := add_le_add_right hbounds.2 (G.stationary i)
      rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, add_comm ε] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hTpos.1
      rw [mul_comm (ofNat T) (ofNat (Ni ω) / ofNat T), mul_div_cancel hTpos.2.symm] at h2
      exact h2
    have hlo_nat : lo ≤ Ni ω := natCeil_le hlo_R
    have hhi_nat : Ni ω ≤ hi := le_natFloor hhi_R
    have hpos_nat : 0 < Ni ω := by
      have h1 : ofNat 1 ≤ ofNat (Ni ω) := le_trans ha_ge1 hlo_R
      have := ofNat_le.mp h1; omega
    exact ⟨hlo_nat, hhi_nat, hpos_nat⟩
  -- Step 3: Union bound over `k ∈ [lo, hi]` (indexed by `r < count`, `k = lo + r`).
  have hsub_union : ∀ ω,
      (ε ≤ abs (pHat ω - pij) ∧ ¬ (ε ≤ abs (ofNat (Ni ω) / ofNat T - G.stationary i))) →
      ∃ r, r < count ∧
        ε ≤ abs (natSum (lo + r) (fun m => pTilde m ω - pij) / ofNat (lo + r)) := by
    intro ω ⟨herr, hgood⟩
    obtain ⟨hlo, hhi, hpos⟩ := hgood_range ω hgood
    refine ⟨Ni ω - lo, by omega, ?_⟩
    have hkr : lo + (Ni ω - lo) = Ni ω := by omega
    rw [hkr]
    -- Show `pHat ω - pij = (∑_{m < Ni ω} (pTilde m ω - pij)) / Ni ω`
    have hrewrite : pHat ω - pij = natSum (Ni ω) (fun m => pTilde m ω - pij) / ofNat (Ni ω) := by
      rw [hpHat_eq ω hpos]
      have hsum_sub : natSum (Ni ω) (fun m => pTilde m ω - pij) =
          natSum (Ni ω) (fun m => pTilde m ω) - ofNat (Ni ω) * pij := by
        have hneg : natSum (Ni ω) (fun _ => -pij) = -(ofNat (Ni ω) * pij) := by
          rw [natSum_const, mul_neg]
        rw [sub_eq_add_neg, ← hneg, ← natSum_add]; rfl
      rw [hsum_sub]
      have hNi_ne : ofNat (Ni ω) ≠ 0 := (ofNat_pos hpos).2.symm
      show natSum (Ni ω) (fun m => pTilde m ω) * (ofNat (Ni ω)).inv + -pij =
        (natSum (Ni ω) (fun m => pTilde m ω) + -(ofNat (Ni ω) * pij)) * (ofNat (Ni ω)).inv
      rw [right_distrib, neg_mul, mul_comm (ofNat (Ni ω)) pij, mul_assoc, mul_inv_cancel hNi_ne, mul_one]
    rwa [← hrewrite]
  have hterm2_union := le_trans (P.prob_mono hsub_union) (P.prob_natSum_union_le count _)
  -- Step 4: Bound each term `r < count` by Hoeffding's inequality!
  have heach : ∀ r < count,
      P.prob (fun ω => ε ≤ abs (natSum (lo + r) (fun m => pTilde m ω - pij) / ofNat (lo + r))) ≤
      2 * exp (-(ε * ε * ofNat T * G.stationary i) / 4) := by
    intro r _
    have hk_pos : 0 < lo + r := by
      have hlo_ge1 : ofNat 1 ≤ ofNat lo := le_trans ha_ge1 (le_natCeil a)
      have := ofNat_le.mp hlo_ge1; omega
    have hhoeff := P.hoeffding_ineq (lo + r) hk_pos (fun m ω => pTilde m ω - pij)
      (hpTilde_indep (lo + r))
      (fun m _ ω => by
        have h1 := (hpTilde_bounds m ω).1
        have := add_le_add h1 (neg_le_neg hpij1); rwa [zero_add] at this)
      (fun m _ ω => by
        have h2 := (hpTilde_bounds m ω).2
        have := add_le_add h2 (neg_le_neg hpij0 |> fun h => by rwa [neg_zero] at h); rwa [add_zero] at this)
      (fun m _ => by
        show P.expect (fun ω => pTilde m ω + (-pij)) = 0
        rw [P.expect_add, hpTilde_mean m, P.expect_const, add_neg_cancel])
      hε_pos.1
    refine le_trans hhoeff ?_
    apply mul_le_mul_of_nonneg_left _ (ofNat_nonneg 2)
    apply exp_mono
    -- Show `-(ofNat (lo + r) * (ε * ε) / 2) ≤ -(ε * ε * ofNat T * π_i) / 4`
    have hk_ge_a : a ≤ ofNat (lo + r) :=
      le_trans (le_natCeil a) (ofNat_le.mpr (by omega))
    have ha_ge_half : ofNat T * (G.stationary i / 2) ≤ a :=
      mul_le_mul_of_nonneg_left hpi_sub_ge hTpos.1
    have hk_ge_half : ofNat T * (G.stationary i / 2) ≤ ofNat (lo + r) :=
      le_trans ha_ge_half hk_ge_a
    have hmul := mul_le_mul_of_nonneg_right hk_ge_half (mul_nonneg hε_pos.1 hε_pos.1)
    have hdiv := div_le_div_of_nonneg_right hmul h2pos.1
    have hlhs_eq : (ofNat T * (G.stationary i / 2)) * (ε * ε) / 2 =
        (ε * ε * ofNat T * G.stationary i) / 4 := by
      have h42 : (4 : R) = 2 * 2 := (ofNat_mul 2 2).symm
      have hinv4 : (4 : R).inv = (2 : R).inv * (2 : R).inv := by
        have hp : (4 : R) * ((2 : R).inv * (2 : R).inv) = 1 := by
          rw [h42, mul_assoc 2 2, ← mul_assoc 2 (2 : R).inv, mul_inv_cancel h2pos.2.symm, one_mul, mul_inv_cancel h2pos.2.symm]
        calc (4 : R).inv = (4 : R).inv * ((4 : R) * ((2 : R).inv * (2 : R).inv)) := by rw [hp, mul_one]
          _ = (2 : R).inv * (2 : R).inv := by rw [← mul_assoc, inv_mul_cancel h4pos.2.symm, one_mul]
      show (ofNat T * (G.stationary i * (2 : R).inv)) * (ε * ε) * (2 : R).inv =
        (ε * ε * ofNat T * G.stationary i) * (4 : R).inv
      rw [hinv4]
      calc ofNat T * (G.stationary i * (2 : R).inv) * (ε * ε) * (2 : R).inv
          = ((ofNat T * G.stationary i) * (2 : R).inv) * (ε * ε) * (2 : R).inv := by rw [← mul_assoc (ofNat T)]
        _ = ((ofNat T * G.stationary i) * (ε * ε)) * ((2 : R).inv * (2 : R).inv) := by
            rw [mul_assoc (ofNat T * G.stationary i) (2 : R).inv (ε * ε),
              mul_comm (2 : R).inv (ε * ε), ← mul_assoc (ofNat T * G.stationary i), mul_assoc]
        _ = (ε * ε * ofNat T * G.stationary i) * ((2 : R).inv * (2 : R).inv) := by
            rw [mul_comm (ofNat T * G.stationary i) (ε * ε), ← mul_assoc (ε * ε)]
    have hneg_eq : -(ε * ε * ofNat T * G.stationary i) / 4 = -((ε * ε * ofNat T * G.stationary i) / 4) := by
      show (-(ε * ε * ofNat T * G.stationary i)) * (4 : R).inv = -((ε * ε * ofNat T * G.stationary i) * (4 : R).inv)
      rw [neg_mul]
    rw [hneg_eq, ← hlhs_eq]
    exact neg_le_neg hdiv
  -- Step 5: Sum over `r < count` and apply our repaired `interval_count_le`!
  have hterm2_sum := le_trans hterm2_union (natSum_le count heach)
  rw [natSum_const] at hterm2_sum
  have hdiff_ab : b - a = 2 * (ε * ofNat T) := by
    show ofNat T * (G.stationary i + ε) - ofNat T * (G.stationary i - ε) = 2 * (ε * ofNat T)
    rw [left_distrib, sub_eq_add_neg (G.stationary i) ε, left_distrib, mul_neg,
      sub_eq_add_neg, neg_add, neg_neg]
    have h2e : ofNat T * ε + ofNat T * ε = 2 * (ε * ofNat T) := by
      have h2 : (2 : R) = 1 + 1 := ofNat_add 1 1
      rw [h2, right_distrib, one_mul, mul_comm ε (ofNat T)]
    rw [add_assoc (ofNat T * G.stationary i), ← add_assoc (ofNat T * ε),
      add_comm (ofNat T * ε) (-(ofNat T * G.stationary i)),
      ← add_assoc (ofNat T * G.stationary i), ← add_assoc (ofNat T * G.stationary i),
      add_neg_cancel, zero_add, h2e]
  have hcnt_le : ofNat count ≤ 4 * (ε * ofNat T) :=
    interval_count_le ha_pos.1 hab hdiff_ab hεT_ge1
  have hterm2_final : ofNat count * (2 * exp (-(ε * ε * ofNat T * G.stationary i) / 4)) ≤
      8 * ε * ofNat T * exp (-(ε * ε * ofNat T * G.stationary i) / 4) := by
    have h1 := mul_le_mul_of_nonneg_right hcnt_le
      (mul_nonneg h2pos.1 (exp_pos (-(ε * ε * ofNat T * G.stationary i) / 4)).1)
    have hr : 4 * (ε * ofNat T) * (2 * exp (-(ε * ε * ofNat T * G.stationary i) / 4)) =
        8 * ε * ofNat T * exp (-(ε * ε * ofNat T * G.stationary i) / 4) := by
      have h8 : (8 : R) = 4 * 2 := (ofNat_mul 4 2).symm
      rw [h8, ← mul_assoc (4 * (ε * ofNat T)) 2, mul_assoc 4 (ε * ofNat T) 2,
        mul_comm (ε * ofNat T) 2, ← mul_assoc 4 2, ← mul_assoc (4 * 2) ε (ofNat T)]
    rwa [hr] at h1
  exact add_le_add hterm1 (le_trans hterm2_sum hterm2_final)

end EdgeConductance
