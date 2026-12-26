import EdgeConductance.Graph
import EdgeConductance.FinProb

/-!
# EdgeConductance.Algorithm

Section II of the paper: executable functional specification of Algorithm
`VisitBeforeReturn`, proof of the running-average invariant Eq. (4),
conductance estimator `G_hat_ij ≥ 1`, and exact computation & space complexity
bounds (`O(d_avg T)` average, `O(d_max T)` worst-case, `O(m log T)` space).
-/

namespace EdgeConductance

open R

/-- State of Algorithm `VisitBeforeReturn` on a graph with `n` vertices.
    `recordedSum i j` is a ghost accumulator equal to `∑_{k=1}^{N_i} p_tilde_ij^k`,
    used to state and prove the running-average invariant Eq. (4). -/
structure VBRState (n : Nat) where
  visitCount : Fin n → Nat
  pHat : Fin n → Fin n → R
  pTilde : Fin n → Fin n → R
  recordedSum : Fin n → Fin n → R

namespace VBR

/-- Initial state (Steps 2–3 of `VisitBeforeReturn`): all counters and estimates are `0`. -/
def init (n : Nat) : VBRState n where
  visitCount := fun _ => 0
  pHat := fun _ _ => 0
  pTilde := fun _ _ => 0
  recordedSum := fun _ _ => 0

/-- Single iteration of Step 5 of `VisitBeforeReturn` upon visiting node `i = X_t`.
    For every neighbor `j ∈ ∂_i`:
    - `pHat i j ← (pHat i j * N_i + pTilde i j) / (N_i + 1)`
    - `pTilde i j ← 0`
    - `pTilde j i ← 1`
    - `N_i ← N_i + 1`. -/
noncomputable def step {n : Nat} (G : FiniteGraph n) (st : VBRState n) (i : Fin n) : VBRState n where
  visitCount := fun u => if u = i then st.visitCount u + 1 else st.visitCount u
  pHat := fun u v =>
    if u = i ∧ G.adj i v = true then
      (st.pHat i v * ofNat (st.visitCount i) + st.pTilde i v) / ofNat (st.visitCount i + 1)
    else st.pHat u v
  pTilde := fun u v =>
    if u = i ∧ G.adj i v = true then 0
    else if v = i ∧ G.adj i u = true then 1
    else st.pTilde u v
  recordedSum := fun u v =>
    if u = i ∧ G.adj i v = true then st.recordedSum i v + st.pTilde i v
    else st.recordedSum u v

/-- Execute `VisitBeforeReturn` along a walk `walk : List (Fin n)`. -/
noncomputable def run {n : Nat} (G : FiniteGraph n) (walk : List (Fin n)) : VBRState n :=
  walk.foldl (step G) (init n)

/-- Step 6 output: `G_hat_ij = max(1, (d_i / 2) * p_hat_ij + (d_j / 2) * p_hat_ji)`. -/
noncomputable def conductanceEstimate {n : Nat} (G : FiniteGraph n) (st : VBRState n)
    (i j : Fin n) : R :=
  rmax 1 ((G.deg i / 2) * st.pHat i j + (G.deg j / 2) * st.pHat j i)

theorem conductanceEstimate_ge_one {n : Nat} (G : FiniteGraph n) (st : VBRState n)
    (i j : Fin n) : 1 ≤ conductanceEstimate G st i j :=
  le_rmax_left 1 _

/-- Exact visit-count invariant: `N_u` equals the number of occurrences of `u` in `walk`. -/
theorem visitCount_eq_count {n : Nat} (G : FiniteGraph n) (walk : List (Fin n)) (u : Fin n) :
    (run G walk).visitCount u = walk.countP (fun x => decide (x = u)) := by
  have hgen : ∀ (w : List (Fin n)) (st : VBRState n),
      (w.foldl (step G) st).visitCount u = st.visitCount u + w.countP (fun x => decide (x = u)) := by
    intro w
    induction w with
    | nil => intro st; simp
    | cons x xs ih =>
      intro st
      simp only [List.foldl_cons, List.countP_cons]
      rw [ih (step G st x)]
      unfold step
      by_cases hux : u = x
      · subst hux; simp; omega
      · have hxu : x ≠ u := fun h => hux h.symm
        simp [hux, hxu]
  simpa [run, init] using hgen walk (init n)

/-- **Eq. (4) Running-Average Invariant (for every edge `(u, v) ∈ E`):**
    After running `VisitBeforeReturn` on any walk,
    `pHat u v * N_u = ∑_{k=1}^{N_u} p_tilde_uv^k`,
    and whenever `N_u > 0`, `pHat u v = (∑_{k=1}^{N_u} p_tilde_uv^k) / N_u`. -/
theorem eq4_edge_invariant {n : Nat} (G : FiniteGraph n) (walk : List (Fin n))
    {u v : Fin n} (huv : G.adj u v = true) :
    (run G walk).pHat u v * ofNat ((run G walk).visitCount u) = (run G walk).recordedSum u v := by
  have hgen : ∀ (w : List (Fin n)) (st : VBRState n),
      st.pHat u v * ofNat (st.visitCount u) = st.recordedSum u v →
      (w.foldl (step G) st).pHat u v * ofNat ((w.foldl (step G) st).visitCount u) =
      (w.foldl (step G) st).recordedSum u v := by
    intro w
    induction w with
    | nil => intro st h; exact h
    | cons i xs ih =>
      intro st h
      simp only [List.foldl_cons]
      apply ih (step G st i)
      unfold step
      by_cases hui : u = i
      · subst hui
        simp only [true_and, huv, ↓reduceIte]
        have hpos : (0 : R) < ofNat (st.visitCount u + 1) := ofNat_pos (show 0 < st.visitCount u + 1 by omega)
        rw [mul_div_cancel hpos.2.symm, h]
      · simp only [hui, false_and, ↓reduceIte]
        exact h
  apply hgen walk (init n)
  unfold init
  exact zero_mul _

/-- **Eq. (4) of the paper (division form):**
    For every edge `(u, v) ∈ E`, if node `u` is visited at least once (`0 < N_u`), then
    `p_hat_uv = (∑_{k=1}^{N_u} p_tilde_uv^k) / N_u`. -/
theorem eq4_running_average {n : Nat} (G : FiniteGraph n) (walk : List (Fin n))
    {u v : Fin n} (huv : G.adj u v = true) (hvis : 0 < (run G walk).visitCount u) :
    (run G walk).pHat u v = (run G walk).recordedSum u v / ofNat ((run G walk).visitCount u) := by
  have hne : ofNat ((run G walk).visitCount u) ≠ 0 := (ofNat_pos hvis).2.symm
  have hmul := eq4_edge_invariant G walk huv
  calc (run G walk).pHat u v
      = (run G walk).pHat u v * ofNat ((run G walk).visitCount u) / ofNat ((run G walk).visitCount u) :=
        (div_mul_cancel hne).symm
    _ = (run G walk).recordedSum u v / ofNat ((run G walk).visitCount u) := by rw [hmul]

/-! ### Computation and Space Complexity (Theorem 1, pp. 3 & 7) -/

/-- Per-step computation work at node `i` is `d_i` (updating neighbors in `∂_i`). -/
def totalWork {n T : Nat} (G : FiniteGraph n) (walk : Fin T → Fin n) : R :=
  finSum (fun t : Fin T => G.deg (walk t))

/-- **Worst-case computation bound (Theorem 1):**
    Running `VisitBeforeReturn` for `T` steps performs at most `T * d_max` neighbor updates. -/
theorem totalWork_le_worst_case {n T : Nat} (G : FiniteGraph n) (walk : Fin T → Fin n) :
    totalWork G walk ≤ ofNat T * G.dMax := by
  unfold totalWork
  rw [← finSum_const G.dMax]
  exact finSum_le fun t => G.deg_le_dMax (walk t)

/-- **Average computation bound at stationarity (Theorem 1):**
    If each step `X_t` has stationary marginal `P(X_t = i) = π_i`, then
    the expected total work over `T` steps equals `T * d_avg`. -/
theorem expect_totalWork_stationary {n T Ω : Nat} (G : FiniteGraph n) (P : FinProb Ω)
    (walk : Fin Ω → Fin T → Fin n)
    (hstat : ∀ (t : Fin T) (i : Fin n), P.prob (fun ω => walk ω t = i) = G.stationary i) :
    P.expect (fun ω => totalWork G (walk ω)) = ofNat T * G.dAvg := by
  unfold totalWork
  -- Swap `expect` and `finSum` over `t : Fin T`
  have hswap : P.expect (fun ω => finSum (fun t : Fin T => G.deg (walk ω t))) =
      finSum (fun t : Fin T => P.expect (fun ω => G.deg (walk ω t))) := by
    unfold finSum
    rw [P.expect_natSum]
    apply natSum_congr
    intro k hk
    simp only [hk, ↓reduceDIte]
  rw [hswap]
  -- For each `t`, `E[deg (X_t)] = ∑_i deg i * P(X_t = i) = ∑_i deg i * π_i = d_avg`!
  have hstep : ∀ t : Fin T, P.expect (fun ω => G.deg (walk ω t)) = G.dAvg := by
    intro t
    have hdecomp : ∀ ω : Fin Ω, G.deg (walk ω t) =
        finSum (fun i : Fin n => G.deg i * (if walk ω t = i then 1 else 0)) := by
      intro ω
      -- Only `i = walk ω t` contributes
      have hsingle : ∀ (m : Nat) (k : Fin m) (f : Fin m → R),
          finSum (fun i : Fin m => f i * (if k = i then 1 else 0)) = f k := by
        intro m k f
        unfold finSum
        have hgen : ∀ (r : Nat) (hr : r ≤ m),
            natSum r (fun i => if h : i < m then f ⟨i, h⟩ * (if k = ⟨i, h⟩ then 1 else 0) else 0) =
            if k.val < r then f k else 0 := by
          intro r
          induction r with
          | zero => intro _; simp [natSum]
          | succ r ih =>
            intro hr
            rw [natSum_succ, ih (by omega)]
            have hr_lt : r < m := by omega
            simp only [hr_lt, ↓reduceDIte]
            by_cases hkr : k.val < r
            · have hkr1 : k.val < r + 1 := by omega
              have hne : k ≠ ⟨r, hr_lt⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
              simp only [hkr, hkr1, hne, ↓reduceIte, mul_zero, add_zero]
            · by_cases hkeq : k.val = r
              · have hkr1 : k.val < r + 1 := by omega
                have heq : k = ⟨r, hr_lt⟩ := Fin.ext hkeq
                simp only [hkr, hkr1, ↓reduceIte]
                rw [heq]; simp only [↓reduceIte, mul_one, zero_add]
              · have hkr1 : ¬ (k.val < r + 1) := by omega
                have hne : k ≠ ⟨r, hr_lt⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
                simp only [hkr, hkr1, hne, ↓reduceIte, mul_zero, add_zero]
        have h := hgen m (Nat.le_refl m)
        simpa [k.isLt] using h
      exact (hsingle n (walk ω t) G.deg).symm
    rw [P.expect_congr hdecomp]
    -- Swap `expect` and `finSum` over `i : Fin n`
    have hswap2 : P.expect (fun ω => finSum (fun i : Fin n => G.deg i * (if walk ω t = i then 1 else 0))) =
        finSum (fun i : Fin n => G.deg i * P.prob (fun ω => walk ω t = i)) := by
      unfold finSum
      rw [P.expect_natSum]
      apply natSum_congr
      intro k hk
      simp only [hk, ↓reduceDIte]
      rw [P.expect_mul_const]
      congr 1
      unfold FinProb.prob
      apply P.expect_congr; intro ω
      by_cases he : walk ω t = ⟨k, hk⟩ <;> simp [he]
    rw [hswap2]
    unfold FiniteGraph.dAvg
    congr 1; funext i; rw [hstat t i]
  have hconst : finSum (fun t : Fin T => P.expect (fun ω => G.deg (walk ω t))) =
      finSum (fun _ : Fin T => G.dAvg) := by
    congr 1; funext t; exact hstep t
  rw [hconst, finSum_const]

/-- **Space complexity variable count (Theorem 1, p. 7):**
    Storing `N_i` (for `n` vertices) and `N_i * p_hat_ij`, `p_tilde_ij`, `G_hat_ij`
    (for `2m` directed edges) uses `n + 6m` scalar variables; for any connected graph
    (`n ≤ m + 1`), this is at most `7m + 1` (`O(m)` variables, each of size `O(log T)` bits). -/
theorem space_num_variables_le {n m : Nat} (hconn : n ≤ m + 1) :
    n + 3 * (2 * m) ≤ 7 * m + 1 := by
  omega

/-- Every visit counter `N_i` is bounded by the walk length `T` (so exact integer
    representation requires `O(log T)` bits). -/
theorem visitCount_le_length {n : Nat} (G : FiniteGraph n) (walk : List (Fin n)) (u : Fin n) :
    (run G walk).visitCount u ≤ walk.length := by
  rw [visitCount_eq_count]
  exact List.countP_le_length

end VBR

end EdgeConductance
