import EdgeConductance.ExpLog

/-!
# EdgeConductance.FinProb

Finite probability spaces on `Fin N`, expectation, union bounds, partitioning,
Markov's inequality, and an **unconditional** proof of **Hoeffding's inequality**
for mutually independent random variables in `[-1, 1]` with zero mean.
-/

namespace EdgeConductance

open R

/-- A finite probability space on `Fin N`. -/
structure FinProb (N : Nat) where
  w : Fin N → R
  w_nonneg : ∀ ω : Fin N, 0 ≤ w ω
  sum_w : finSum w = 1

namespace FinProb

open Classical in
/-- Indicator function `I[E ω] : R` (1 if `E ω`, 0 otherwise). -/
noncomputable def ind {N : Nat} (E : Fin N → Prop) (ω : Fin N) : R :=
  if E ω then 1 else 0

/-- Expectation of a random variable `X : Fin N → R`. -/
def expect {N : Nat} (P : FinProb N) (X : Fin N → R) : R :=
  finSum (fun ω => P.w ω * X ω)

open Classical in
/-- Probability of an event `E : Fin N → Prop`. -/
noncomputable def prob {N : Nat} (P : FinProb N) (E : Fin N → Prop) : R :=
  P.expect (fun ω => if E ω then 1 else 0)

theorem expect_add {N : Nat} (P : FinProb N) (X Y : Fin N → R) :
    P.expect (fun ω => X ω + Y ω) = P.expect X + P.expect Y := by
  unfold expect
  rw [← finSum_add]
  congr 1; funext ω; exact left_distrib _ _ _

theorem expect_mul_const {N : Nat} (P : FinProb N) (c : R) (X : Fin N → R) :
    P.expect (fun ω => c * X ω) = c * P.expect X := by
  unfold expect
  rw [← finSum_mul_left]
  congr 1; funext ω
  rw [← mul_assoc, mul_comm (P.w ω) c, mul_assoc]

theorem expect_const {N : Nat} (P : FinProb N) (c : R) :
    P.expect (fun _ => c) = c := by
  unfold expect
  have h1 : finSum (fun ω => P.w ω * c) = c * finSum P.w := by
    rw [← finSum_mul_left]; congr 1; funext ω; exact mul_comm _ _
  rw [h1, P.sum_w, mul_one]

theorem expect_le {N : Nat} (P : FinProb N) {X Y : Fin N → R} (h : ∀ ω, X ω ≤ Y ω) :
    P.expect X ≤ P.expect Y :=
  finSum_le fun ω => mul_le_mul_of_nonneg_left (h ω) (P.w_nonneg ω)

theorem expect_nonneg {N : Nat} (P : FinProb N) {X : Fin N → R} (h : ∀ ω, 0 ≤ X ω) :
    0 ≤ P.expect X :=
  finSum_nonneg fun ω => mul_nonneg (P.w_nonneg ω) (h ω)

theorem expect_congr {N : Nat} (P : FinProb N) {X Y : Fin N → R} (h : ∀ ω, X ω = Y ω) :
    P.expect X = P.expect Y := by
  congr 1; funext ω; exact h ω

theorem expect_natSum {N : Nat} (P : FinProb N) (m : Nat) (X : Nat → Fin N → R) :
    P.expect (fun ω => natSum m (fun k => X k ω)) = natSum m (fun k => P.expect (X k)) := by
  induction m with
  | zero =>
    rw [natSum_zero]
    exact P.expect_const 0
  | succ m ih =>
    rw [natSum_succ]
    have h1 : P.expect (fun ω => natSum (m + 1) (fun k => X k ω)) =
        P.expect (fun ω => natSum m (fun k => X k ω) + X m ω) := rfl
    rw [h1, P.expect_add, ih]

theorem prob_nonneg {N : Nat} (P : FinProb N) (E : Fin N → Prop) : 0 ≤ P.prob E := by
  apply P.expect_nonneg
  intro ω; by_cases h : E ω
  · simp only [h, ↓reduceIte]; exact zero_lt_one.1
  · simp only [h, ↓reduceIte]; exact le_refl 0

theorem prob_le_one {N : Nat} (P : FinProb N) (E : Fin N → Prop) : P.prob E ≤ 1 := by
  rw [← P.expect_const 1]
  apply P.expect_le
  intro ω; by_cases h : E ω
  · simp only [h, ↓reduceIte]; exact le_refl 1
  · simp only [h, ↓reduceIte]; exact zero_lt_one.1

theorem prob_mono {N : Nat} (P : FinProb N) {A B : Fin N → Prop} (h : ∀ ω, A ω → B ω) :
    P.prob A ≤ P.prob B := by
  apply P.expect_le
  intro ω
  by_cases ha : A ω
  · simp only [ha, h ω ha, ↓reduceIte]; exact le_refl 1
  · by_cases hb : B ω
    · simp only [ha, hb, ↓reduceIte]; exact zero_lt_one.1
    · simp only [ha, hb, ↓reduceIte]; exact le_refl 0

theorem prob_union_le {N : Nat} (P : FinProb N) (A B : Fin N → Prop) :
    P.prob (fun ω => A ω ∨ B ω) ≤ P.prob A + P.prob B := by
  unfold prob
  rw [← P.expect_add]
  apply P.expect_le
  intro ω
  by_cases ha : A ω <;> by_cases hb : B ω
  · simp only [ha, hb, or_self, ↓reduceIte]
    have := add_le_add_left zero_lt_one.1 (1 : R); rwa [add_zero] at this
  · simp [ha, hb, add_zero, le_refl]
  · simp [ha, hb, zero_add, le_refl]
  · simp [ha, hb, add_zero, le_refl]

theorem prob_partition {N : Nat} (P : FinProb N) (A B : Fin N → Prop) :
    P.prob A = P.prob (fun ω => A ω ∧ B ω) + P.prob (fun ω => A ω ∧ ¬ B ω) := by
  unfold prob
  rw [← P.expect_add]
  apply P.expect_congr
  intro ω
  by_cases ha : A ω <;> by_cases hb : B ω <;> simp [ha, hb, add_zero, zero_add]

theorem prob_natSum_union_le {N : Nat} (P : FinProb N) (m : Nat) (E : Nat → Fin N → Prop) :
    P.prob (fun ω => ∃ k, k < m ∧ E k ω) ≤ natSum m (fun k => P.prob (E k)) := by
  induction m with
  | zero =>
    rw [natSum_zero]
    unfold prob
    refine le_trans (P.expect_le (Y := fun _ => 0) fun ω => ?_) (by rw [P.expect_const]; exact le_refl 0)
    have hn : ¬ (∃ k, k < 0 ∧ E k ω) := by rintro ⟨k, hk, _⟩; omega
    simp only [hn, ↓reduceIte]; exact le_refl 0
  | succ m ih =>
    rw [natSum_succ]
    have hsub : ∀ ω, (∃ k, k < m + 1 ∧ E k ω) → (∃ k, k < m ∧ E k ω) ∨ E m ω := by
      intro ω ⟨k, hk, hEk⟩
      by_cases hkm : k < m
      · exact Or.inl ⟨k, hkm, hEk⟩
      · have : k = m := by omega
        exact Or.inr (this ▸ hEk)
    exact le_trans (P.prob_mono hsub) (le_trans (P.prob_union_le _ _) (add_le_add_right ih _))

theorem prob_finSum_union_le {N M : Nat} (P : FinProb N) (E : Fin M → Fin N → Prop) :
    P.prob (fun ω => ∃ k : Fin M, E k ω) ≤ finSum (fun k => P.prob (E k)) := by
  unfold finSum
  have h1 := P.prob_natSum_union_le M (fun k ω => ∃ h : k < M, E ⟨k, h⟩ ω)
  have hsub : ∀ ω, (∃ k : Fin M, E k ω) → (∃ k, k < M ∧ ∃ h : k < M, E ⟨k, h⟩ ω) := by
    intro ω ⟨k, hk⟩; exact ⟨k.val, k.isLt, k.isLt, hk⟩
  refine le_trans (P.prob_mono hsub) (le_trans h1 ?_)
  apply natSum_le M
  intro k hk
  simp only [hk, ↓reduceDIte]
  exact P.prob_mono fun ω ⟨_, hE⟩ => hE

/-- Markov's inequality for nonnegative random variables. -/
theorem markov_ineq {N : Nat} (P : FinProb N) {X : Fin N → R} (hX : ∀ ω, 0 ≤ X ω)
    {a : R} (ha : 0 < a) :
    P.prob (fun ω => a ≤ X ω) ≤ P.expect X / a := by
  rw [le_div_iff ha, mul_comm]
  unfold prob
  rw [← P.expect_mul_const]
  apply P.expect_le
  intro ω
  by_cases h : a ≤ X ω
  · simp [h, mul_one]
  · simp [h, mul_zero, hX ω]

/-! ### Unconditional Proof of Hoeffding's Inequality -/

/-- Finite product `∏_{k=0}^{m-1} f k`. -/
def natProd (m : Nat) (f : Nat → R) : R :=
  match m with
  | 0 => 1
  | k + 1 => natProd k f * f k

theorem natProd_zero (f : Nat → R) : natProd 0 f = 1 := rfl
theorem natProd_succ (m : Nat) (f : Nat → R) : natProd (m + 1) f = natProd m f * f m := rfl

theorem natProd_nonneg (m : Nat) {f : Nat → R} (h : ∀ k < m, 0 ≤ f k) : 0 ≤ natProd m f := by
  induction m with
  | zero => exact zero_lt_one.1
  | succ m ih =>
    rw [natProd_succ]
    exact mul_nonneg (ih fun k hk => h k (by omega)) (h m (by omega))

theorem natProd_le (m : Nat) {f g : Nat → R}
    (hf : ∀ k < m, 0 ≤ f k) (hfg : ∀ k < m, f k ≤ g k) :
    natProd m f ≤ natProd m g := by
  induction m with
  | zero => exact le_refl 1
  | succ m ih =>
    rw [natProd_succ, natProd_succ]
    have h1 := ih (fun k hk => hf k (by omega)) (fun k hk => hfg k (by omega))
    have h2 := hfg m (by omega)
    have hgnn : 0 ≤ natProd m g := natProd_nonneg m fun k hk => le_trans (hf k (by omega)) (hfg k (by omega))
    exact le_trans (mul_le_mul_of_nonneg_right h1 (hf m (by omega)))
      (mul_le_mul_of_nonneg_left h2 hgnn)

theorem exp_natSum (m : Nat) (f : Nat → R) :
    exp (natSum m f) = natProd m (fun k => exp (f k)) := by
  induction m with
  | zero => rw [natSum_zero, natProd_zero, exp_zero]
  | succ m ih => rw [natSum_succ, natProd_succ, exp_add, ih]

theorem natProd_const (m : Nat) (c : R) : natProd m (fun _ => c) = c ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [natProd_succ, pow_succ, ih]

/-- Mutual independence of a family of random variables `X_0, ..., X_{K-1}`:
    for any real-valued functions `g_k`, `E[∏_{k<K} g_k(X_k)] = ∏_{k<K} E[g_k(X_k)]`. -/
def MutuallyIndep {N : Nat} (P : FinProb N) (K : Nat) (X : Nat → Fin N → R) : Prop :=
  ∀ g : Nat → R → R,
    P.expect (fun ω => natProd K (fun k => g k (X k ω))) =
    natProd K (fun k => P.expect (fun ω => g k (X k ω)))

/-- Convexity inequality for `exp` on `[-1, 1]`:
    for all `s : R` and `-1 ≤ u ≤ 1`,
    `exp (s * u) ≤ ((1 + u) / 2) * exp s + ((1 - u) / 2) * exp (-s)`.
    Proved completely elementarily from `1 + t ≤ exp t`! -/
theorem exp_convex_unit (s u : R) (hu1 : -1 ≤ u) (hu2 : u ≤ 1) :
    exp (s * u) ≤ ((1 + u) / 2) * exp s + ((1 - u) / 2) * exp (-s) := by
  have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
  have hp1 : 0 ≤ (1 + u) / 2 := div_nonneg (by have := add_le_add_left hu1 1; rwa [add_neg_cancel] at this) h2pos.1
  have hp2 : 0 ≤ (1 - u) / 2 := div_nonneg (sub_nonneg.mpr hu2) h2pos.1
  have h1 : 1 + s * (1 - u) ≤ exp (s * (1 - u)) := add_one_le_exp _
  have h2 : 1 + -(s * (1 + u)) ≤ exp (-(s * (1 + u))) := add_one_le_exp _
  have hcomb : ((1 + u) / 2) * (1 + s * (1 - u)) + ((1 - u) / 2) * (1 + -(s * (1 + u))) ≤
      ((1 + u) / 2) * exp (s * (1 - u)) + ((1 - u) / 2) * exp (-(s * (1 + u))) :=
    add_le_add (mul_le_mul_of_nonneg_left h1 hp1) (mul_le_mul_of_nonneg_left h2 hp2)
  -- The LHS equals `1`!
  have hlhs : ((1 + u) / 2) * (1 + s * (1 - u)) + ((1 - u) / 2) * (1 + -(s * (1 + u))) = 1 := by
    rw [left_distrib, left_distrib, mul_one, mul_one, mul_neg]
    have hsum1 : (1 + u) / 2 + (1 - u) / 2 = 1 := by
      show (1 + u) * (2 : R).inv + (1 - u) * (2 : R).inv = 1
      rw [← right_distrib]
      have h2eq : (1 + u) + (1 - u) = 2 := by
        rw [sub_eq_add_neg, add_assoc 1 u, ← add_assoc u 1 (-u), add_comm u 1, add_assoc 1 u (-u),
          add_neg_cancel, add_zero]
        exact (ofNat_add 1 1).symm
      rw [h2eq, mul_inv_cancel h2pos.2.symm]
    have hcancel : (1 + u) / 2 * (s * (1 - u)) = (1 - u) / 2 * (s * (1 + u)) := by
      show ((1 + u) * (2 : R).inv) * (s * (1 - u)) = ((1 - u) * (2 : R).inv) * (s * (1 + u))
      rw [mul_assoc (1 + u), mul_comm (2 : R).inv, ← mul_assoc (1 + u),
        mul_assoc (1 - u), mul_comm (2 : R).inv, ← mul_assoc (1 - u)]
      congr 1
      rw [← mul_assoc (1 + u), mul_comm (1 + u) s, mul_assoc s, mul_comm (1 + u) (1 - u),
        ← mul_assoc s, mul_comm s (1 - u), mul_assoc]
    rw [hcancel]
    let A := (1 + u) / 2
    let B := (1 - u) / 2
    let C := (1 - u) / 2 * (s * (1 + u))
    show (A + C) + (B + -C) = 1
    calc (A + C) + (B + -C) = (A + B) + (C + -C) := by
          rw [add_assoc A C, ← add_assoc C B (-C), add_comm C B, add_assoc B C (-C), ← add_assoc A B]
      _ = 1 := by rw [add_neg_cancel, add_zero, hsum1]
  rw [hlhs] at hcomb
  -- Multiply both sides by `exp (s * u) > 0`
  have hmul := mul_le_mul_of_nonneg_left hcomb (exp_pos (s * u)).1
  rw [mul_one, left_distrib] at hmul
  have ht1 : exp (s * u) * (((1 + u) / 2) * exp (s * (1 - u))) = ((1 + u) / 2) * exp s := by
    rw [← mul_assoc, mul_comm (exp (s * u)) ((1 + u) / 2), mul_assoc, ← exp_add]
    congr 2
    rw [sub_eq_add_neg, left_distrib, mul_one, mul_neg, add_comm s, ← add_assoc, add_neg_cancel, zero_add]
  have ht2 : exp (s * u) * (((1 - u) / 2) * exp (-(s * (1 + u)))) = ((1 - u) / 2) * exp (-s) := by
    rw [← mul_assoc, mul_comm (exp (s * u)) ((1 - u) / 2), mul_assoc, ← exp_add]
    congr 2
    rw [left_distrib, mul_one, neg_add, add_comm (-s), ← add_assoc, add_neg_cancel, zero_add]
  rwa [ht1, ht2] at hmul

/-- Hoeffding's MGF lemma: for `Y ∈ [-1, 1]` with `E[Y] = 0`, `E[exp (s * Y)] ≤ exp (s^2 / 2)`. -/
theorem hoeffding_mgf_bound {N : Nat} (P : FinProb N) (Y : Fin N → R)
    (hlow : ∀ ω, -1 ≤ Y ω) (hhigh : ∀ ω, Y ω ≤ 1) (hmean : P.expect Y = 0) (s : R) :
    P.expect (fun ω => exp (s * Y ω)) ≤ exp (s * s / 2) := by
  have h1 : P.expect (fun ω => exp (s * Y ω)) ≤
      P.expect (fun ω => ((1 + Y ω) / 2) * exp s + ((1 - Y ω) / 2) * exp (-s)) :=
    P.expect_le fun ω => exp_convex_unit s (Y ω) (hlow ω) (hhigh ω)
  have h2 : P.expect (fun ω => ((1 + Y ω) / 2) * exp s + ((1 - Y ω) / 2) * exp (-s)) =
      (exp s + exp (-s)) / 2 := by
    have hsplit : ∀ ω, ((1 + Y ω) / 2) * exp s + ((1 - Y ω) / 2) * exp (-s) =
        (exp s + exp (-s)) / 2 + ((exp s - exp (-s)) / 2) * Y ω := by
      intro ω
      show ((1 + Y ω) * (2 : R).inv) * exp s + ((1 - Y ω) * (2 : R).inv) * exp (-s) =
        (exp s + exp (-s)) * (2 : R).inv + ((exp s - exp (-s)) * (2 : R).inv) * Y ω
      rw [right_distrib, one_mul, sub_eq_add_neg 1 (Y ω), right_distrib 1 (-Y ω), one_mul, neg_mul,
        right_distrib ((2 : R).inv), right_distrib ((2 : R).inv), neg_mul, right_distrib (exp s),
        sub_eq_add_neg (exp s), right_distrib (exp s), neg_mul, right_distrib (exp s * (2 : R).inv), neg_mul]
      let a := (2 : R).inv * exp s
      let b := Y ω * (2 : R).inv * exp s
      let c := (2 : R).inv * exp (-s)
      let d := Y ω * (2 : R).inv * exp (-s)
      have ha : exp s * (2 : R).inv = a := mul_comm _ _
      have hc : exp (-s) * (2 : R).inv = c := mul_comm _ _
      have hb : a * Y ω = b := by
        show (2 : R).inv * exp s * Y ω = Y ω * (2 : R).inv * exp s
        rw [mul_comm ((2 : R).inv * exp s), ← mul_assoc]
      have hd : c * Y ω = d := by
        show (2 : R).inv * exp (-s) * Y ω = Y ω * (2 : R).inv * exp (-s)
        rw [mul_comm ((2 : R).inv * exp (-s)), ← mul_assoc]
      rw [ha, hc, hb, hd]
      show (a + b) + (c + -d) = (a + c) + (b + -d)
      rw [add_assoc a b, ← add_assoc b c (-d), add_comm b c, add_assoc c b (-d), ← add_assoc a c]
    rw [P.expect_congr hsplit, P.expect_add, P.expect_const, P.expect_mul_const, hmean, mul_zero, add_zero]
  rw [h2] at h1
  exact le_trans h1 (cosh_le_exp_half_sq s)

/-- **Hoeffding's Inequality (Two-sided, matching Lemma 4 of the paper):**
    For `K ≥ 1` mutually independent zero-mean random variables `X_k ∈ [-1, 1]`
    and `S_K = ∑_{k<K} X_k`, for every `ε ≥ 0`,
    `P(|S_K / K| ≥ ε) ≤ 2 * exp (-(K * ε^2 / 2))`. -/
theorem hoeffding_ineq {N : Nat} (P : FinProb N) (K : Nat) (hK : 0 < K)
    (X : Nat → Fin N → R)
    (hind : P.MutuallyIndep K X)
    (hlow : ∀ k < K, ∀ ω, -1 ≤ X k ω)
    (hhigh : ∀ k < K, ∀ ω, X k ω ≤ 1)
    (hmean : ∀ k < K, P.expect (X k) = 0)
    {ε : R} (hε : 0 ≤ ε) :
    P.prob (fun ω => ε ≤ abs (natSum K (fun k => X k ω) / ofNat K)) ≤
    2 * exp (-(ofNat K * (ε * ε) / 2)) := by
  have hKpos : (0 : R) < ofNat K := ofNat_pos hK
  -- One-sided Chernoff bound for any zero-mean `Y_k ∈ [-1, 1]`
  have hone_sided : ∀ Y : Nat → Fin N → R,
      P.MutuallyIndep K Y →
      (∀ k < K, ∀ ω, -1 ≤ Y k ω) →
      (∀ k < K, ∀ ω, Y k ω ≤ 1) →
      (∀ k < K, P.expect (Y k) = 0) →
      P.prob (fun ω => ε ≤ natSum K (fun k => Y k ω) / ofNat K) ≤
      exp (-(ofNat K * (ε * ε) / 2)) := by
    intro Y hYind hYlow hYhigh hYmean
    -- For `s = ε`, `ε ≤ S_K / K ↔ exp (ε * (K * ε)) ≤ exp (ε * S_K)`
    have hsub : ∀ ω, ε ≤ natSum K (fun k => Y k ω) / ofNat K →
        exp (ε * (ofNat K * ε)) ≤ exp (ε * natSum K (fun k => Y k ω)) := by
      intro ω hω
      apply exp_mono
      exact mul_le_mul_of_nonneg_left ((le_div_iff hKpos).mp hω |> fun h => by rwa [mul_comm] at h) hε
    have hmarkov := P.markov_ineq (X := fun ω => exp (ε * natSum K (fun k => Y k ω)))
      (fun ω => (exp_pos _).1) (exp_pos (ε * (ofNat K * ε)))
    have h1 := le_trans (P.prob_mono hsub) hmarkov
    -- Compute `E[exp (ε * S_K)] = ∏_{k<K} E[exp (ε * Y_k)] ≤ exp (K * (ε^2 / 2))`
    have hmgf : P.expect (fun ω => exp (ε * natSum K (fun k => Y k ω))) ≤
        exp (ofNat K * (ε * ε / 2)) := by
      have heq : (fun ω => exp (ε * natSum K (fun k => Y k ω))) =
          (fun ω => natProd K (fun k => exp (ε * Y k ω))) := by
        funext ω; rw [← natSum_mul_left, exp_natSum]
      rw [heq, hYind (fun _ y => exp (ε * y))]
      have hprod_le : natProd K (fun k => P.expect (fun ω => exp (ε * Y k ω))) ≤
          natProd K (fun _ => exp (ε * ε / 2)) := by
        apply natProd_le K
        · intro k _; exact P.expect_nonneg fun ω => (exp_pos _).1
        · intro k hk; exact P.hoeffding_mgf_bound (Y k) (hYlow k hk) (hYhigh k hk) (hYmean k hk) ε
      have hpow_exp : ∀ m : Nat, ∀ z : R, (exp z) ^ m = exp (ofNat m * z) := by
        intro m z; induction m with
        | zero =>
          rw [pow_zero]
          have h0 : ofNat 0 * z = 0 := zero_mul z
          rw [h0, exp_zero]
        | succ m ih =>
          rw [pow_succ, ih, ← exp_add, ofNat_add m 1, right_distrib]
          change exp (ofNat m * z + z) = exp (ofNat m * z + 1 * z)
          rw [one_mul]
      rw [natProd_const, hpow_exp] at hprod_le
      exact hprod_le
    have h2 := le_trans h1 (div_le_div_of_nonneg_right hmgf (exp_pos _).1)
    have hsimp : exp (ofNat K * (ε * ε / 2)) / exp (ε * (ofNat K * ε)) = exp (-(ofNat K * (ε * ε) / 2)) := by
      show exp (ofNat K * (ε * ε / 2)) * (exp (ε * (ofNat K * ε))).inv = exp (-(ofNat K * (ε * ε) / 2))
      rw [← exp_neg, ← exp_add]
      congr 1
      have hre1 : ofNat K * (ε * ε / 2) = (ofNat K * (ε * ε)) / 2 := by
        show ofNat K * ((ε * ε) * (2 : R).inv) = (ofNat K * (ε * ε)) * (2 : R).inv
        rw [mul_assoc (ofNat K) (ε * ε) (2 : R).inv]
      have hre2 : ε * (ofNat K * ε) = ofNat K * (ε * ε) := by
        rw [← mul_assoc, mul_comm ε (ofNat K), mul_assoc]
      rw [hre1, hre2]
      calc (ofNat K * (ε * ε)) / 2 + -(ofNat K * (ε * ε))
          = (ofNat K * (ε * ε)) / 2 + -((ofNat K * (ε * ε)) / 2 + (ofNat K * (ε * ε)) / 2) := by
            rw [half_add_half]
        _ = -((ofNat K * (ε * ε)) / 2) := by
            rw [neg_add, ← add_assoc, add_neg_cancel, zero_add]
    rwa [hsimp] at h2
  -- Two-sided bound by union bound on `X` and `-X`
  have hneg_ind : P.MutuallyIndep K (fun k ω => -X k ω) := by
    intro g; exact hind (fun k y => g k (-y))
  have hneg_low : ∀ k < K, ∀ ω, -1 ≤ -X k ω := fun k hk ω => neg_le_neg (hhigh k hk ω)
  have hneg_high : ∀ k < K, ∀ ω, -X k ω ≤ 1 := fun k hk ω => by
    have := neg_le_neg (hlow k hk ω); rwa [neg_neg] at this
  have hneg_mean : ∀ k < K, P.expect (fun ω => -X k ω) = 0 := by
    intro k hk
    have h1 : (fun ω => -X k ω) = (fun ω => (-1 : R) * X k ω) := by
      funext ω; rw [neg_mul, one_mul]
    rw [h1, P.expect_mul_const, hmean k hk, mul_zero]
  have hpos_bound := hone_sided X hind hlow hhigh hmean
  have hneg_bound := hone_sided (fun k ω => -X k ω) hneg_ind hneg_low hneg_high hneg_mean
  have hsplit : ∀ ω, ε ≤ abs (natSum K (fun k => X k ω) / ofNat K) →
      (ε ≤ natSum K (fun k => X k ω) / ofNat K) ∨
      (ε ≤ natSum K (fun k => -X k ω) / ofNat K) := by
    intro ω hω
    have hneg_sum : natSum K (fun k => -X k ω) / ofNat K = -(natSum K (fun k => X k ω) / ofNat K) := by
      have hs : ∀ m : Nat, natSum m (fun k => -X k ω) = -natSum m (fun k => X k ω) := by
        intro m; induction m with
        | zero => rw [natSum_zero, natSum_zero, neg_zero]
        | succ m ih => rw [natSum_succ, natSum_succ, ih, neg_add]
      rw [hs K]; show (-natSum K (fun k => X k ω)) * (ofNat K).inv = -(natSum K (fun k => X k ω) * (ofNat K).inv)
      rw [neg_mul]
    rw [hneg_sum]
    unfold abs at hω
    by_cases h0 : 0 ≤ natSum K (fun k => X k ω) / ofNat K
    · rw [if_pos h0] at hω; exact Or.inl hω
    · rw [if_neg h0] at hω; exact Or.inr hω
  have hu := le_trans (P.prob_mono hsplit) (P.prob_union_le _ _)
  have h2eq : exp (-(ofNat K * (ε * ε) / 2)) + exp (-(ofNat K * (ε * ε) / 2)) =
      2 * exp (-(ofNat K * (ε * ε) / 2)) := by
    have h2 : (2 : R) = 1 + 1 := ofNat_add 1 1
    rw [h2, right_distrib, one_mul]
  rw [← h2eq]
  exact le_trans hu (add_le_add hpos_bound hneg_bound)

end FinProb

end EdgeConductance
