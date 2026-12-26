import EdgeConductance.Real

/-!
# EdgeConductance.ExpLog

Self-contained zero-dependency construction of `exp` (via Taylor series) and
`log` (via bisection on `exp`) over `R`, together with:
- `exp_zero`, `exp_add`, `exp_pos`, `exp_neg`, `add_one_le_exp`, `exp_mono`, `exp_strictMono`
- `cosh_le_exp_half_sq`: `(exp x + exp (-x)) / 2 ≤ exp (x * x / 2)` (for Hoeffding's inequality)
- `exp_log`, `log_exp`, `log_mono`, `log_pos`
- Elementary threshold inequalities from Proof of Theorem 1 & Lemma 4:
  - `mul_exp_neg_le`, `c2_mul_T_exp_le`, `two_exp_le`, `interval_count_le`
-/

namespace EdgeConductance

namespace R

/-- Factorial function on `Nat`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem ofNat_fact_pos (n : Nat) : (0 : R) < ofNat (fact n) :=
  ofNat_pos (fact_pos n)

theorem ofNat_fact_ne_zero (n : Nat) : ofNat (fact n) ≠ 0 :=
  (ofNat_fact_pos n).2.symm

/-- `k`-th term of the exponential Taylor series: `x^k / k!`. -/
noncomputable def expTerm (x : R) (k : Nat) : R :=
  (x ^ k) / ofNat (fact k)

/-- Partial sum `∑_{k=0}^{n} x^k / k!`. -/
noncomputable def expPartialSum (x : R) (n : Nat) : R :=
  natSum (n + 1) (expTerm x)

theorem expTerm_zero (x : R) : expTerm x 0 = 1 := by
  unfold expTerm
  show (1 : R) * (1 : R).inv = 1
  exact mul_inv_cancel zero_ne_one.symm

theorem expTerm_succ (x : R) (k : Nat) :
    expTerm x (k + 1) = expTerm x k * (x / ofNat (k + 1)) := by
  unfold expTerm
  have hf : ofNat (fact (k + 1)) = ofNat (k + 1) * ofNat (fact k) := by
    simp only [fact]; exact ofNat_mul (k + 1) (fact k)
  have h1 : ofNat (k + 1) ≠ 0 := (ofNat_pos (show 0 < k + 1 by omega)).2.symm
  have h2 : ofNat (fact k) ≠ 0 := ofNat_fact_ne_zero k
  have hinv : (ofNat (k + 1) * ofNat (fact k)).inv = (ofNat (fact k)).inv * (ofNat (k + 1)).inv := by
    have hprod : (ofNat (k + 1) * ofNat (fact k)) * ((ofNat (fact k)).inv * (ofNat (k + 1)).inv) = 1 := by
      rw [mul_assoc, ← mul_assoc (ofNat (fact k)), mul_inv_cancel h2, one_mul, mul_inv_cancel h1]
    calc (ofNat (k + 1) * ofNat (fact k)).inv
        = (ofNat (k + 1) * ofNat (fact k)).inv * 1 := (mul_one _).symm
      _ = (ofNat (k + 1) * ofNat (fact k)).inv * ((ofNat (k + 1) * ofNat (fact k)) * ((ofNat (fact k)).inv * (ofNat (k + 1)).inv)) := by
          rw [hprod]
      _ = ((ofNat (k + 1) * ofNat (fact k)).inv * (ofNat (k + 1) * ofNat (fact k))) * ((ofNat (fact k)).inv * (ofNat (k + 1)).inv) :=
          (mul_assoc _ _ _).symm
      _ = (ofNat (fact k)).inv * (ofNat (k + 1)).inv := by
          rw [inv_mul_cancel (by rw [← hf]; exact ofNat_fact_ne_zero (k + 1)), one_mul]
  change (x ^ k * x) * (ofNat (fact (k + 1))).inv = (x ^ k * (ofNat (fact k)).inv) * (x * (ofNat (k + 1)).inv)
  rw [hf, hinv]
  rw [mul_assoc, ← mul_assoc x, mul_comm x (ofNat (fact k)).inv, mul_assoc (ofNat (fact k)).inv, ← mul_assoc]

theorem abs_expTerm (x : R) (k : Nat) : abs (expTerm x k) = expTerm (abs x) k := by
  unfold expTerm
  have hpos : (0 : R) < ofNat (fact k) := ofNat_fact_pos k
  show abs (x ^ k * (ofNat (fact k)).inv) = (abs x) ^ k * (ofNat (fact k)).inv
  rw [abs_mul, abs_pow, abs_of_nonneg (inv_pos hpos).1]

theorem expTerm_nonneg {x : R} (hx : 0 ≤ x) (k : Nat) : 0 ≤ expTerm x k :=
  div_nonneg (pow_nonneg hx k) (ofNat_fact_pos k).1

theorem natSum_congr {n : Nat} {f g : Nat → R} (h : ∀ i < n, f i = g i) :
    natSum n f = natSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [natSum_succ, natSum_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem natSum_add_split (a d : Nat) (f : Nat → R) :
    natSum (a + d) f = natSum a f + natSum d (fun j => f (a + j)) := by
  induction d with
  | zero => rw [Nat.add_zero, natSum_zero, add_zero]
  | succ d ih => rw [Nat.add_succ, natSum_succ, natSum_succ, ih, add_assoc]

theorem natSum_succ_shift (n : Nat) (f : Nat → R) :
    natSum (n + 1) f = f 0 + natSum n (fun j => f (j + 1)) := by
  induction n with
  | zero => simp [natSum, zero_add, add_zero]
  | succ n ih => rw [natSum_succ, ih, natSum_succ, add_assoc]

theorem natSum_swap (m n : Nat) (f : Nat → Nat → R) :
    natSum m (fun i => natSum n (fun j => f i j)) =
    natSum n (fun j => natSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    rw [natSum_zero]
    symm
    induction n with
    | zero => rfl
    | succ n ih => rw [natSum_succ, ih, natSum_zero, add_zero]
  | succ m ih =>
    rw [natSum_succ, ih, ← natSum_add]
    rfl

/-- For `k ≥ 2 * ⌈|x|⌉`, the ratio `|x| / (k + 1) ≤ 1/2`, so terms decay geometrically. -/
theorem abs_expTerm_tail_bound (x : R) :
    ∀ K : Nat, 2 * natCeil (abs x) ≤ K → ∀ j : Nat,
      expTerm (abs x) (K + j) ≤ expTerm (abs x) K * ((1 : R) / 2) ^ j := by
  intro K hK j
  induction j with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]; exact le_refl _
  | succ j ih =>
    have hstep : K + (j + 1) = (K + j) + 1 := by omega
    rw [hstep, expTerm_succ]
    have hratio : abs x / ofNat (K + j + 1) ≤ (1 : R) / 2 := by
      have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
      have hkj_pos : (0 : R) < ofNat (K + j + 1) := ofNat_pos (show 0 < K + j + 1 by omega)
      rw [div_le_iff hkj_pos]
      have h1 : abs x ≤ ofNat (natCeil (abs x)) := le_natCeil (abs x)
      have h2 : ofNat (2 * natCeil (abs x)) ≤ ofNat (K + j + 1) := ofNat_le.mpr (by omega)
      have h3 : (2 : R) * abs x ≤ ofNat (K + j + 1) := by
        calc (2 : R) * abs x ≤ (2 : R) * ofNat (natCeil (abs x)) :=
              mul_le_mul_of_nonneg_left h1 h2pos.1
          _ = ofNat (2 * natCeil (abs x)) := (ofNat_mul 2 _).symm
          _ ≤ ofNat (K + j + 1) := h2
      have h4 := mul_le_mul_of_nonneg_left h3 (inv_pos h2pos).1
      have hl : (2 : R).inv * (2 * abs x) = abs x := by
        rw [← mul_assoc, inv_mul_cancel h2pos.2.symm, one_mul]
      have hr : (2 : R).inv * ofNat (K + j + 1) = (1 : R) / 2 * ofNat (K + j + 1) := by
        show (2 : R).inv * ofNat (K + j + 1) = (1 * (2 : R).inv) * ofNat (K + j + 1)
        rw [one_mul]
      rwa [hl, hr] at h4
    have h1 := mul_le_mul_of_nonneg_left hratio (expTerm_nonneg (abs_nonneg x) (K + j))
    have h2 := mul_le_mul_of_nonneg_right ih (div_nonneg zero_lt_one.1 (ofNat_nonneg 2))
    rw [pow_succ, ← mul_assoc]
    exact le_trans h1 h2

theorem geom_half_sum_le (m : Nat) : natSum m (fun j => ((1 : R) / 2) ^ j) ≤ 2 := by
  have hexact : ∀ k : Nat, natSum k (fun j => ((1 : R) / 2) ^ j) = 2 - 2 * ((1 : R) / 2) ^ k := by
    intro k
    induction k with
    | zero => rw [natSum_zero, pow_zero, mul_one, sub_self]
    | succ k ih =>
      rw [natSum_succ, ih, pow_succ]
      have h2ne : (2 : R) ≠ 0 := (ofNat_pos (show 0 < 2 by omega)).2.symm
      have hhalf2 : (2 : R) * ((1 : R) / 2) = 1 := by
        show (2 : R) * (1 * (2 : R).inv) = 1
        rw [one_mul, mul_inv_cancel h2ne]
      have hsplit : 2 * (((1 : R) / 2) ^ k * ((1 : R) / 2)) = ((1 : R) / 2) ^ k := by
        rw [mul_comm (((1 : R) / 2) ^ k), ← mul_assoc, hhalf2, one_mul]
      rw [hsplit]
      have htwo : 2 * ((1 : R) / 2) ^ k = ((1 : R) / 2) ^ k + ((1 : R) / 2) ^ k := by
        have h2eq : (2 : R) = 1 + 1 := ofNat_add 1 1
        rw [h2eq, right_distrib, one_mul]
      rw [htwo, sub_eq_add_neg, neg_add, add_assoc, add_assoc, neg_add_cancel, add_zero, sub_eq_add_neg]
  rw [hexact m]
  have hnn : 0 ≤ 2 * ((1 : R) / 2) ^ m :=
    mul_nonneg (ofNat_nonneg 2) (pow_nonneg (div_nonneg zero_lt_one.1 (ofNat_nonneg 2)) m)
  have := add_le_add_left (neg_le_neg hnn) (2 : R)
  rwa [neg_zero, add_zero] at this

theorem exists_half_pow_lt {ε : R} (hε : 0 < ε) : ∃ N : Nat, ((1 : R) / 2) ^ N < ε := by
  obtain ⟨N, hN_pos, hN⟩ := exists_inv_nat_lt hε
  refine ⟨N, lt_of_le_of_lt ?_ hN⟩
  have hpow_ge : ∀ n : Nat, n ≤ 2 ^ n := by
    intro n; induction n with
    | zero => decide
    | succ n ih =>
      have : 2 ^ (n + 1) = 2 ^ n * 2 := rfl
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
      omega
  have h2pow : ∀ N : Nat, ((1 : R) / 2) ^ N * ofNat (2 ^ N) = 1 := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, one_mul]; rfl
    | succ k ih =>
      have h2eq : ofNat (2 ^ (k + 1)) = ofNat (2 ^ k) * 2 := ofNat_mul (2 ^ k) 2
      have h2ne : (2 : R) ≠ 0 := (ofNat_pos (show 0 < 2 by omega)).2.symm
      rw [pow_succ, h2eq]
      calc (((1 : R) / 2) ^ k * ((1 : R) / 2)) * (ofNat (2 ^ k) * 2)
          = (((1 : R) / 2) ^ k * ofNat (2 ^ k)) * (((1 : R) / 2) * 2) := by
            rw [mul_assoc, ← mul_assoc ((1 : R) / 2), mul_comm ((1 : R) / 2) (ofNat (2 ^ k)),
              mul_assoc (ofNat (2 ^ k)), ← mul_assoc]
        _ = 1 * 1 := by
            rw [ih]
            have hhalf2 : ((1 : R) / 2) * 2 = 1 := by
              show (1 * (2 : R).inv) * 2 = 1
              rw [one_mul, inv_mul_cancel h2ne]
            rw [hhalf2]
        _ = 1 := mul_one 1
  have h2pos : (0 : R) < ofNat (2 ^ N) := ofNat_pos (Nat.pow_pos (show 0 < 2 by omega))
  have hinv_eq : ((1 : R) / 2) ^ N = (ofNat (2 ^ N)).inv := by
    calc ((1 : R) / 2) ^ N = (((1 : R) / 2) ^ N * ofNat (2 ^ N)) * (ofNat (2 ^ N)).inv := by
          rw [mul_assoc, mul_inv_cancel h2pos.2.symm, mul_one]
      _ = (ofNat (2 ^ N)).inv := by rw [h2pow N, one_mul]
  rw [hinv_eq]
  exact inv_le_inv (ofNat_pos hN_pos) (ofNat_le.mpr (hpow_ge N))

/-- The exponential partial sums form a Cauchy sequence for every `x : R`. -/
theorem expPartialSum_isCauchy (x : R) : IsCauchyR (expPartialSum x) := by
  intro ε hε
  let K := 2 * natCeil (abs x)
  have hC_pos : 0 < 2 * expTerm (abs x) K + 1 :=
    lt_of_le_of_lt (mul_nonneg (ofNat_nonneg 2) (expTerm_nonneg (abs_nonneg x) K))
      (by have := add_lt_add_left zero_lt_one (2 * expTerm (abs x) K); rwa [add_zero] at this)
  obtain ⟨J, hJ⟩ := exists_half_pow_lt (div_pos hε hC_pos)
  refine ⟨K + J, fun m n hm hn => ?_⟩
  have hbound : ∀ a b : Nat, K + J ≤ a → a ≤ b → abs (expPartialSum x b - expPartialSum x a) < ε := by
    intro a b ha hab
    obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
    unfold expPartialSum
    have hsplit : natSum (a + d + 1) (expTerm x) - natSum (a + 1) (expTerm x) =
        natSum d (fun j => expTerm x (a + 1 + j)) := by
      have heq : a + d + 1 = (a + 1) + d := by omega
      rw [heq, natSum_add_split (a + 1) d (expTerm x)]
      rw [sub_eq_add_neg, add_comm (natSum (a + 1) _), add_assoc, add_neg_cancel, add_zero]
    rw [hsplit]
    have htri := abs_natSum_le d (fun j => expTerm x (a + 1 + j))
    have hterm : ∀ j < d, abs (expTerm x (a + 1 + j)) ≤
        (expTerm (abs x) K * ((1 : R) / 2) ^ J) * ((1 : R) / 2) ^ j := by
      intro j _
      rw [abs_expTerm]
      have hidx : a + 1 + j = K + ((a + 1 - K) + j) := by omega
      rw [hidx]
      have h1 := abs_expTerm_tail_bound x K (Nat.le_refl K) ((a + 1 - K) + j)
      have h2 : ((1 : R) / 2) ^ ((a + 1 - K) + j) ≤ ((1 : R) / 2) ^ J * ((1 : R) / 2) ^ j := by
        rw [pow_add]
        have hle_exp : J ≤ a + 1 - K := by omega
        have hpow_mono : ∀ u v : Nat, u ≤ v → ((1 : R) / 2) ^ v ≤ ((1 : R) / 2) ^ u := by
          intro u v huv
          obtain ⟨r, rfl⟩ : ∃ r, v = u + r := ⟨v - u, by omega⟩
          rw [pow_add]
          have hr1 : ∀ r : Nat, ((1 : R) / 2) ^ r ≤ 1 := by
            intro r'
            induction r' with
            | zero => exact le_refl 1
            | succ r' ihr =>
              rw [pow_succ]
              have h2p : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
              have hhalf1 : (1 : R) / 2 ≤ 1 := by
                rw [div_le_iff h2p, one_mul]
                exact ofNat_le.mpr (show 1 ≤ 2 by omega)
              exact le_trans (mul_le_mul_of_nonneg_right ihr (div_nonneg zero_lt_one.1 (ofNat_nonneg 2)))
                (by rwa [one_mul])
          have := mul_le_mul_of_nonneg_left (hr1 r) (pow_nonneg (div_nonneg zero_lt_one.1 (ofNat_nonneg 2)) u)
          rwa [mul_one] at this
        exact mul_le_mul_of_nonneg_right (hpow_mono J (a + 1 - K) hle_exp)
          (pow_nonneg (div_nonneg zero_lt_one.1 (ofNat_nonneg 2)) j)
      exact le_trans h1 (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (expTerm_nonneg (abs_nonneg x) K))
    have hsum1 := le_trans htri (natSum_le d hterm)
    rw [natSum_mul_left] at hsum1
    have hsum2 := mul_le_mul_of_nonneg_left (geom_half_sum_le d)
      (mul_nonneg (expTerm_nonneg (abs_nonneg x) K) (pow_nonneg (div_nonneg zero_lt_one.1 (ofNat_nonneg 2)) J))
    have hsum3 : (expTerm (abs x) K * ((1 : R) / 2) ^ J) * 2 ≤ (2 * expTerm (abs x) K + 1) * ((1 : R) / 2) ^ J := by
      have heq : (expTerm (abs x) K * ((1 : R) / 2) ^ J) * 2 = (2 * expTerm (abs x) K) * ((1 : R) / 2) ^ J := by
        rw [mul_comm, ← mul_assoc]
      rw [heq]
      exact mul_le_mul_of_nonneg_right
        (by have := add_le_add_left zero_lt_one.1 (2 * expTerm (abs x) K); rwa [add_zero] at this)
        (pow_nonneg (div_nonneg zero_lt_one.1 (ofNat_nonneg 2)) J)
    have hlt := mul_lt_mul_of_pos_left hJ hC_pos
    have hcancel : (2 * expTerm (abs x) K + 1) * (ε / (2 * expTerm (abs x) K + 1)) = ε := by
      rw [mul_comm, mul_div_cancel hC_pos.2.symm]
    rw [hcancel] at hlt
    exact lt_of_le_of_lt (le_trans (le_trans hsum1 hsum2) hsum3) hlt
  by_cases hnm : n ≤ m
  · exact hbound n m hn hnm
  · rw [abs_sub_comm]; exact hbound m n hm (by omega)

/-- The exponential function `exp : R → R`, defined as the limit of its Taylor series. -/
noncomputable def exp (x : R) : R :=
  Classical.choose (exists_limit (expPartialSum_isCauchy x))

theorem expPartialSum_tendsTo (x : R) : TendsTo (expPartialSum x) (exp x) :=
  Classical.choose_spec (exists_limit (expPartialSum_isCauchy x))

theorem exp_zero : exp 0 = 1 := by
  have h1 : ∀ n : Nat, expPartialSum 0 n = 1 := by
    intro n
    induction n with
    | zero =>
      unfold expPartialSum; rw [natSum_succ, natSum_zero, zero_add, expTerm_zero]
    | succ n ih =>
      unfold expPartialSum at ih ⊢
      rw [natSum_succ, ih, expTerm_succ]
      show 1 + expTerm 0 n * (0 * (ofNat (n + 1)).inv) = 1
      rw [zero_mul, mul_zero, add_zero]
  have ht : TendsTo (expPartialSum 0) 1 := by
    have : expPartialSum 0 = fun _ => 1 := funext h1
    rw [this]; exact tendsTo_const 1
  exact tendsTo_unique (expPartialSum_tendsTo 0) ht

/-- Binomial identity for `expTerm`: `(x + y)^k / k! = ∑_{j=0}^k (x^j / j!) * (y^{k-j} / (k-j)!)`. -/
theorem expTerm_add (x y : R) :
    ∀ k : Nat, expTerm (x + y) k = natSum (k + 1) (fun j => expTerm x j * expTerm y (k - j)) := by
  intro k
  induction k with
  | zero =>
    rw [natSum_succ, natSum_zero, zero_add, Nat.sub_zero, expTerm_zero, expTerm_zero, expTerm_zero, mul_one]
  | succ k ih =>
    -- Prove `(k + 1) * expTerm (x + y) (k + 1) = (k + 1) * ∑_{j=0}^{k+1} expTerm x j * expTerm y (k + 1 - j)`
    have hk1_pos : (0 : R) < ofNat (k + 1) := ofNat_pos (show 0 < k + 1 by omega)
    have hk1_ne : ofNat (k + 1) ≠ 0 := hk1_pos.2.symm
    have hmul_eq : ofNat (k + 1) * expTerm (x + y) (k + 1) =
        ofNat (k + 1) * natSum (k + 2) (fun j => expTerm x j * expTerm y (k + 1 - j)) := by
      -- LHS = (x + y) * expTerm (x + y) k
      have hlhs : ofNat (k + 1) * expTerm (x + y) (k + 1) = (x + y) * expTerm (x + y) k := by
        rw [expTerm_succ]
        show ofNat (k + 1) * (expTerm (x + y) k * ((x + y) * (ofNat (k + 1)).inv)) = (x + y) * expTerm (x + y) k
        rw [mul_comm (expTerm (x + y) k), ← mul_assoc, mul_comm (ofNat (k + 1)), mul_assoc (x + y),
          mul_assoc (x + y), inv_mul_cancel hk1_ne, one_mul]
      rw [hlhs, ih, right_distrib]
      rw [← natSum_mul_left (k + 2)]
      have hsplit_rhs : natSum (k + 2) (fun j => ofNat (k + 1) * (expTerm x j * expTerm y (k + 1 - j))) =
          natSum (k + 2) (fun j => ofNat j * (expTerm x j * expTerm y (k + 1 - j))) +
          natSum (k + 2) (fun j => ofNat (k + 1 - j) * (expTerm x j * expTerm y (k + 1 - j))) := by
        rw [← natSum_add]
        apply natSum_congr
        intro j hj
        have hsum : j + (k + 1 - j) = k + 1 := by omega
        rw [← right_distrib, ← ofNat_add, hsum]
      rw [hsplit_rhs]
      -- First sum: j=0 vanishes, remaining j = r + 1 gives `x * expTerm x r * expTerm y (k - r)`
      have hsum1 : natSum (k + 2) (fun j => ofNat j * (expTerm x j * expTerm y (k + 1 - j))) =
          x * natSum (k + 1) (fun r => expTerm x r * expTerm y (k - r)) := by
        rw [natSum_succ_shift (k + 1)]
        have hz0 : ofNat 0 * (expTerm x 0 * expTerm y (k + 1 - 0)) = 0 := zero_mul _
        rw [hz0, zero_add, ← natSum_mul_left]
        apply natSum_congr
        intro r hr
        have hsub : k + 1 - (r + 1) = k - r := by omega
        rw [hsub, expTerm_succ]
        have hr1 : ofNat (r + 1) ≠ 0 := (ofNat_pos (show 0 < r + 1 by omega)).2.symm
        have hstep : ofNat (r + 1) * (expTerm x r * (x / ofNat (r + 1))) = x * expTerm x r := by
          show ofNat (r + 1) * (expTerm x r * (x * (ofNat (r + 1)).inv)) = x * expTerm x r
          rw [mul_comm (expTerm x r), ← mul_assoc, mul_comm (ofNat (r + 1)), mul_assoc x,
            mul_assoc x, inv_mul_cancel hr1, one_mul]
        rw [← mul_assoc, hstep, mul_assoc]
      -- Second sum: j = k + 1 vanishes, remaining j ≤ k gives `y * expTerm x j * expTerm y (k - j)`
      have hsum2 : natSum (k + 2) (fun j => ofNat (k + 1 - j) * (expTerm x j * expTerm y (k + 1 - j))) =
          y * natSum (k + 1) (fun j => expTerm x j * expTerm y (k - j)) := by
        rw [natSum_succ, Nat.sub_self]
        have hz0 : ofNat 0 * (expTerm x (k + 1) * expTerm y 0) = 0 := zero_mul _
        rw [hz0, add_zero, ← natSum_mul_left]
        apply natSum_congr
        intro j hj
        have hsub : k + 1 - j = (k - j) + 1 := by omega
        rw [hsub, expTerm_succ]
        have hm1 : ofNat ((k - j) + 1) ≠ 0 := (ofNat_pos (show 0 < (k - j) + 1 by omega)).2.symm
        have hstep : ofNat ((k - j) + 1) * (expTerm y (k - j) * (y / ofNat ((k - j) + 1))) = y * expTerm y (k - j) := by
          show ofNat ((k - j) + 1) * (expTerm y (k - j) * (y * (ofNat ((k - j) + 1)).inv)) = y * expTerm y (k - j)
          rw [mul_comm (expTerm y (k - j)), ← mul_assoc, mul_comm (ofNat ((k - j) + 1)), mul_assoc y,
            mul_assoc y, inv_mul_cancel hm1, one_mul]
        calc ofNat (k - j + 1) * (expTerm x j * (expTerm y (k - j) * (y / ofNat (k - j + 1))))
            = expTerm x j * (ofNat (k - j + 1) * (expTerm y (k - j) * (y / ofNat (k - j + 1)))) := by
              rw [← mul_assoc, mul_comm (ofNat (k - j + 1)) (expTerm x j), mul_assoc]
          _ = expTerm x j * (y * expTerm y (k - j)) := by rw [hstep]
          _ = y * (expTerm x j * expTerm y (k - j)) := by
              rw [← mul_assoc, mul_comm (expTerm x j) y, mul_assoc]
      rw [hsum1, hsum2]
    calc expTerm (x + y) (k + 1)
        = (ofNat (k + 1)).inv * (ofNat (k + 1) * expTerm (x + y) (k + 1)) := by
          rw [← mul_assoc, inv_mul_cancel hk1_ne, one_mul]
      _ = (ofNat (k + 1)).inv * (ofNat (k + 1) * natSum (k + 2) (fun j => expTerm x j * expTerm y (k + 1 - j))) := by
          rw [hmul_eq]
      _ = natSum (k + 2) (fun j => expTerm x j * expTerm y (k + 1 - j)) := by
          rw [← mul_assoc, inv_mul_cancel hk1_ne, one_mul]

/-- Product of two limits equals the limit of products. -/
theorem tendsTo_mul {f g : Nat → R} {L₁ L₂ : R} (hf : TendsTo f L₁) (hg : TendsTo g L₂) :
    TendsTo (fun n => f n * g n) (L₁ * L₂) := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hg 1 zero_lt_one
  have hB_pos : 0 < abs L₂ + 1 :=
    lt_of_le_of_lt (abs_nonneg L₂) (by have := add_lt_add_left zero_lt_one (abs L₂); rwa [add_zero] at this)
  have hA_pos : 0 < abs L₁ + 1 :=
    lt_of_le_of_lt (abs_nonneg L₁) (by have := add_lt_add_left zero_lt_one (abs L₁); rwa [add_zero] at this)
  have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
  obtain ⟨N₁, hN₁⟩ := hf ((ε / 2) / (abs L₂ + 1)) (div_pos (div_pos hε h2pos) hB_pos)
  obtain ⟨N₂, hN₂⟩ := hg ((ε / 2) / (abs L₁ + 1)) (div_pos (div_pos hε h2pos) hA_pos)
  refine ⟨max N₀ (max N₁ N₂), fun n hn => ?_⟩
  have hn0 := hN₀ n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hn1 := hN₁ n (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn)
  have hn2 := hN₂ n (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn)
  have hgn : abs (g n) ≤ abs L₂ + 1 := by
    have hsp : g n = (g n - L₂) + L₂ := by rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
    have h1 := abs_add (g n - L₂) L₂
    rw [← hsp] at h1
    rw [add_comm (abs L₂) 1]
    exact le_trans h1 (add_le_add_right hn0.1 _)
  have hsp : f n * g n - L₁ * L₂ = (f n - L₁) * g n + L₁ * (g n - L₂) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, right_distrib, left_distrib, neg_mul, mul_neg,
      add_assoc, ← add_assoc (-(L₁ * g n)), neg_add_cancel, zero_add]
  rw [hsp]
  have t1 : abs ((f n - L₁) * g n) < ε / 2 := by
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_left hgn (abs_nonneg (f n - L₁))
    have h2 := mul_lt_mul_of_pos_right hn1 hB_pos
    rw [mul_div_cancel hB_pos.2.symm] at h2
    exact lt_of_le_of_lt h1 h2
  have t2 : abs (L₁ * (g n - L₂)) < ε / 2 := by
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_right
      (show abs L₁ ≤ abs L₁ + 1 by have := add_le_add_left zero_lt_one.1 (abs L₁); rwa [add_zero] at this)
      (abs_nonneg (g n - L₂))
    have h2 := mul_lt_mul_of_pos_left hn2 hA_pos
    have hcancel : (abs L₁ + 1) * (ε / 2 / (abs L₁ + 1)) = ε / 2 := by
      rw [mul_comm, mul_div_cancel hA_pos.2.symm]
    rw [hcancel] at h2
    exact lt_of_le_of_lt h1 h2
  have hsum : abs ((f n - L₁) * g n) + abs (L₁ * (g n - L₂)) < ε / 2 + ε / 2 :=
    lt_trans (add_lt_add_right t1 _) (add_lt_add_left t2 _)
  rw [half_add_half] at hsum
  exact lt_of_le_of_lt (abs_add _ _) hsum

/-- Addition formula for `exp`: `exp (x + y) = exp x * exp y`. -/
theorem exp_add (x y : R) : exp (x + y) = exp x * exp y := by
  -- Compare `expPartialSum x n * expPartialSum y n` and `expPartialSum (x + y) n`.
  -- Their difference has absolute value ≤ `expPartialSum (|x| + |y|) (2n) - expPartialSum (|x| + |y|) n → 0`.
  have hdiff_bound : ∀ n : Nat,
      abs (expPartialSum x n * expPartialSum y n - expPartialSum (x + y) n) ≤
      expPartialSum (abs x + abs y) (2 * n) - expPartialSum (abs x + abs y) n := by
    intro n
    -- Rewrite `expPartialSum x n * expPartialSum y n` as a double sum over `i, j ≤ n`
    -- Split into `i + j ≤ n` (which equals `expPartialSum (x + y) n`) and `i + j > n`.
    have hprod_eq : expPartialSum x n * expPartialSum y n =
        natSum (n + 1) (fun i => natSum (n + 1) (fun j => expTerm x i * expTerm y j)) := by
      unfold expPartialSum
      have hr : ∀ m : Nat, natSum m (expTerm x) * natSum (n + 1) (expTerm y) =
          natSum m (fun i => natSum (n + 1) (fun j => expTerm x i * expTerm y j)) := by
        intro m
        induction m with
        | zero => simp [natSum, zero_mul]
        | succ m ih =>
          rw [natSum_succ m (expTerm x), right_distrib, ih, natSum_succ m]
          congr 1; exact (natSum_mul_left (n + 1) (expTerm x m) (expTerm y)).symm
      exact hr (n + 1)
    have hdiag_eq : expPartialSum (x + y) n =
        natSum (n + 1) (fun i => natSum (n + 1 - i) (fun j => expTerm x i * expTerm y j)) := by
      -- Prove by induction on `n` that `∑_{k=0}^n ∑_{i=0}^k a i * b (k - i) = ∑_{i=0}^n ∑_{j=0}^{n-i} a i * b j`.
      unfold expPartialSum
      have hgen : ∀ m : Nat, natSum (m + 1) (fun k => expTerm (x + y) k) =
          natSum (m + 1) (fun i => natSum (m + 1 - i) (fun j => expTerm x i * expTerm y j)) := by
        intro m
        induction m with
        | zero =>
          simp [natSum, zero_add, expTerm_zero, mul_one]
        | succ m ihm =>
          rw [natSum_succ, ihm, expTerm_add]
          rw [natSum_succ (m + 1) (fun i => natSum (m + 2 - i) (fun j => expTerm x i * expTerm y j))]
          have hlast : m + 2 - (m + 1) = 1 := by omega
          rw [hlast, natSum_succ 0, natSum_zero, zero_add]
          rw [natSum_succ (m + 1) (fun j => expTerm x j * expTerm y (m + 1 - j)), Nat.sub_self]
          rw [← add_assoc]
          congr 1
          rw [← natSum_add]
          apply natSum_congr
          intro i hi
          have hsub : m + 2 - i = (m + 1 - i) + 1 := by omega
          rw [hsub, natSum_succ]
      exact hgen n
    have hsub_eq : expPartialSum x n * expPartialSum y n - expPartialSum (x + y) n =
        natSum (n + 1) (fun i => natSum i (fun j => expTerm x i * expTerm y ((n + 1 - i) + j))) := by
      rw [hprod_eq, hdiag_eq]
      have hsub_sum : ∀ m : Nat, ∀ f g : Nat → R,
          natSum m f - natSum m g = natSum m (fun i => f i - g i) := by
        intro m f g
        induction m with
        | zero => simp [natSum, sub_self]
        | succ m ih =>
          rw [natSum_succ, natSum_succ, natSum_succ, ← ih]
          rw [sub_eq_add_neg, neg_add, sub_eq_add_neg, sub_eq_add_neg]
          rw [add_assoc, ← add_assoc (f m), add_comm (f m) (-natSum m g), add_assoc (-natSum m g), ← add_assoc]
      rw [hsub_sum]
      apply natSum_congr
      intro i hi
      have hadd : n + 1 = (n + 1 - i) + i := by omega
      have hsp := natSum_add_split (n + 1 - i) i (fun j => expTerm x i * expTerm y j)
      rw [← hadd] at hsp
      rw [hsp, sub_eq_add_neg, add_comm (natSum (n + 1 - i) _), add_assoc, add_neg_cancel, add_zero]
    -- Apply triangle inequality term-by-term and compare with `expPartialSum (|x| + |y|) (2n) - expPartialSum (|x| + |y|) n`
    rw [hsub_eq]
    have htri1 := abs_natSum_le (n + 1) (fun i => natSum i (fun j => expTerm x i * expTerm y ((n + 1 - i) + j)))
    have htri2 : natSum (n + 1) (fun i => abs (natSum i (fun j => expTerm x i * expTerm y ((n + 1 - i) + j)))) ≤
        natSum (n + 1) (fun i => natSum i (fun j => expTerm (abs x) i * expTerm (abs y) ((n + 1 - i) + j))) := by
      apply natSum_le
      intro i _
      refine le_trans (abs_natSum_le i _) (natSum_le i fun j _ => ?_)
      rw [abs_mul, abs_expTerm, abs_expTerm]; exact le_refl _
    -- Now the RHS equals `expPartialSum (abs x) n * expPartialSum (abs y) n - expPartialSum (abs x + abs y) n`!
    have hpos_eq : natSum (n + 1) (fun i => natSum i (fun j => expTerm (abs x) i * expTerm (abs y) ((n + 1 - i) + j))) =
        expPartialSum (abs x) n * expPartialSum (abs y) n - expPartialSum (abs x + abs y) n := by
      have hprod_abs : expPartialSum (abs x) n * expPartialSum (abs y) n =
          natSum (n + 1) (fun i => natSum (n + 1) (fun j => expTerm (abs x) i * expTerm (abs y) j)) := by
        unfold expPartialSum
        have hr : ∀ m : Nat, natSum m (expTerm (abs x)) * natSum (n + 1) (expTerm (abs y)) =
            natSum m (fun i => natSum (n + 1) (fun j => expTerm (abs x) i * expTerm (abs y) j)) := by
          intro m; induction m with
          | zero => simp [natSum, zero_mul]
          | succ m ih =>
            rw [natSum_succ m (expTerm (abs x)), right_distrib, ih, natSum_succ m]
            congr 1; exact (natSum_mul_left (n + 1) (expTerm (abs x) m) (expTerm (abs y))).symm
        exact hr (n + 1)
      have hdiag_abs : expPartialSum (abs x + abs y) n =
          natSum (n + 1) (fun i => natSum (n + 1 - i) (fun j => expTerm (abs x) i * expTerm (abs y) j)) := by
        unfold expPartialSum
        have hgen : ∀ m : Nat, natSum (m + 1) (fun k => expTerm (abs x + abs y) k) =
            natSum (m + 1) (fun i => natSum (m + 1 - i) (fun j => expTerm (abs x) i * expTerm (abs y) j)) := by
          intro m; induction m with
          | zero => simp [natSum, zero_add, expTerm_zero, mul_one]
          | succ m ihm =>
            rw [natSum_succ, ihm, expTerm_add]
            rw [natSum_succ (m + 1) (fun i => natSum (m + 2 - i) (fun j => expTerm (abs x) i * expTerm (abs y) j))]
            have hlast : m + 2 - (m + 1) = 1 := by omega
            rw [hlast, natSum_succ 0, natSum_zero, zero_add]
            rw [natSum_succ (m + 1) (fun j => expTerm (abs x) j * expTerm (abs y) (m + 1 - j)), Nat.sub_self]
            rw [← add_assoc]; congr 1; rw [← natSum_add]
            apply natSum_congr; intro i hi
            have hsub : m + 2 - i = (m + 1 - i) + 1 := by omega
            rw [hsub, natSum_succ]
        exact hgen n
      rw [hprod_abs, hdiag_abs]
      have hsub_sum : ∀ m : Nat, ∀ f g : Nat → R,
          natSum m f - natSum m g = natSum m (fun i => f i - g i) := by
        intro m f g; induction m with
        | zero => simp [natSum, sub_self]
        | succ m ih =>
          rw [natSum_succ, natSum_succ, natSum_succ, ← ih]
          rw [sub_eq_add_neg, neg_add, sub_eq_add_neg, sub_eq_add_neg]
          rw [add_assoc, ← add_assoc (f m), add_comm (f m) (-natSum m g), add_assoc (-natSum m g), ← add_assoc]
      rw [hsub_sum]
      symm
      apply natSum_congr
      intro i hi
      have hadd : n + 1 = (n + 1 - i) + i := by omega
      have hsp := natSum_add_split (n + 1 - i) i (fun j => expTerm (abs x) i * expTerm (abs y) j)
      rw [← hadd] at hsp
      rw [hsp, sub_eq_add_neg, add_comm (natSum (n + 1 - i) _), add_assoc, add_neg_cancel, add_zero]
    -- Finally, `expPartialSum |x| n * expPartialSum |y| n ≤ expPartialSum (|x| + |y|) (2n)`!
    have hprod_le : expPartialSum (abs x) n * expPartialSum (abs y) n ≤ expPartialSum (abs x + abs y) (2 * n) := by
      have hprod_abs : expPartialSum (abs x) n * expPartialSum (abs y) n =
          natSum (n + 1) (fun i => natSum (n + 1) (fun j => expTerm (abs x) i * expTerm (abs y) j)) := by
        unfold expPartialSum
        have hr : ∀ m : Nat, natSum m (expTerm (abs x)) * natSum (n + 1) (expTerm (abs y)) =
            natSum m (fun i => natSum (n + 1) (fun j => expTerm (abs x) i * expTerm (abs y) j)) := by
          intro m; induction m with
          | zero => simp [natSum, zero_mul]
          | succ m ih =>
            rw [natSum_succ m (expTerm (abs x)), right_distrib, ih, natSum_succ m]
            congr 1; exact (natSum_mul_left (n + 1) (expTerm (abs x) m) (expTerm (abs y))).symm
        exact hr (n + 1)
      have hdiag2n : expPartialSum (abs x + abs y) (2 * n) =
          natSum (2 * n + 1) (fun i => natSum (2 * n + 1 - i) (fun j => expTerm (abs x) i * expTerm (abs y) j)) := by
        unfold expPartialSum
        have hgen : ∀ m : Nat, natSum (m + 1) (fun k => expTerm (abs x + abs y) k) =
            natSum (m + 1) (fun i => natSum (m + 1 - i) (fun j => expTerm (abs x) i * expTerm (abs y) j)) := by
          intro m; induction m with
          | zero => simp [natSum, zero_add, expTerm_zero, mul_one]
          | succ m ihm =>
            rw [natSum_succ, ihm, expTerm_add]
            rw [natSum_succ (m + 1) (fun i => natSum (m + 2 - i) (fun j => expTerm (abs x) i * expTerm (abs y) j))]
            have hlast : m + 2 - (m + 1) = 1 := by omega
            rw [hlast, natSum_succ 0, natSum_zero, zero_add]
            rw [natSum_succ (m + 1) (fun j => expTerm (abs x) j * expTerm (abs y) (m + 1 - j)), Nat.sub_self]
            rw [← add_assoc]; congr 1; rw [← natSum_add]
            apply natSum_congr; intro i hi
            have hsub : m + 2 - i = (m + 1 - i) + 1 := by omega
            rw [hsub, natSum_succ]
        exact hgen (2 * n)
      rw [hprod_abs, hdiag2n]
      have hsplit_out : 2 * n + 1 = (n + 1) + n := by omega
      rw [hsplit_out, natSum_add_split (n + 1) n]
      have hnn_tail : 0 ≤ natSum n (fun j => natSum ((n + 1) + n - (n + 1 + j))
          (fun k => expTerm (abs x) (n + 1 + j) * expTerm (abs y) k)) :=
        natSum_nonneg n fun j _ => natSum_nonneg _ fun k _ =>
          mul_nonneg (expTerm_nonneg (abs_nonneg x) _) (expTerm_nonneg (abs_nonneg y) _)
      have hinner : natSum (n + 1) (fun i => natSum (n + 1) (fun j => expTerm (abs x) i * expTerm (abs y) j)) ≤
          natSum (n + 1) (fun i => natSum ((n + 1) + n - i) (fun j => expTerm (abs x) i * expTerm (abs y) j)) := by
        apply natSum_le
        intro i hi
        have hle_j : n + 1 ≤ (n + 1) + n - i := by omega
        have hsp_j : (n + 1) + n - i = (n + 1) + ((n + 1) + n - i - (n + 1)) := by omega
        rw [hsp_j, natSum_add_split (n + 1)]
        have hnn_j : 0 ≤ natSum ((n + 1) + n - i - (n + 1)) (fun k => expTerm (abs x) i * expTerm (abs y) (n + 1 + k)) :=
          natSum_nonneg _ fun k _ => mul_nonneg (expTerm_nonneg (abs_nonneg x) _) (expTerm_nonneg (abs_nonneg y) _)
        have hstep := add_le_add_left hnn_j (natSum (n + 1) (fun j => expTerm (abs x) i * expTerm (abs y) j))
        rw [add_zero] at hstep
        exact hstep
      exact le_trans hinner (by
        have hstep := add_le_add_left hnn_tail (natSum (n + 1) (fun i => natSum ((n + 1) + n - i) (fun j => expTerm (abs x) i * expTerm (abs y) j)))
        rw [add_zero] at hstep
        exact hstep)
    exact le_trans (le_trans htri1 htri2) (by
      rw [hpos_eq]
      exact add_le_add_right hprod_le (-expPartialSum (abs x + abs y) n))
  -- Now take limits as `n → ∞`: both `expPartialSum x n * expPartialSum y n` and `expPartialSum (x + y) n` converge.
  have ht_prod : TendsTo (fun n => expPartialSum x n * expPartialSum y n) (exp x * exp y) :=
    tendsTo_mul (expPartialSum_tendsTo x) (expPartialSum_tendsTo y)
  have ht_sum : TendsTo (fun n => expPartialSum (x + y) n) (exp (x + y)) :=
    expPartialSum_tendsTo (x + y)
  -- Show `TendsTo (fun n => expPartialSum (x + y) n) (exp x * exp y)`
  have ht_eq : TendsTo (fun n => expPartialSum (x + y) n) (exp x * exp y) := by
    intro ε hε
    have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
    obtain ⟨N₁, hN₁⟩ := ht_prod (ε / 2) (div_pos hε h2pos)
    obtain ⟨N₂, hN₂⟩ := expPartialSum_isCauchy (abs x + abs y) (ε / 2) (div_pos hε h2pos)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have e1 := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have e2 := hN₂ (2 * n) n (by omega) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have htail_nn : 0 ≤ expPartialSum (abs x + abs y) (2 * n) - expPartialSum (abs x + abs y) n := by
      unfold expPartialSum
      have hsp : 2 * n + 1 = (n + 1) + n := by omega
      rw [hsp, natSum_add_split (n + 1) n, sub_eq_add_neg, add_comm (natSum (n + 1) _), add_assoc, add_neg_cancel, add_zero]
      exact natSum_nonneg n fun j _ => expTerm_nonneg (add_le_add (abs_nonneg x) (abs_nonneg y) |> fun h => by rwa [add_zero] at h) _
    rw [abs_of_nonneg htail_nn] at e2
    have hdiff := lt_of_le_of_lt (hdiff_bound n) e2
    have hsp : expPartialSum (x + y) n - exp x * exp y =
        (expPartialSum (x + y) n - expPartialSum x n * expPartialSum y n) +
        (expPartialSum x n * expPartialSum y n - exp x * exp y) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-(expPartialSum x n * expPartialSum y n)),
        neg_add_cancel, zero_add]
    rw [hsp]
    have htri := abs_add (expPartialSum (x + y) n - expPartialSum x n * expPartialSum y n)
      (expPartialSum x n * expPartialSum y n - exp x * exp y)
    rw [abs_sub_comm (expPartialSum (x + y) n)] at htri
    have hsum : abs (expPartialSum x n * expPartialSum y n - expPartialSum (x + y) n) +
        abs (expPartialSum x n * expPartialSum y n - exp x * exp y) < ε / 2 + ε / 2 :=
      lt_trans (add_lt_add_right hdiff _) (add_lt_add_left e1 _)
    rw [half_add_half] at hsum
    exact lt_of_le_of_lt htri hsum
  exact tendsTo_unique ht_sum ht_eq

theorem exp_pos (x : R) : 0 < exp x := by
  have hsq : exp x = exp (x / 2) * exp (x / 2) := by
    rw [← exp_add, half_add_half]
  have hnn : 0 ≤ exp x := by
    rw [hsq]
    rcases le_total 0 (exp (x / 2)) with h | h
    · exact mul_nonneg h h
    · have hn : 0 ≤ -exp (x / 2) := by have := neg_le_neg h; rwa [neg_zero] at this
      have := mul_nonneg hn hn
      rwa [neg_mul, mul_neg, neg_neg] at this
  refine ⟨hnn, fun h0 => ?_⟩
  have h1 : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [← h0, zero_mul] at h1
  exact zero_ne_one h1

theorem exp_neg (x : R) : exp (-x) = (exp x).inv := by
  have h1 : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  calc exp (-x) = (exp x).inv * (exp x * exp (-x)) := by
        rw [← mul_assoc, inv_mul_cancel (exp_pos x).2.symm, one_mul]
    _ = (exp x).inv := by rw [h1, mul_one]

/-- `1 + x ≤ exp x` for all `x : R`. -/
theorem add_one_le_exp (x : R) : 1 + x ≤ exp x := by
  by_cases hx0 : 0 ≤ x
  · -- For `x ≥ 0`, every partial sum `n ≥ 1` satisfies `1 + x ≤ expPartialSum x n`
    apply tendsTo_le (tendsTo_const (1 + x)) (expPartialSum_tendsTo x)
    refine ⟨1, fun n hn => ?_⟩
    obtain ⟨d, rfl⟩ : ∃ d, n = 1 + d := ⟨n - 1, by omega⟩
    unfold expPartialSum
    have hsp : 1 + d + 1 = 2 + d := by omega
    rw [hsp, natSum_add_split 2 d]
    have h2 : natSum 2 (expTerm x) = 1 + x := by
      rw [natSum_succ, natSum_succ, natSum_zero, zero_add, expTerm_zero, expTerm_succ, expTerm_zero, one_mul]
      show 1 + x * (1 : R).inv = 1 + x
      have h1inv : (1 : R).inv = 1 := by
        calc (1 : R).inv = 1 * (1 : R).inv := (one_mul _).symm
          _ = 1 := mul_inv_cancel zero_ne_one.symm
      rw [h1inv, mul_one]
    rw [h2]
    have hnn := natSum_nonneg d fun j _ => expTerm_nonneg hx0 (2 + j)
    have := add_le_add_left hnn (1 + x); rwa [add_zero] at this
  · by_cases hx1 : x ≤ -1
    · -- For `x ≤ -1`, `1 + x ≤ 0 ≤ exp x`
      have hle0 : 1 + x ≤ 0 := by
        have := add_le_add_left hx1 1; rwa [add_neg_cancel] at this
      exact le_trans hle0 (exp_pos x).1
    · -- For `-1 < x < 0`, pair `(2k, 2k+1)` in `expPartialSum x (2m + 1) ≥ 1 + x`
      have hx_gt : -1 < x := not_le.mp hx1
      have hsub : TendsTo (fun m => expPartialSum x (2 * m + 1)) (exp x) := by
        intro ε hε
        obtain ⟨N, hN⟩ := expPartialSum_tendsTo x ε hε
        exact ⟨N, fun m hm => hN (2 * m + 1) (by omega)⟩
      apply tendsTo_le (tendsTo_const (1 + x)) hsub
      refine ⟨0, fun m _ => ?_⟩
      induction m with
      | zero =>
        unfold expPartialSum
        show 1 + x ≤ natSum 2 (expTerm x)
        rw [natSum_succ, natSum_succ, natSum_zero, zero_add, expTerm_zero, expTerm_succ, expTerm_zero, one_mul]
        have h1inv : (1 : R).inv = 1 := by
          calc (1 : R).inv = 1 * (1 : R).inv := (one_mul _).symm
            _ = 1 := mul_inv_cancel zero_ne_one.symm
        show 1 + x ≤ 1 + x * (1 : R).inv
        rw [h1inv, mul_one]; exact le_refl _
      | succ m ih =>
        unfold expPartialSum at ih ⊢
        have hstep : 2 * (m + 1) + 1 + 1 = (2 * m + 1 + 1) + 2 := by omega
        rw [hstep, natSum_succ, natSum_succ, add_assoc]
        have hpair : 0 ≤ expTerm x (2 * m + 2) + expTerm x (2 * m + 3) := by
          have heq : 2 * m + 3 = (2 * m + 2) + 1 := by omega
          rw [heq, expTerm_succ x (2 * m + 2)]
          have hfact : expTerm x (2 * m + 2) + expTerm x (2 * m + 2) * (x / ofNat (2 * m + 2 + 1)) =
              expTerm x (2 * m + 2) * (1 + x / ofNat (2 * m + 2 + 1)) := by
            rw [left_distrib, mul_one]
          rw [hfact]
          have heven_nn : 0 ≤ expTerm x (2 * m + 2) := by
            unfold expTerm
            have hpow_even : ∀ k : Nat, 0 ≤ x ^ (2 * k) := by
              intro k; induction k with
              | zero => exact zero_lt_one.1
              | succ k ihk =>
                have : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
                rw [this, pow_succ, pow_succ, mul_assoc]
                have hsq : 0 ≤ x * x := by
                  rcases le_total 0 x with h | h
                  · exact mul_nonneg h h
                  · have hn : 0 ≤ -x := by have := neg_le_neg h; rwa [neg_zero] at this
                    have := mul_nonneg hn hn; rwa [neg_mul, mul_neg, neg_neg] at this
                exact mul_nonneg ihk hsq
            exact div_nonneg (hpow_even (m + 1)) (ofNat_fact_pos _).1
          have hbr_nn : 0 ≤ 1 + x / ofNat (2 * m + 2 + 1) := by
            have hden : (0 : R) < ofNat (2 * m + 2 + 1) := ofNat_pos (show 0 < 2 * m + 2 + 1 by omega)
            have h1 : -ofNat (2 * m + 2 + 1) ≤ x := by
              have hge1 : (1 : R) ≤ ofNat (2 * m + 2 + 1) := ofNat_le.mpr (show 1 ≤ 2 * m + 2 + 1 by omega)
              exact le_trans (neg_le_neg hge1) hx_gt.1
            have h2 := div_le_div_of_nonneg_right h1 hden.1
            have hl : -ofNat (2 * m + 2 + 1) / ofNat (2 * m + 2 + 1) = -1 := by
              show (-ofNat (2 * m + 2 + 1)) * (ofNat (2 * m + 2 + 1)).inv = -1
              rw [neg_mul, mul_inv_cancel hden.2.symm]
            rw [hl] at h2
            have := add_le_add_left h2 1; rwa [add_neg_cancel] at this
          exact mul_nonneg heven_nn hbr_nn
        have hpair_pos : 0 ≤ expTerm x (2 * m + 1 + 1) + expTerm x (2 * m + 1 + 1 + 1) := hpair
        have hadd := add_le_add_left hpair_pos (natSum (2 * m + 1 + 1) (expTerm x))
        rw [add_zero] at hadd
        exact le_trans (ih (Nat.zero_le m)) hadd

theorem exp_mono {x y : R} (h : x ≤ y) : exp x ≤ exp y := by
  have hy : y = x + (y - x) := by rw [sub_eq_add_neg, add_comm y, ← add_assoc, add_neg_cancel, zero_add]
  have h1 : 1 ≤ exp (y - x) :=
    le_trans (by have := add_le_add_left (sub_nonneg.mpr h) 1; rwa [add_zero] at this) (add_one_le_exp (y - x))
  have h2 := mul_le_mul_of_nonneg_left h1 (exp_pos x).1
  rwa [mul_one, ← exp_add, ← hy] at h2

theorem exp_strictMono {x y : R} (h : x < y) : exp x < exp y := by
  have hy : y = x + (y - x) := by rw [sub_eq_add_neg, add_comm y, ← add_assoc, add_neg_cancel, zero_add]
  have h1 : 1 < exp (y - x) :=
    lt_of_lt_of_le (by have := add_lt_add_left (sub_pos.mpr h) 1; rwa [add_zero] at this) (add_one_le_exp (y - x))
  have h2 := mul_lt_mul_of_pos_left h1 (exp_pos x)
  rwa [mul_one, ← exp_add, ← hy] at h2

/-- `(exp x + exp (-x)) / 2 ≤ exp (x * x / 2)` for all `x : R` (key to Hoeffding's inequality). -/
theorem cosh_le_exp_half_sq (x : R) : (exp x + exp (-x)) / 2 ≤ exp (x * x / 2) := by
  -- Use `expPartialSum x (2*m + 1) + expPartialSum (-x) (2*m + 1) = 2 * ∑_{k=0}^m x^{2k} / (2k)!`
  have hsub_pos : TendsTo (fun m => expPartialSum x (2 * m + 1)) (exp x) := by
    intro ε hε; obtain ⟨N, hN⟩ := expPartialSum_tendsTo x ε hε
    exact ⟨N, fun m hm => hN (2 * m + 1) (by omega)⟩
  have hsub_neg : TendsTo (fun m => expPartialSum (-x) (2 * m + 1)) (exp (-x)) := by
    intro ε hε; obtain ⟨N, hN⟩ := expPartialSum_tendsTo (-x) ε hε
    exact ⟨N, fun m hm => hN (2 * m + 1) (by omega)⟩
  have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
  have h2ne : (2 : R) ≠ 0 := h2pos.2.symm
  have ht_lhs : TendsTo (fun m => (2 : R).inv * (expPartialSum x (2 * m + 1) + expPartialSum (-x) (2 * m + 1)))
      ((exp x + exp (-x)) / 2) := by
    have h := tendsTo_mul_const (2 : R).inv (tendsTo_add hsub_pos hsub_neg)
    rwa [mul_comm (2 : R).inv] at h
  apply tendsTo_le ht_lhs (expPartialSum_tendsTo (x * x / 2))
  refine ⟨0, fun m _ => ?_⟩
  -- Prove by induction on `m` that `(expPartialSum x (2m+1) + expPartialSum (-x) (2m+1)) / 2 ≤ expPartialSum (x*x/2) m`
  have hpow_neg : ∀ k : Nat, (-x) ^ (2 * k) = x ^ (2 * k) ∧ (-x) ^ (2 * k + 1) = -(x ^ (2 * k + 1)) := by
    intro k
    induction k with
    | zero =>
      constructor
      · rfl
      · rw [pow_succ, pow_zero, one_mul, pow_succ, pow_zero, one_mul]
    | succ k ih =>
      have h1 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      have heven : (-x) ^ (2 * (k + 1)) = x ^ (2 * (k + 1)) := by
        rw [h1, pow_succ (-x) (2 * k + 1), ih.2, neg_mul, mul_neg, neg_neg, pow_succ x (2 * k + 1)]
      refine ⟨heven, ?_⟩
      rw [pow_succ, heven, mul_neg, pow_succ]
  have hfact_bound : ∀ k : Nat, 2 ^ k * fact k ≤ fact (2 * k) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h2k]
      have hf1 : fact (2 * k + 2) = (2 * k + 2) * ((2 * k + 1) * fact (2 * k)) := rfl
      have hf2 : fact (k + 1) = (k + 1) * fact k := rfl
      have hp : 2 ^ (k + 1) = 2 ^ k * 2 := rfl
      rw [hf1, hf2, hp]
      have hmul := Nat.mul_le_mul_left (2 * k + 2) (Nat.le_trans ih (Nat.le_mul_of_pos_left (fact (2 * k)) (show 0 < 2 * k + 1 by omega)))
      have hl : 2 ^ k * 2 * ((k + 1) * fact k) = (2 * k + 2) * (2 ^ k * fact k) := by grind
      rw [hl]; exact hmul
  -- Induction on `m`
  have hle_m : ∀ m : Nat,
      (2 : R).inv * (expPartialSum x (2 * m + 1) + expPartialSum (-x) (2 * m + 1)) ≤
      expPartialSum (x * x / 2) m := by
    intro m
    induction m with
    | zero =>
      unfold expPartialSum
      rw [natSum_succ 1, natSum_succ 0, natSum_zero, zero_add]
      rw [natSum_succ 1, natSum_succ 0, natSum_zero, zero_add]
      rw [natSum_succ 0, natSum_zero, zero_add, expTerm_zero, expTerm_zero, expTerm_zero]
      rw [expTerm_succ x 0, expTerm_succ (-x) 0, expTerm_zero, expTerm_zero, one_mul, one_mul]
      have h1inv : (1 : R).inv = 1 := by
        calc (1 : R).inv = 1 * (1 : R).inv := (one_mul _).symm
          _ = 1 := mul_inv_cancel zero_ne_one.symm
      change (2 : R).inv * ((1 + x * (1 : R).inv) + (1 + (-x) * (1 : R).inv)) ≤ 1
      rw [h1inv, mul_one, mul_one]
      have hsum : (1 + x) + (1 + -x) = 2 := by
        rw [add_assoc, ← add_assoc x, add_comm x 1, add_assoc 1, add_neg_cancel, add_zero]
        exact (ofNat_add 1 1).symm
      rw [hsum, inv_mul_cancel h2ne]; exact le_refl 1
    | succ m ih =>
      unfold expPartialSum at ih ⊢
      have hstep : 2 * (m + 1) + 1 + 1 = (2 * m + 1 + 1) + 2 := by omega
      have hexp_x : natSum (2 * (m + 1) + 1 + 1) (expTerm x) =
          natSum (2 * m + 1 + 1) (expTerm x) + expTerm x (2 * m + 1 + 1) + expTerm x (2 * (m + 1) + 1) := by
        rw [hstep, natSum_succ, natSum_succ]
        have h2m3 : 2 * m + 1 + 1 + 1 = 2 * (m + 1) + 1 := by omega
        rw [h2m3]
      have hexp_nx : natSum (2 * (m + 1) + 1 + 1) (expTerm (-x)) =
          natSum (2 * m + 1 + 1) (expTerm (-x)) + expTerm (-x) (2 * m + 1 + 1) + expTerm (-x) (2 * (m + 1) + 1) := by
        rw [hstep, natSum_succ, natSum_succ]
        have h2m3 : 2 * m + 1 + 1 + 1 = 2 * (m + 1) + 1 := by omega
        rw [h2m3]
      rw [hexp_x, hexp_nx, natSum_succ (m + 1)]
      -- Odd terms cancel: `expTerm x (2m+3) + expTerm (-x) (2m+3) = 0`
      have hodd : expTerm x (2 * (m + 1) + 1) + expTerm (-x) (2 * (m + 1) + 1) = 0 := by
        unfold expTerm
        rw [(hpow_neg (m + 1)).2]
        show x ^ (2 * (m + 1) + 1) * (ofNat (fact (2 * (m + 1) + 1))).inv +
          (-(x ^ (2 * (m + 1) + 1))) * (ofNat (fact (2 * (m + 1) + 1))).inv = 0
        rw [neg_mul, add_neg_cancel]
      have heven : expTerm (-x) (2 * (m + 1)) = expTerm x (2 * (m + 1)) := by
        unfold expTerm; rw [(hpow_neg (m + 1)).1]
      have h2m2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      have hgroup : (natSum (2 * m + 1 + 1) (expTerm x) + expTerm x (2 * m + 1 + 1) + expTerm x (2 * (m + 1) + 1)) +
          (natSum (2 * m + 1 + 1) (expTerm (-x)) + expTerm (-x) (2 * m + 1 + 1) + expTerm (-x) (2 * (m + 1) + 1)) =
          (natSum (2 * m + 1 + 1) (expTerm x) + natSum (2 * m + 1 + 1) (expTerm (-x))) +
          (2 * expTerm x (2 * (m + 1))) := by
        rw [h2m2, heven]
        let A := natSum (2 * (m + 1)) (expTerm x)
        let B := natSum (2 * (m + 1)) (expTerm (-x))
        let E := expTerm x (2 * (m + 1))
        let O1 := expTerm x (2 * (m + 1) + 1)
        let O2 := expTerm (-x) (2 * (m + 1) + 1)
        have h2E : E + E = 2 * E := by
          have h2eq : (2 : R) = 1 + 1 := ofNat_add 1 1
          rw [h2eq, right_distrib, one_mul]
        show (A + E + O1) + (B + E + O2) = (A + B) + 2 * E
        calc (A + E + O1) + (B + E + O2)
            = ((A + E) + (B + E)) + (O1 + O2) := by
              rw [add_assoc (A + E) O1, ← add_assoc O1 (B + E), add_comm O1 (B + E),
                add_assoc (B + E) O1 O2, ← add_assoc (A + E) (B + E)]
          _ = (A + E) + (B + E) := by rw [hodd, add_zero]
          _ = (A + B) + (E + E) := by
              rw [add_assoc A E, ← add_assoc E B E, add_comm E B, add_assoc B E E, ← add_assoc A B]
          _ = (A + B) + 2 * E := by rw [h2E]
      rw [hgroup, left_distrib, ← mul_assoc (2 : R).inv 2, inv_mul_cancel h2ne, one_mul]
      -- Compare `expTerm x (2*(m+1))` with `expTerm (x*x/2) (m+1)`
      have hterm_le : expTerm x (2 * (m + 1)) ≤ expTerm (x * x / 2) (m + 1) := by
        unfold expTerm
        have hpow_sq : ∀ k : Nat, x ^ (2 * k) = (x * x) ^ k := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk =>
            have : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
            rw [this, pow_succ x (2 * k + 1), pow_succ x (2 * k), ihk, mul_assoc, pow_succ (x * x) k]
        have hpow_div : (x * x / 2) ^ (m + 1) = (x * x) ^ (m + 1) * (ofNat (2 ^ (m + 1))).inv := by
          show ((x * x) * (2 : R).inv) ^ (m + 1) = (x * x) ^ (m + 1) * (ofNat (2 ^ (m + 1))).inv
          rw [mul_pow]
          congr 1
          have h2p : (2 : R).inv ^ (m + 1) * ofNat (2 ^ (m + 1)) = 1 := by
            clear ih hgroup
            induction (m + 1) with
            | zero => rw [pow_zero, one_mul]; rfl
            | succ k ihk =>
              have h2eq : ofNat (2 ^ (k + 1)) = ofNat (2 ^ k) * 2 := ofNat_mul (2 ^ k) 2
              rw [pow_succ, h2eq]
              calc ((2 : R).inv ^ k * (2 : R).inv) * (ofNat (2 ^ k) * 2)
                  = ((2 : R).inv ^ k * ofNat (2 ^ k)) * ((2 : R).inv * 2) := by
                    rw [mul_assoc, ← mul_assoc (2 : R).inv, mul_comm (2 : R).inv (ofNat (2 ^ k)),
                      mul_assoc (ofNat (2 ^ k)), ← mul_assoc]
                _ = 1 * 1 := by rw [ihk, inv_mul_cancel h2ne]
                _ = 1 := mul_one 1
          have h2p_pos : (0 : R) < ofNat (2 ^ (m + 1)) := ofNat_pos (Nat.pow_pos (show 0 < 2 by omega))
          calc (2 : R).inv ^ (m + 1) = ((2 : R).inv ^ (m + 1) * ofNat (2 ^ (m + 1))) * (ofNat (2 ^ (m + 1))).inv := by
                rw [mul_assoc, mul_inv_cancel h2p_pos.2.symm, mul_one]
            _ = (ofNat (2 ^ (m + 1))).inv := by rw [h2p, one_mul]
        rw [hpow_sq (m + 1)]
        show (x * x) ^ (m + 1) * (ofNat (fact (2 * (m + 1)))).inv ≤
          (x * x / 2) ^ (m + 1) * (ofNat (fact (m + 1))).inv
        rw [hpow_div, mul_assoc]
        have hsq_nn : 0 ≤ (x * x) ^ (m + 1) := by
          apply pow_nonneg
          rcases le_total 0 x with h | h
          · exact mul_nonneg h h
          · have hn : 0 ≤ -x := by have := neg_le_neg h; rwa [neg_zero] at this
            have := mul_nonneg hn hn; rwa [neg_mul, mul_neg, neg_neg] at this
        apply mul_le_mul_of_nonneg_left _ hsq_nn
        have hinv_prod : (ofNat (2 ^ (m + 1))).inv * (ofNat (fact (m + 1))).inv =
            (ofNat (2 ^ (m + 1) * fact (m + 1))).inv := by
          have ha_pos : (0 : R) < ofNat (2 ^ (m + 1)) := ofNat_pos (Nat.pow_pos (show 0 < 2 by omega))
          have hb_pos : (0 : R) < ofNat (fact (m + 1)) := ofNat_fact_pos (m + 1)
          have hmul_eq : ofNat (2 ^ (m + 1) * fact (m + 1)) = ofNat (2 ^ (m + 1)) * ofNat (fact (m + 1)) :=
            ofNat_mul _ _
          have hab_ne : ofNat (2 ^ (m + 1) * fact (m + 1)) ≠ 0 :=
            (ofNat_pos (Nat.mul_pos (Nat.pow_pos (show 0 < 2 by omega)) (fact_pos (m + 1)))).2.symm
          have hp : ofNat (2 ^ (m + 1) * fact (m + 1)) * ((ofNat (2 ^ (m + 1))).inv * (ofNat (fact (m + 1))).inv) = 1 := by
            rw [hmul_eq, mul_assoc, ← mul_assoc (ofNat (fact (m + 1))), mul_comm (ofNat (fact (m + 1))) (ofNat (2 ^ (m + 1))).inv,
              mul_assoc (ofNat (2 ^ (m + 1))).inv, mul_inv_cancel hb_pos.2.symm, mul_one, mul_inv_cancel ha_pos.2.symm]
          calc (ofNat (2 ^ (m + 1))).inv * (ofNat (fact (m + 1))).inv
              = (ofNat (2 ^ (m + 1) * fact (m + 1))).inv * (ofNat (2 ^ (m + 1) * fact (m + 1)) * ((ofNat (2 ^ (m + 1))).inv * (ofNat (fact (m + 1))).inv)) := by
                rw [← mul_assoc, inv_mul_cancel hab_ne, one_mul]
            _ = (ofNat (2 ^ (m + 1) * fact (m + 1))).inv := by rw [hp, mul_one]
        rw [hinv_prod]
        exact inv_le_inv (ofNat_pos (Nat.mul_pos (Nat.pow_pos (show 0 < 2 by omega)) (fact_pos (m + 1))))
          (ofNat_le.mpr (hfact_bound (m + 1)))
      exact add_le_add ih hterm_le
  exact hle_m m

/-! ### Natural Logarithm `log` via Bisection on `exp` -/

private noncomputable def logBisectStep (y : R) (p : R × R) : R × R :=
  let mid := (p.1 + p.2) / 2
  if exp mid ≤ y then (mid, p.2) else (p.1, mid)

private noncomputable def logBisect (y : R) : Nat → R × R
  | 0 => (-y.inv, y)
  | n + 1 => logBisectStep y (logBisect y n)

theorem exists_exp_eq {y : R} (hy : 0 < y) : ∃ x : R, exp x = y := by
  have hinv_le : ∀ n : Nat, exp (logBisect y n).1 ≤ y ∧ y ≤ exp (logBisect y n).2 ∧
      (logBisect y n).2 - (logBisect y n).1 = (y + y.inv) * ((1 : R) / 2) ^ n := by
    intro n
    induction n with
    | zero =>
      dsimp [logBisect]
      have h1 : exp (-y.inv) ≤ y := by
        rw [exp_neg]
        have hgt : y.inv ≤ exp y.inv :=
          le_trans (by have := add_le_add_right zero_lt_one.1 y.inv; rwa [zero_add] at this) (add_one_le_exp y.inv)
        have hinv := inv_le_inv (inv_pos hy) hgt
        have hinv_inv' : y.inv.inv = y := by
          calc y.inv.inv = y.inv.inv * (y.inv * y) := by rw [inv_mul_cancel hy.2.symm, mul_one]
            _ = (y.inv.inv * y.inv) * y := (mul_assoc _ _ _).symm
            _ = y := by rw [inv_mul_cancel (inv_pos hy).2.symm, one_mul]
        rwa [hinv_inv'] at hinv
      have h2 : y ≤ exp y :=
        le_trans (by have := add_le_add_right zero_lt_one.1 y; rwa [zero_add] at this) (add_one_le_exp y)
      refine ⟨h1, h2, ?_⟩
      rw [pow_zero, mul_one, sub_eq_add_neg, neg_neg]
    | succ n ih =>
      obtain ⟨ha, hb, hlen⟩ := ih
      dsimp [logBisect, logBisectStep]
      let a := (logBisect y n).1
      let b := (logBisect y n).2
      have hmid_diff1 : b - (a + b) / 2 = (b - a) / 2 := by
        have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
        have h1 : (b - (a + b) / 2) * 2 = b - a := by
          rw [sub_eq_add_neg, right_distrib, neg_mul, mul_div_cancel h2pos.2.symm]
          have h2b : b * 2 = b + b := by
            have h2eq : (2 : R) = 1 + 1 := ofNat_add 1 1
            rw [h2eq, left_distrib, mul_one]
          rw [h2b, neg_add, add_assoc b b, ← add_assoc b (-a), add_comm b (-a), add_assoc (-a) b (-b),
            add_neg_cancel, add_zero, sub_eq_add_neg]
        calc b - (a + b) / 2 = ((b - (a + b) / 2) * 2) * (2 : R).inv := by
              rw [mul_assoc, mul_inv_cancel h2pos.2.symm, mul_one]
          _ = (b - a) / 2 := by rw [h1]; rfl
      have hmid_diff2 : (a + b) / 2 - a = (b - a) / 2 := by
        have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
        have h1 : ((a + b) / 2 - a) * 2 = b - a := by
          rw [sub_eq_add_neg, right_distrib, neg_mul, mul_div_cancel h2pos.2.symm]
          have h2a : a * 2 = a + a := by
            have h2eq : (2 : R) = 1 + 1 := ofNat_add 1 1
            rw [h2eq, left_distrib, mul_one]
          rw [h2a, neg_add, add_comm a b, add_assoc, ← add_assoc a (-a), add_neg_cancel, zero_add, sub_eq_add_neg]
        calc (a + b) / 2 - a = (((a + b) / 2 - a) * 2) * (2 : R).inv := by
              rw [mul_assoc, mul_inv_cancel h2pos.2.symm, mul_one]
          _ = (b - a) / 2 := by rw [h1]; rfl
      split
      · rename_i hle
        refine ⟨hle, hb, ?_⟩
        rw [hmid_diff1, hlen, pow_succ]
        show (y + y.inv) * ((1 : R) / 2) ^ n * (2 : R).inv = (y + y.inv) * (((1 : R) / 2) ^ n * (1 * (2 : R).inv))
        rw [one_mul, mul_assoc]
      · rename_i hgt
        refine ⟨ha, (not_le.mp hgt).1, ?_⟩
        rw [hmid_diff2, hlen, pow_succ]
        show (y + y.inv) * ((1 : R) / 2) ^ n * (2 : R).inv = (y + y.inv) * (((1 : R) / 2) ^ n * (1 * (2 : R).inv))
        rw [one_mul, mul_assoc]
  -- Left endpoints form a non-decreasing bounded Cauchy sequence!
  have hmono : ∀ n : Nat, (logBisect y n).1 ≤ (logBisect y (n + 1)).1 ∧
      (logBisect y (n + 1)).2 ≤ (logBisect y n).2 := by
    intro n
    dsimp [logBisect, logBisectStep]
    have hab : (logBisect y n).1 ≤ (logBisect y n).2 := by
      have hlen := (hinv_le n).2.2
      have hnn : 0 ≤ (y + y.inv) * ((1 : R) / 2) ^ n :=
        mul_nonneg (add_le_add hy.1 (inv_pos hy).1 |> fun h => by rwa [add_zero] at h)
          (pow_nonneg (div_nonneg zero_lt_one.1 (ofNat_nonneg 2)) n)
      exact sub_nonneg.mp (hlen.symm ▸ hnn)
    have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
    have hmid1 : (logBisect y n).1 ≤ ((logBisect y n).1 + (logBisect y n).2) / 2 := by
      rw [le_div_iff h2pos]
      have h2eq : (logBisect y n).1 * 2 = (logBisect y n).1 + (logBisect y n).1 := by
        have h2 : (2 : R) = 1 + 1 := ofNat_add 1 1
        rw [h2, left_distrib, mul_one]
      rw [h2eq]; exact add_le_add_left hab _
    have hmid2 : ((logBisect y n).1 + (logBisect y n).2) / 2 ≤ (logBisect y n).2 := by
      rw [div_le_iff h2pos]
      have h2eq : (logBisect y n).2 * 2 = (logBisect y n).2 + (logBisect y n).2 := by
        have h2 : (2 : R) = 1 + 1 := ofNat_add 1 1
        rw [h2, left_distrib, mul_one]
      rw [h2eq]; exact add_le_add_right hab _
    split
    · exact ⟨hmid1, le_refl _⟩
    · exact ⟨le_refl _, hmid2⟩
  have hmono_le : ∀ m n : Nat, m ≤ n →
      (logBisect y m).1 ≤ (logBisect y n).1 ∧ (logBisect y n).2 ≤ (logBisect y m).2 := by
    intro m n hmn
    obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
    clear hmn
    induction d with
    | zero => exact ⟨le_refl _, le_refl _⟩
    | succ d ih =>
      have hstep := hmono (m + d)
      exact ⟨le_trans ih.1 hstep.1, le_trans hstep.2 ih.2⟩
  have ha_cauchy : IsCauchyR (fun n => (logBisect y n).1) := by
    intro ε hε
    have hL_pos : 0 < y + y.inv :=
      lt_of_lt_of_le hy (by have := add_le_add_left (inv_pos hy).1 y; rwa [add_zero] at this)
    obtain ⟨N, hN⟩ := exists_half_pow_lt (div_pos hε hL_pos)
    refine ⟨N, fun m n hm hn => ?_⟩
    have hbound : ∀ u v : Nat, N ≤ u → u ≤ v → abs ((logBisect y v).1 - (logBisect y u).1) < ε := by
      intro u v hu huv
      have h1 := (hmono_le u v huv).1
      have h2 : (logBisect y v).1 ≤ (logBisect y v).2 := by
        have hlen := (hinv_le v).2.2
        have hnn : 0 ≤ (y + y.inv) * ((1 : R) / 2) ^ v :=
          mul_nonneg hL_pos.1 (pow_nonneg (div_nonneg zero_lt_one.1 (ofNat_nonneg 2)) v)
        exact sub_nonneg.mp (hlen.symm ▸ hnn)
      have h3 := (hmono_le u v huv).2
      have hle_diff : (logBisect y v).1 - (logBisect y u).1 ≤ (logBisect y u).2 - (logBisect y u).1 :=
        add_le_add_right (le_trans h2 h3) _
      rw [abs_of_nonneg (sub_nonneg.mpr h1)]
      rw [(hinv_le u).2.2] at hle_diff
      have hpow_le : ((1 : R) / 2) ^ u ≤ ((1 : R) / 2) ^ N := by
        obtain ⟨r, rfl⟩ : ∃ r, u = N + r := ⟨u - N, by omega⟩
        rw [pow_add]
        have hr1 : ∀ r' : Nat, ((1 : R) / 2) ^ r' ≤ 1 := by
          intro r'; induction r' with
          | zero => exact le_refl 1
          | succ r' ihr =>
            rw [pow_succ]
            have h2p : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
            have hhalf1 : (1 : R) / 2 ≤ 1 := by
              rw [div_le_iff h2p, one_mul]
              exact ofNat_le.mpr (show 1 ≤ 2 by omega)
            exact le_trans (mul_le_mul_of_nonneg_right ihr (div_nonneg zero_lt_one.1 (ofNat_nonneg 2)))
              (by rwa [one_mul])
        have := mul_le_mul_of_nonneg_left (hr1 r) (pow_nonneg (div_nonneg zero_lt_one.1 (ofNat_nonneg 2)) N)
        rwa [mul_one] at this
      have hlt := mul_lt_mul_of_pos_left hN hL_pos
      have hcancel : (y + y.inv) * (ε / (y + y.inv)) = ε := by
        rw [mul_comm, mul_div_cancel hL_pos.2.symm]
      rw [hcancel] at hlt
      exact lt_of_le_of_lt (le_trans hle_diff (mul_le_mul_of_nonneg_left hpow_le hL_pos.1)) hlt
    by_cases hmn : m ≤ n
    · rw [abs_sub_comm]; exact hbound m n hm hmn
    · exact hbound n m hn (by omega)
  obtain ⟨L, hL⟩ := exists_limit ha_cauchy
  refine ⟨L, ?_⟩
  -- For every `n`, `(logBisect y n).1 ≤ L ≤ (logBisect y n).2`, so `exp a_n ≤ exp L ≤ exp b_n` and `exp a_n ≤ y ≤ exp b_n`!
  have haL : ∀ n : Nat, (logBisect y n).1 ≤ L := fun n =>
    tendsTo_le (tendsTo_const (logBisect y n).1) hL ⟨n, fun m hm => (hmono_le n m hm).1⟩
  have hLb : ∀ n : Nat, L ≤ (logBisect y n).2 := fun n =>
    tendsTo_le hL (tendsTo_const (logBisect y n).2) ⟨n, fun m hm => by
      have h1 : (logBisect y m).1 ≤ (logBisect y m).2 := by
        have hlen := (hinv_le m).2.2
        have hnn : 0 ≤ (y + y.inv) * ((1 : R) / 2) ^ m :=
          mul_nonneg (add_le_add hy.1 (inv_pos hy).1 |> fun h => by rwa [add_zero] at h)
            (pow_nonneg (div_nonneg zero_lt_one.1 (ofNat_nonneg 2)) m)
        exact sub_nonneg.mp (hlen.symm ▸ hnn)
      exact le_trans h1 (hmono_le n m hm).2⟩
  -- Thus `exp L ≤ y` and `y ≤ exp L`!
  -- Because `exp b_n = exp a_n * exp (b_n - a_n)` and `b_n - a_n → 0` so `exp (b_n - a_n) → 1`!
  -- Even simpler: for any `δ > 0`, pick `n` with `b_n - a_n < δ`, then `L - a_n < δ` and `b_n - L < δ`,
  -- so `exp (-δ) * y ≤ exp L ≤ exp δ * y`! Wait: `exp (L - b_n) * exp b_n = exp L`, etc.
  -- If `exp L < y`, pick `δ > 0` with `exp δ < y / exp L` (e.g. `δ = min (1/2) ((y/exp L - 1)/4)` where `exp δ ≤ 1 + 2δ`)!
  have hexp_upper : ∀ d : R, 0 ≤ d → d ≤ (1 : R) / 2 → exp d ≤ 1 + 2 * d := by
    intro d hd0 hd1
    -- For `0 ≤ d ≤ 1/2`, `exp (-d) ≥ 1 - d`, so `exp d = 1 / exp (-d) ≤ 1 / (1 - d) ≤ 1 + 2d`
    -- because `(1 - d)(1 + 2d) = 1 + d - 2d^2 = 1 + d(1 - 2d) ≥ 1`!
    have h1 : 1 - d ≤ exp (-d) := by
      have := add_one_le_exp (-d); rwa [sub_eq_add_neg]
    have h1d_pos : 0 < 1 - d := by
      have h2p : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
      have hhalf : (1 : R) / 2 < 1 := by
        rw [lt_iff_le_not_le]
        refine ⟨by rw [div_le_iff h2p, one_mul]; exact ofNat_le.mpr (show 1 ≤ 2 by omega), fun h => ?_⟩
        have h12 := (le_div_iff h2p).mp h
        rw [one_mul] at h12
        have h12' : ofNat 2 ≤ ofNat 1 := h12
        have := ofNat_le.mp h12'; omega
      exact sub_pos.mpr (lt_of_le_of_lt hd1 hhalf)
    have hinv := inv_le_inv h1d_pos h1
    rw [exp_neg] at hinv
    have hinv_inv : (exp d).inv.inv = exp d := by
      calc (exp d).inv.inv = (exp d).inv.inv * ((exp d).inv * exp d) := by rw [inv_mul_cancel (exp_pos d).2.symm, mul_one]
        _ = ((exp d).inv.inv * (exp d).inv) * exp d := (mul_assoc _ _ _).symm
        _ = exp d := by rw [inv_mul_cancel (inv_pos (exp_pos d)).2.symm, one_mul]
    rw [hinv_inv] at hinv
    have hprod : 1 ≤ (1 - d) * (1 + 2 * d) := by
      have heq : (1 - d) * (1 + 2 * d) = 1 + d * (1 - 2 * d) := by
        have h2d : 2 * d = d + d := by
          have h2 : (2 : R) = 1 + 1 := ofNat_add 1 1; rw [h2, right_distrib, one_mul]
        calc (1 - d) * (1 + 2 * d)
            = (1 + -d) * (1 + 2 * d) := rfl
          _ = (1 * (1 + 2 * d)) + (-d) * (1 + 2 * d) := right_distrib _ _ _
          _ = (1 + 2 * d) + (-(d * 1) + -(d * (2 * d))) := by
              rw [one_mul, neg_mul, left_distrib, neg_add]
          _ = 1 + ((d + d) + (-d + -(d * (2 * d)))) := by
              rw [mul_one, h2d, add_assoc 1]
          _ = 1 + (d + -(d * (2 * d))) := by
              rw [← add_assoc (d + d), add_assoc d d (-d), add_neg_cancel, add_zero]
          _ = 1 + d * (1 - 2 * d) := by
              rw [sub_eq_add_neg, left_distrib, mul_one, mul_neg]
      have h2d1 : 0 ≤ 1 - 2 * d := by
        have h2nn : (0 : R) ≤ 2 := ofNat_nonneg 2
        have hmul := mul_le_mul_of_nonneg_left hd1 h2nn
        have hr : (2 : R) * ((1 : R) / 2) = 1 := by
          have h2ne : (2 : R) ≠ 0 := (ofNat_pos (show 0 < 2 by omega)).2.symm
          show (2 : R) * (1 * (2 : R).inv) = 1
          rw [one_mul, mul_inv_cancel h2ne]
        have hmul' : (2 : R) * d ≤ (2 : R) * ((1 : R) / 2) := hmul
        rw [hr] at hmul'
        exact sub_nonneg.mpr hmul'
      rw [heq]
      have := add_le_add_left (mul_nonneg hd0 h2d1) 1; rwa [add_zero] at this
    have hstep := mul_le_mul_of_nonneg_left hprod (inv_pos h1d_pos).1
    rw [mul_one, ← mul_assoc, inv_mul_cancel h1d_pos.2.symm, one_mul] at hstep
    exact le_trans hinv hstep
  -- Now prove `exp L ≤ y` and `y ≤ exp L` by contradiction using `hexp_upper`!
  apply le_antisymm
  · exact Classical.byContradiction fun hnot => by
      have hlt : y < exp L := not_le.mp hnot
      have hL_pos : 0 < y + y.inv :=
        lt_of_lt_of_le hy (by have := add_le_add_left (inv_pos hy).1 y; rwa [add_zero] at this)
      have hgap : 0 < (exp L - y) / (4 * y) :=
        div_pos (sub_pos.mpr hlt) (mul_pos (ofNat_pos (show 0 < 4 by omega)) hy)
      let δ := rmin ((1 : R) / 2) ((exp L - y) / (4 * y))
      have hδ_pos : 0 < δ := by
        unfold δ rmin; split
        · exact div_pos zero_lt_one (ofNat_pos (show 0 < 2 by omega))
        · exact hgap
      obtain ⟨N, hN⟩ := exists_half_pow_lt (div_pos hδ_pos hL_pos)
      have hdiff_lt : (logBisect y N).2 - (logBisect y N).1 < δ := by
        rw [(hinv_le N).2.2]
        have := mul_lt_mul_of_pos_left hN hL_pos
        have hr : (y + y.inv) * (δ / (y + y.inv)) = δ := by rw [mul_comm, mul_div_cancel hL_pos.2.symm]
        rwa [hr] at this
      have hLa : L - (logBisect y N).1 ≤ δ :=
        le_trans (add_le_add_right (hLb N) _) hdiff_lt.1
      have h1 : exp L ≤ exp (logBisect y N).1 * exp δ := by
        have hsp : L = (logBisect y N).1 + (L - (logBisect y N).1) := by
          rw [sub_eq_add_neg, add_comm L, ← add_assoc, add_neg_cancel, zero_add]
        have heq : exp L = exp (logBisect y N).1 * exp (L - (logBisect y N).1) := by
          calc exp L = exp ((logBisect y N).1 + (L - (logBisect y N).1)) := congrArg exp hsp
            _ = exp (logBisect y N).1 * exp (L - (logBisect y N).1) := exp_add _ _
        rw [heq]
        exact mul_le_mul_of_nonneg_left (exp_mono hLa) (exp_pos _).1
      have h2 : exp L ≤ y * (1 + 2 * δ) :=
        le_trans h1 (le_trans (mul_le_mul_of_nonneg_right (hinv_le N).1 (exp_pos δ).1)
          (mul_le_mul_of_nonneg_left (hexp_upper δ hδ_pos.1 (rmin_le_left _ _)) hy.1))
      have h3 : y * (2 * δ) ≤ (exp L - y) / 2 := by
        have hδ2 : δ ≤ (exp L - y) / (4 * y) := rmin_le_right _ _
        have h2nn : (0 : R) ≤ 2 := ofNat_nonneg 2
        have hmul := mul_le_mul_of_nonneg_left hδ2 (mul_nonneg h2nn hy.1)
        have hl : 2 * y * δ = y * (2 * δ) := by rw [mul_comm 2 y, mul_assoc]
        have hr : 2 * y * ((exp L - y) / (4 * y)) = (exp L - y) / 2 := by
          have h4y : 4 * y = (2 * y) * 2 := by
            have h22 : (4 : R) = 2 * 2 := (ofNat_mul 2 2).symm
            rw [h22, mul_assoc 2 2 y, mul_comm 2 y, ← mul_assoc 2 y 2]
            rw [mul_comm y 2]
          have h2_ne : (2 : R) ≠ 0 := (ofNat_pos (show 0 < 2 by omega)).2.symm
          have h4y_ne : 4 * y ≠ 0 := (mul_pos (ofNat_pos (show 0 < 4 by omega)) hy).2.symm
          calc 2 * y * ((exp L - y) / (4 * y))
              = (2 * y * ((exp L - y) / (4 * y))) * (2 * (2 : R).inv) := by
                rw [mul_inv_cancel h2_ne, mul_one]
            _ = (2 * y * ((exp L - y) / (4 * y)) * 2) * (2 : R).inv := (mul_assoc _ 2 (2 : R).inv).symm
            _ = (((2 * y) * 2) * ((exp L - y) / (4 * y))) * (2 : R).inv := by
                rw [mul_assoc (2 * y), mul_comm ((exp L - y) / (4 * y)) 2, ← mul_assoc (2 * y) 2]
            _ = (exp L - y) / 2 := by
                rw [← h4y, mul_comm (4 * y), mul_div_cancel h4y_ne]; rfl
        rwa [hl, hr] at hmul
      rw [left_distrib, mul_one] at h2
      have h4 : exp L ≤ y + (exp L - y) / 2 := le_trans h2 (add_le_add_left h3 y)
      have h5 : (exp L - y) / 2 < exp L - y := by
        have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
        have := add_lt_add_left (div_pos (sub_pos.mpr hlt) h2pos) ((exp L - y) / 2)
        rwa [add_zero, half_add_half] at this
      have h6 : exp L - y ≤ (exp L - y) / 2 := by
        have := add_le_add_right h4 (-y)
        rwa [add_comm y, add_assoc, add_neg_cancel, add_zero] at this
      exact (lt_iff_le_not_le.mp h5).2 h6
  · exact Classical.byContradiction fun hnot => by
      have hlt : exp L < y := not_le.mp hnot
      have hL_pos : 0 < y + y.inv :=
        lt_of_lt_of_le hy (by have := add_le_add_left (inv_pos hy).1 y; rwa [add_zero] at this)
      have hgap : 0 < (y - exp L) / (4 * exp L) :=
        div_pos (sub_pos.mpr hlt) (mul_pos (ofNat_pos (show 0 < 4 by omega)) (exp_pos L))
      let δ := rmin ((1 : R) / 2) ((y - exp L) / (4 * exp L))
      have hδ_pos : 0 < δ := by
        unfold δ rmin; split
        · exact div_pos zero_lt_one (ofNat_pos (show 0 < 2 by omega))
        · exact hgap
      obtain ⟨N, hN⟩ := exists_half_pow_lt (div_pos hδ_pos hL_pos)
      have hdiff_lt : (logBisect y N).2 - (logBisect y N).1 < δ := by
        rw [(hinv_le N).2.2]
        have := mul_lt_mul_of_pos_left hN hL_pos
        have hr : (y + y.inv) * (δ / (y + y.inv)) = δ := by rw [mul_comm, mul_div_cancel hL_pos.2.symm]
        rwa [hr] at this
      have hbL : (logBisect y N).2 - L ≤ δ :=
        le_trans (add_le_add_left (neg_le_neg (haL N)) _) hdiff_lt.1
      have h1 : y ≤ exp L * exp δ := by
        have hsp : (logBisect y N).2 = L + ((logBisect y N).2 - L) := by
          rw [sub_eq_add_neg, add_comm (logBisect y N).2, ← add_assoc, add_neg_cancel, zero_add]
        have hb := (hinv_le N).2.1
        rw [hsp, exp_add] at hb
        exact le_trans hb (mul_le_mul_of_nonneg_left (exp_mono hbL) (exp_pos L).1)
      have h2 : y ≤ exp L * (1 + 2 * δ) :=
        le_trans h1 (mul_le_mul_of_nonneg_left (hexp_upper δ hδ_pos.1 (rmin_le_left _ _)) (exp_pos L).1)
      have h3 : exp L * (2 * δ) ≤ (y - exp L) / 2 := by
        have hδ2 : δ ≤ (y - exp L) / (4 * exp L) := rmin_le_right _ _
        have h2nn : (0 : R) ≤ 2 := ofNat_nonneg 2
        have hmul := mul_le_mul_of_nonneg_left hδ2 (mul_nonneg h2nn (exp_pos L).1)
        have hl : 2 * exp L * δ = exp L * (2 * δ) := by rw [mul_comm 2 (exp L), mul_assoc]
        have hr : 2 * exp L * ((y - exp L) / (4 * exp L)) = (y - exp L) / 2 := by
          have h4e : 4 * exp L = (2 * exp L) * 2 := by
            have h22 : (4 : R) = 2 * 2 := (ofNat_mul 2 2).symm
            rw [h22, mul_assoc 2 2 (exp L), mul_comm 2 (exp L), ← mul_assoc 2 (exp L) 2]
            rw [mul_comm (exp L) 2]
          have h2_ne : (2 : R) ≠ 0 := (ofNat_pos (show 0 < 2 by omega)).2.symm
          have h4e_ne : 4 * exp L ≠ 0 := (mul_pos (ofNat_pos (show 0 < 4 by omega)) (exp_pos L)).2.symm
          calc 2 * exp L * ((y - exp L) / (4 * exp L))
              = (2 * exp L * ((y - exp L) / (4 * exp L))) * (2 * (2 : R).inv) := by
                rw [mul_inv_cancel h2_ne, mul_one]
            _ = (2 * exp L * ((y - exp L) / (4 * exp L)) * 2) * (2 : R).inv := (mul_assoc _ 2 (2 : R).inv).symm
            _ = (((2 * exp L) * 2) * ((y - exp L) / (4 * exp L))) * (2 : R).inv := by
                rw [mul_assoc (2 * exp L), mul_comm ((y - exp L) / (4 * exp L)) 2, ← mul_assoc (2 * exp L) 2]
            _ = (y - exp L) / 2 := by
                rw [← h4e, mul_comm (4 * exp L), mul_div_cancel h4e_ne]; rfl
        rwa [hl, hr] at hmul
      rw [left_distrib, mul_one] at h2
      have h4 : y ≤ exp L + (y - exp L) / 2 := le_trans h2 (add_le_add_left h3 (exp L))
      have h5 : (y - exp L) / 2 < y - exp L := by
        have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
        have := add_lt_add_left (div_pos (sub_pos.mpr hlt) h2pos) ((y - exp L) / 2)
        rwa [add_zero, half_add_half] at this
      have h6 : y - exp L ≤ (y - exp L) / 2 := by
        have := add_le_add_right h4 (-exp L)
        rwa [add_comm (exp L), add_assoc, add_neg_cancel, add_zero] at this
      exact (lt_iff_le_not_le.mp h5).2 h6

/-- Natural logarithm `log : R → R` (defined via inverse of `exp` for `y > 0`, `0` otherwise). -/
noncomputable def log (y : R) : R :=
  if h : 0 < y then Classical.choose (exists_exp_eq h) else 0

theorem exp_log {y : R} (hy : 0 < y) : exp (log y) = y := by
  unfold log; rw [dif_pos hy]; exact Classical.choose_spec (exists_exp_eq hy)

theorem exp_injective {x y : R} (h : exp x = exp y) : x = y := by
  rcases le_total x y with hle | hle
  · exact Classical.byContradiction fun hne => (exp_strictMono ⟨hle, hne⟩).2 h
  · exact Classical.byContradiction fun hne => (exp_strictMono ⟨hle, fun e => hne e.symm⟩).2 h.symm

theorem log_exp (x : R) : log (exp x) = x :=
  exp_injective (exp_log (exp_pos x))

theorem log_mono {x y : R} (hx : 0 < x) (hxy : x ≤ y) : log x ≤ log y := by
  have hy := lt_of_lt_of_le hx hxy
  exact Classical.byContradiction fun hnot =>
    (lt_iff_le_not_le.mp (exp_strictMono (not_le.mp hnot))).2 (by rw [exp_log hx, exp_log hy]; exact hxy)

theorem log_one : log 1 = 0 := by
  rw [← exp_zero, log_exp]

theorem log_pos {x : R} (hx : 1 < x) : 0 < log x := by
  rw [← log_one]
  exact Classical.byContradiction fun hnot => by
    have hle := not_lt.mp hnot
    have := exp_mono hle
    rw [exp_log (lt_trans zero_lt_one hx), exp_log zero_lt_one] at this
    exact (lt_iff_le_not_le.mp hx).2 this

/-! ### Elementary Paper Threshold Inequalities (Proof of Lemma 4 & Theorem 1) -/

/-- Key elementary inequality: for all `u ≥ 0`, `u * exp (-u) ≤ exp (-(u / 2))`.
    Proof: `exp (u / 2) = (exp (u / 4))^2 ≥ (1 + u / 4)^2 = u + (u / 4 - 1)^2 ≥ u`. -/
theorem mul_exp_neg_le {u : R} (hu : 0 ≤ u) : u * exp (-u) ≤ exp (-(u / 2)) := by
  have h4pos : (0 : R) < 4 := ofNat_pos (show 0 < 4 by omega)
  have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
  have hq : u / 4 + u / 4 = u / 2 := by
    have h42 : (4 : R) = 2 * 2 := ofNat_mul 2 2
    have hinv : (4 : R).inv = (2 : R).inv * (2 : R).inv := by
      have hp : (4 : R) * ((2 : R).inv * (2 : R).inv) = 1 := by
        rw [h42, mul_assoc 2 2, ← mul_assoc 2 (2 : R).inv, mul_inv_cancel h2pos.2.symm, one_mul, mul_inv_cancel h2pos.2.symm]
      calc (4 : R).inv = (4 : R).inv * ((4 : R) * ((2 : R).inv * (2 : R).inv)) := by rw [hp, mul_one]
        _ = (2 : R).inv * (2 : R).inv := by rw [← mul_assoc, inv_mul_cancel h4pos.2.symm, one_mul]
    have h4eq : u / 4 = (u / 2) / 2 := by
      show u * (4 : R).inv = (u * (2 : R).inv) * (2 : R).inv
      rw [hinv, mul_assoc]
    rw [h4eq, half_add_half]
  have h1 : 1 + u / 4 ≤ exp (u / 4) := add_one_le_exp (u / 4)
  have hnn : 0 ≤ 1 + u / 4 :=
    add_le_add zero_lt_one.1 (div_nonneg hu h4pos.1) |> fun h => by rwa [add_zero] at h
  have h2 : (1 + u / 4) * (1 + u / 4) ≤ exp (u / 2) := by
    rw [← hq, exp_add]
    exact le_trans (mul_le_mul_of_nonneg_right h1 hnn) (mul_le_mul_of_nonneg_left h1 (exp_pos _).1)
  have hsq : u ≤ (1 + u / 4) * (1 + u / 4) := by
    -- `(1 + u/4)^2 - u = (u/4 - 1)^2 ≥ 0`
    have hdiff : (1 + u / 4) * (1 + u / 4) - u = (u / 4 - 1) * (u / 4 - 1) := by
      have h4u : (u / 4 + u / 4) + (u / 4 + u / 4) = u := by rw [hq, half_add_half]
      have h1_expand : (1 + u / 4) * (1 + u / 4) = 1 + (u / 4 + u / 4) + (u / 4) * (u / 4) := by
        rw [left_distrib, right_distrib, right_distrib, one_mul, mul_one, one_mul, ← add_assoc, add_assoc 1]
      have h2_expand : (u / 4 - 1) * (u / 4 - 1) = (u / 4) * (u / 4) + -(u / 4 + u / 4) + 1 := by
        have hm1 : (-1 : R) * (-1 : R) = 1 := by rw [neg_mul, mul_neg, one_mul, neg_neg]
        rw [sub_eq_add_neg, left_distrib, right_distrib, right_distrib, neg_mul, mul_neg, one_mul, mul_one, hm1]
        rw [neg_add, add_assoc, ← add_assoc (-(u / 4)), ← add_assoc ((u / 4) * (u / 4))]
      rw [h1_expand, h2_expand]
      let q := u / 4 + u / 4
      let s := (u / 4) * (u / 4)
      have hqu : u = q + q := h4u.symm
      calc 1 + q + s - u
          = 1 + q + s + -(q + q) := by rw [sub_eq_add_neg, hqu]
        _ = 1 + q + s + (-q + -q) := by rw [neg_add]
        _ = 1 + s + (q + (-q + -q)) := by
            rw [add_assoc (1 + q) s, add_comm s (-q + -q), ← add_assoc (1 + q),
              add_assoc 1 q (-q + -q), add_assoc 1 (q + (-q + -q)) s,
              add_comm (q + (-q + -q)) s, ← add_assoc 1 s]
        _ = 1 + s + -q := by rw [← add_assoc q (-q), add_neg_cancel, zero_add]
        _ = s + -q + 1 := by rw [add_comm 1 s, add_assoc s 1 (-q), add_comm 1 (-q), ← add_assoc]
    have hnn_sq : 0 ≤ (u / 4 - 1) * (u / 4 - 1) := by
      rcases le_total 0 (u / 4 - 1) with h | h
      · exact mul_nonneg h h
      · have hn : 0 ≤ -(u / 4 - 1) := by have := neg_le_neg h; rwa [neg_zero] at this
        have := mul_nonneg hn hn; rwa [neg_mul, mul_neg, neg_neg] at this
    exact sub_nonneg.mp (hdiff.symm ▸ hnn_sq)
  have hu_le : u ≤ exp (u / 2) := le_trans hsq h2
  have hmul := mul_le_mul_of_nonneg_right hu_le (exp_pos (-u)).1
  have hr : exp (u / 2) * exp (-u) = exp (-(u / 2)) := by
    rw [← exp_add]
    congr 1
    calc u / 2 + -u = u / 2 + -(u / 2 + u / 2) := by rw [half_add_half]
      _ = u / 2 + (-(u / 2) + -(u / 2)) := by rw [neg_add]
      _ = -(u / 2) := by rw [← add_assoc, add_neg_cancel, zero_add]
  rwa [hr] at hmul

/-- Paper p. 7 threshold lemma:
    `c2 * T * exp (-c1 * T) ≤ δ / 4` whenever `T ≥ (2 / c1) * log (4 * c2 / (δ * c1))` and `T ≥ 0`. -/
theorem c2_mul_T_exp_le {c1 c2 δ T : R} (hc1 : 0 < c1) (hc2 : 0 < c2) (hδ : 0 < δ)
    (hT0 : 0 ≤ T) (hT : (2 / c1) * log (4 * c2 / (δ * c1)) ≤ T) :
    c2 * T * exp (-(c1 * T)) ≤ δ / 4 := by
  have hu : 0 ≤ c1 * T := mul_nonneg hc1.1 hT0
  have h1 := mul_exp_neg_le hu
  -- Multiply by `c2 / c1 > 0`
  have h2 := mul_le_mul_of_nonneg_left h1 (div_pos hc2 hc1).1
  have hl : (c2 / c1) * (c1 * T * exp (-(c1 * T))) = c2 * T * exp (-(c1 * T)) := by
    show (c2 * c1.inv) * (c1 * T * exp (-(c1 * T))) = c2 * T * exp (-(c1 * T))
    rw [← mul_assoc (c2 * c1.inv), ← mul_assoc (c2 * c1.inv), mul_assoc c2 c1.inv c1,
      inv_mul_cancel hc1.2.symm, mul_one]
  rw [hl] at h2
  -- Show `-(c1 * T / 2) ≤ -log (4 * c2 / (δ * c1))`
  have hlog_le : log (4 * c2 / (δ * c1)) ≤ (c1 * T) / 2 := by
    have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
    have hmul := mul_le_mul_of_nonneg_left hT (div_pos hc1 h2pos).1
    have hcancel : (c1 / 2) * ((2 / c1) * log (4 * c2 / (δ * c1))) = log (4 * c2 / (δ * c1)) := by
      rw [← mul_assoc]
      have hprod : (c1 / 2) * (2 / c1) = 1 := by
        show (c1 * (2 : R).inv) * (2 * c1.inv) = 1
        rw [mul_assoc c1, ← mul_assoc (2 : R).inv, inv_mul_cancel h2pos.2.symm, one_mul, mul_inv_cancel hc1.2.symm]
      rw [hprod, one_mul]
    have hr : (c1 / 2) * T = (c1 * T) / 2 := by
      show (c1 * (2 : R).inv) * T = (c1 * T) * (2 : R).inv
      rw [mul_assoc, mul_comm (2 : R).inv T, ← mul_assoc]
    rwa [hcancel, hr] at hmul
  have hexp_le : exp (-((c1 * T) / 2)) ≤ (4 * c2 / (δ * c1)).inv := by
    have hpos : 0 < 4 * c2 / (δ * c1) :=
      div_pos (mul_pos (ofNat_pos (show 0 < 4 by omega)) hc2) (mul_pos hδ hc1)
    have h3 := exp_mono (neg_le_neg hlog_le)
    rw [exp_neg (log (4 * c2 / (δ * c1))), exp_log hpos] at h3
    exact h3
  have h4 := le_trans h2 (mul_le_mul_of_nonneg_left hexp_le (div_pos hc2 hc1).1)
  have hsimp : (c2 / c1) * (4 * c2 / (δ * c1)).inv = δ / 4 := by
    have h4pos : (0 : R) < 4 := ofNat_pos (show 0 < 4 by omega)
    have harg_ne : 4 * c2 / (δ * c1) ≠ 0 :=
      (div_pos (mul_pos h4pos hc2) (mul_pos hδ hc1)).2.symm
    have hcheck : (4 * c2 / (δ * c1)) * (δ / 4) = c2 / c1 := by
      show (4 * c2 * (δ * c1).inv) * (δ * (4 : R).inv) = c2 * c1.inv
      have hinv_dc : (δ * c1).inv = δ.inv * c1.inv := by
        have hp : (δ * c1) * (δ.inv * c1.inv) = 1 := by
          rw [mul_assoc, ← mul_assoc c1, mul_comm c1 δ.inv, mul_assoc δ.inv, mul_inv_cancel hc1.2.symm, mul_one, mul_inv_cancel hδ.2.symm]
        calc (δ * c1).inv = (δ * c1).inv * ((δ * c1) * (δ.inv * c1.inv)) := by rw [hp, mul_one]
          _ = δ.inv * c1.inv := by rw [← mul_assoc, inv_mul_cancel (mul_pos hδ hc1).2.symm, one_mul]
      rw [hinv_dc]
      have h1 : 4 * c2 * (δ.inv * c1.inv) = (4 * δ.inv) * (c2 * c1.inv) := by
        rw [mul_assoc 4 c2, ← mul_assoc c2 δ.inv, mul_comm c2 δ.inv, mul_assoc δ.inv c2, ← mul_assoc 4]
      have h2 : (4 * δ.inv) * (δ * (4 : R).inv) = 1 := by
        rw [mul_assoc 4, ← mul_assoc δ.inv, inv_mul_cancel hδ.2.symm, one_mul, mul_inv_cancel h4pos.2.symm]
      calc 4 * c2 * (δ.inv * c1.inv) * (δ * (4 : R).inv)
          = (4 * δ.inv) * (c2 * c1.inv) * (δ * (4 : R).inv) := by rw [h1]
        _ = ((4 * δ.inv) * (δ * (4 : R).inv)) * (c2 * c1.inv) := by
            rw [mul_assoc (4 * δ.inv), mul_comm (c2 * c1.inv), ← mul_assoc]
        _ = c2 * c1.inv := by rw [h2, one_mul]
    calc (c2 / c1) * (4 * c2 / (δ * c1)).inv
        = ((4 * c2 / (δ * c1)) * (δ / 4)) * (4 * c2 / (δ * c1)).inv := by rw [hcheck]
      _ = ((4 * c2 / (δ * c1)) * (4 * c2 / (δ * c1)).inv) * (δ / 4) := by
          rw [mul_assoc, mul_comm (δ / 4), ← mul_assoc]
      _ = δ / 4 := by rw [mul_inv_cancel harg_ne, one_mul]
  rwa [hsimp] at h4

/-- Paper p. 7 threshold lemma for first term:
    `2 * exp (-c1 * T) ≤ δ / 4` whenever `T ≥ (1 / c1) * log (8 / δ)`. -/
theorem two_exp_le {c1 δ T : R} (hc1 : 0 < c1) (hδ : 0 < δ)
    (hT : (1 / c1) * log (8 / δ) ≤ T) :
    2 * exp (-(c1 * T)) ≤ δ / 4 := by
  have hlog : log (8 / δ) ≤ c1 * T := by
    have hmul := mul_le_mul_of_nonneg_left hT hc1.1
    have hl : c1 * ((1 / c1) * log (8 / δ)) = log (8 / δ) := by
      show c1 * ((1 * c1.inv) * log (8 / δ)) = log (8 / δ)
      rw [one_mul, ← mul_assoc, mul_inv_cancel hc1.2.symm, one_mul]
    rwa [hl] at hmul
  have h8δ : 0 < 8 / δ := div_pos (ofNat_pos (show 0 < 8 by omega)) hδ
  have hexp : exp (-(c1 * T)) ≤ (8 / δ).inv := by
    have h3 := exp_mono (neg_le_neg hlog)
    rw [exp_neg (log (8 / δ)), exp_log h8δ] at h3
    exact h3
  have h2nn : (0 : R) ≤ 2 := ofNat_nonneg 2
  have h2 := mul_le_mul_of_nonneg_left hexp h2nn
  have hsimp : 2 * (8 / δ).inv = δ / 4 := by
    have h8_ne : 8 / δ ≠ 0 := h8δ.2.symm
    have h4_ne : (4 : R) ≠ 0 := (ofNat_pos (show 0 < 4 by omega)).2.symm
    have hcheck : (8 / δ) * (δ / 4) = 2 := by
      show (8 * δ.inv) * (δ * (4 : R).inv) = 2
      have h84 : (8 : R) = 2 * 4 := ofNat_mul 2 4
      rw [mul_assoc 8, ← mul_assoc δ.inv, inv_mul_cancel hδ.2.symm, one_mul, h84,
        mul_assoc 2 4, mul_inv_cancel h4_ne, mul_one]
    calc 2 * (8 / δ).inv = ((8 / δ) * (δ / 4)) * (8 / δ).inv := by rw [hcheck]
      _ = ((8 / δ) * (8 / δ).inv) * (δ / 4) := by rw [mul_assoc, mul_comm (δ / 4), ← mul_assoc]
      _ = δ / 4 := by rw [mul_inv_cancel h8_ne, one_mul]
  rwa [hsimp] at h2

/-- Repaired integer-counting lemma for Lemma 4 (fixing the paper's `2 * ⌈εT⌉` off-by-one step):
    For `0 ≤ a ≤ b` with `b - a = 2 * w` and `1 ≤ w`, the number of integers
    in `[⌈a⌉, ⌊b⌋]` is `≤ 4 * w` (in fact `≤ 2 * w + 1 ≤ 3 * w ≤ 4 * w`). -/
theorem interval_count_le {a b w : R} (ha : 0 ≤ a) (hab : a ≤ b)
    (hdiff : b - a = 2 * w) (hw : 1 ≤ w) :
    ofNat (natFloor b - natCeil a + 1) ≤ 4 * w := by
  have hb : 0 ≤ b := le_trans ha hab
  by_cases hle : natCeil a ≤ natFloor b
  · have hcast : ofNat (natFloor b - natCeil a + 1) + ofNat (natCeil a) = ofNat (natFloor b) + 1 := by
      have h1 : ofNat (natFloor b - natCeil a + 1) + ofNat (natCeil a) = ofNat ((natFloor b - natCeil a + 1) + natCeil a) :=
        (ofNat_add _ _).symm
      have h2 : ofNat (natFloor b) + 1 = ofNat (natFloor b + 1) := (ofNat_add _ 1).symm
      rw [h1, h2]; congr 1; omega
    have hfb : ofNat (natFloor b) ≤ b := natFloor_le hb
    have hca : a ≤ ofNat (natCeil a) := le_natCeil a
    have h1 : ofNat (natFloor b - natCeil a + 1) ≤ b - a + 1 := by
      have s1 : ofNat (natFloor b - natCeil a + 1) + a ≤ ofNat (natFloor b - natCeil a + 1) + ofNat (natCeil a) :=
        add_le_add_left hca _
      rw [hcast] at s1
      have s2 : ofNat (natFloor b - natCeil a + 1) + a ≤ b + 1 :=
        le_trans s1 (add_le_add_right hfb 1)
      have s3 := add_le_add_right s2 (-a)
      have hl : ofNat (natFloor b - natCeil a + 1) + a + -a = ofNat (natFloor b - natCeil a + 1) := by
        rw [add_assoc, add_neg_cancel, add_zero]
      have hr : b + 1 + -a = b - a + 1 := by
        rw [add_assoc, add_comm 1 (-a), ← add_assoc, sub_eq_add_neg]
      rwa [hl, hr] at s3
    rw [hdiff] at h1
    have h2 : 2 * w + 1 ≤ 4 * w := by
      have hw0 : 0 ≤ w := le_trans zero_lt_one.1 hw
      have h2w : 4 * w = 2 * w + (w + w) := by
        have h4 : (4 : R) = 2 + (1 + 1) := by
          have := ofNat_add 2 2; rw [ofNat_add 1 1] at this; exact this
        rw [h4, right_distrib, right_distrib, one_mul]
      rw [h2w]
      exact add_le_add_left (le_trans hw (by have := add_le_add_left hw0 w; rwa [add_zero] at this)) _
    exact le_trans h1 h2
  · have hzero : natFloor b - natCeil a = 0 := by omega
    rw [hzero, Nat.zero_add]
    have h4 : (1 : R) ≤ 4 := ofNat_le.mpr (show 1 ≤ 4 by omega)
    have h1 : 1 * 1 ≤ 4 * w := le_trans (mul_le_mul_of_nonneg_right h4 zero_lt_one.1)
      (mul_le_mul_of_nonneg_left hw (ofNat_nonneg 4))
    rwa [one_mul] at h1

end R

end EdgeConductance
