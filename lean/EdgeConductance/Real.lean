import EdgeConductance.Rat

/-!
# EdgeConductance.Real

Self-contained zero-dependency real numbers `R` constructed as Cauchy sequences
of rationals `Q` modulo equivalence. Provides:
- Ordered field operations (`+`, `-`, `*`, `inv`, `/`, `≤`, `<`)
- `abs`, `max`, `min`, `pow`, casts from `Nat`, `Int`, `Q`
- Cauchy completeness (`exists_limit`, `TendsTo`)
- Archimedean property, `natCeil`, `natFloor`, and finite sums (`natSum`, `finSum`)
-/

namespace EdgeConductance

/-- Minimal natural number satisfying a decidable predicate, given an upper bound. -/
private def natFindAux (P : Nat → Prop) [DecidablePred P] : Nat → Nat → Nat
  | 0, k => k
  | fuel + 1, k => if P k then k else natFindAux P fuel (k + 1)

private theorem natFindAux_spec (P : Nat → Prop) [DecidablePred P] :
    ∀ fuel k, (∃ m, k ≤ m ∧ m ≤ k + fuel ∧ P m) → P (natFindAux P fuel k) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k ⟨m, h1, h2, hm⟩
    have : m = k := by omega
    simpa [natFindAux, this] using hm
  | succ fuel ih =>
    intro k ⟨m, h1, h2, hm⟩
    unfold natFindAux
    by_cases hk : P k
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      apply ih (k + 1)
      refine ⟨m, ?_, by omega, hm⟩
      have : m ≠ k := fun heq => hk (heq ▸ hm)
      omega

private theorem natFindAux_min (P : Nat → Prop) [DecidablePred P] :
    ∀ fuel k m, k ≤ m → P m → natFindAux P fuel k ≤ m := by
  intro fuel
  induction fuel with
  | zero =>
    intro k m hkm _
    simpa [natFindAux] using hkm
  | succ fuel ih =>
    intro k m hkm hm
    unfold natFindAux
    by_cases hk : P k
    · simp only [hk, ↓reduceIte]; exact hkm
    · simp only [hk, ↓reduceIte]
      have hne : m ≠ k := fun heq => hk (heq ▸ hm)
      exact ih (k + 1) m (by omega) hm

/-- Classical least natural number satisfying `P`, given `∃ n, P n`. -/
noncomputable def natFind {P : Nat → Prop} (h : ∃ n, P n) : Nat :=
  letI : DecidablePred P := fun n => Classical.propDecidable (P n)
  natFindAux P (Classical.choose h) 0

theorem natFind_spec {P : Nat → Prop} (h : ∃ n, P n) : P (natFind h) := by
  unfold natFind
  letI : DecidablePred P := fun n => Classical.propDecidable (P n)
  exact natFindAux_spec P (Classical.choose h) 0
    ⟨Classical.choose h, Nat.zero_le _, by omega, Classical.choose_spec h⟩

theorem natFind_min {P : Nat → Prop} (h : ∃ n, P n) {m : Nat} (hm : P m) : natFind h ≤ m := by
  unfold natFind
  letI : DecidablePred P := fun n => Classical.propDecidable (P n)
  exact natFindAux_min P (Classical.choose h) 0 m (Nat.zero_le m) hm

/-- A Cauchy sequence of rational numbers. -/
structure CauchyQ where
  seq : Nat → Q
  isCauchy : ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Q.abs (seq m - seq n) < ε

namespace CauchyQ

def equiv (a b : CauchyQ) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → Q.abs (a.seq n - b.seq n) < ε

theorem equiv_refl (a : CauchyQ) : equiv a a := fun ε hε =>
  ⟨0, fun n _ => by
    have h0 : a.seq n - a.seq n = 0 := Q.add_neg_cancel _
    rw [h0, Q.abs_zero]; exact hε⟩

theorem equiv_symm {a b : CauchyQ} (h : equiv a b) : equiv b a := fun ε hε => by
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => by rw [Q.abs_sub_comm]; exact hN n hn⟩

theorem half_pos {ε : Q} (hε : 0 < ε) : (0 : Q) < ε / 2 := by
  have h2 : (0 : Q) < 2 := Q.ofNat_pos (show 0 < 2 by omega)
  exact Q.mul_pos hε (Q.inv_pos h2)

theorem quarter_eq_half_half (ε : Q) : ε / 4 = (ε / 2) / 2 := by
  have h22 : (2 : Q) * 2 = 4 := (Q.ofNat_mul 2 2).symm
  have h2ne : (2 : Q) ≠ 0 := (Q.ofNat_pos (show 0 < 2 by omega)).2.symm
  have h4ne : (4 : Q) ≠ 0 := (Q.ofNat_pos (show 0 < 4 by omega)).2.symm
  have hinv : (4 : Q).inv = (2 : Q).inv * (2 : Q).inv := by
    have hprod : (4 : Q) * ((2 : Q).inv * (2 : Q).inv) = 1 := by
      rw [← h22, Q.mul_assoc 2 2, ← Q.mul_assoc 2 (2 : Q).inv, Q.mul_inv_cancel h2ne, Q.one_mul, Q.mul_inv_cancel h2ne]
    calc (4 : Q).inv = (4 : Q).inv * 1 := (Q.mul_one _).symm
      _ = (4 : Q).inv * ((4 : Q) * ((2 : Q).inv * (2 : Q).inv)) := by rw [hprod]
      _ = ((4 : Q).inv * 4) * ((2 : Q).inv * (2 : Q).inv) := (Q.mul_assoc _ _ _).symm
      _ = (2 : Q).inv * (2 : Q).inv := by rw [Q.inv_mul_cancel h4ne, Q.one_mul]
  change ε * (4 : Q).inv = (ε * (2 : Q).inv) * (2 : Q).inv
  rw [hinv, Q.mul_assoc]

theorem half_add_half (ε : Q) : ε / 2 + ε / 2 = ε := by
  have h2 : (2 : Q) ≠ 0 := (Q.ofNat_pos (show 0 < 2 by omega)).2.symm
  show ε * (2 : Q).inv + ε * (2 : Q).inv = ε
  rw [← Q.left_distrib]
  have h11 : (2 : Q).inv + (2 : Q).inv = 1 := by
    have h2eq : (2 : Q) = 1 + 1 := Q.ofNat_add 1 1
    calc (2 : Q).inv + (2 : Q).inv
        = 1 * (2 : Q).inv + 1 * (2 : Q).inv := by rw [Q.one_mul]
      _ = (1 + 1) * (2 : Q).inv := (Q.right_distrib 1 1 _).symm
      _ = 2 * (2 : Q).inv := by rw [← h2eq]
      _ = 1 := Q.mul_inv_cancel h2
  rw [h11, Q.mul_one]

theorem equiv_trans {a b c : CauchyQ} (hab : equiv a b) (hbc : equiv b c) : equiv a c :=
  fun ε hε => by
    obtain ⟨N₁, hN₁⟩ := hab (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hbc (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have h1 := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hsplit : a.seq n - c.seq n = (a.seq n - b.seq n) + (b.seq n - c.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_assoc,
        ← Q.add_assoc (-b.seq n), Q.neg_add_cancel, Q.zero_add]
    rw [hsplit]
    have htri := Q.abs_add (a.seq n - b.seq n) (b.seq n - c.seq n)
    have hsum : Q.abs (a.seq n - b.seq n) + Q.abs (b.seq n - c.seq n) < ε / 2 + ε / 2 :=
      Q.lt_trans (Q.add_lt_add_right h1 _) (Q.add_lt_add_left h2 _)
    rw [half_add_half] at hsum
    exact Q.lt_of_le_of_lt htri hsum

instance setoid : Setoid CauchyQ where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

def const (q : Q) : CauchyQ where
  seq := fun _ => q
  isCauchy := fun ε hε => ⟨0, fun _ _ _ _ => by
    have : q - q = 0 := Q.add_neg_cancel q
    rw [this, Q.abs_zero]; exact hε⟩

theorem bounded (a : CauchyQ) : ∃ B : Q, 0 < B ∧ ∀ n : Nat, Q.abs (a.seq n) ≤ B := by
  obtain ⟨N, hN⟩ := a.isCauchy 1 Q.zero_lt_one
  have hpref : ∀ k : Nat, ∃ M : Q, 0 < M ∧ ∀ i ≤ k, Q.abs (a.seq i) ≤ M := by
    intro k
    induction k with
    | zero =>
      refine ⟨Q.abs (a.seq 0) + 1, Q.lt_of_le_of_lt (Q.abs_nonneg _) (by
        have := Q.add_lt_add_left Q.zero_lt_one (Q.abs (a.seq 0)); rwa [Q.add_zero] at this),
        fun i hi => by
          have : i = 0 := by omega
          rw [this]
          have := Q.add_le_add_left Q.zero_lt_one.1 (Q.abs (a.seq 0)); rwa [Q.add_zero] at this⟩
    | succ k ih =>
      obtain ⟨M, hMpos, hM⟩ := ih
      refine ⟨M + Q.abs (a.seq (k + 1)),
        Q.lt_of_lt_of_le hMpos (by
          have := Q.add_le_add_left (Q.abs_nonneg (a.seq (k + 1))) M; rwa [Q.add_zero] at this),
        fun i hi => ?_⟩
      by_cases hik : i ≤ k
      · exact Q.le_trans (hM i hik) (by
          have := Q.add_le_add_left (Q.abs_nonneg (a.seq (k + 1))) M; rwa [Q.add_zero] at this)
      · have heq : i = k + 1 := by omega
        rw [heq]
        have := Q.add_le_add_right hMpos.1 (Q.abs (a.seq (k + 1))); rwa [Q.zero_add] at this
  obtain ⟨M, hMpos, hM⟩ := hpref N
  refine ⟨M + 1, Q.lt_of_lt_of_le hMpos (by
    have := Q.add_le_add_left Q.zero_lt_one.1 M; rwa [Q.add_zero] at this), fun n => ?_⟩
  by_cases hn : n ≤ N
  · exact Q.le_trans (hM n hn) (by
      have := Q.add_le_add_left Q.zero_lt_one.1 M; rwa [Q.add_zero] at this)
  · have hge : N ≤ n := by omega
    have h1 := hN n N hge (Nat.le_refl N)
    have hsplit : a.seq n = (a.seq n - a.seq N) + a.seq N := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
    rw [hsplit]
    have htri := Q.abs_add (a.seq n - a.seq N) (a.seq N)
    exact Q.le_trans htri (by
      rw [Q.add_comm]
      exact Q.add_le_add (hM N (Nat.le_refl N)) h1.1)

def add (a b : CauchyQ) : CauchyQ where
  seq := fun n => a.seq n + b.seq n
  isCauchy := fun ε hε => by
    obtain ⟨N₁, hN₁⟩ := a.isCauchy (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := b.isCauchy (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun m n hm hn => ?_⟩
    have h1 := hN₁ m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN₂ m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hre : (a.seq m + b.seq m) - (a.seq n + b.seq n) =
        (a.seq m - a.seq n) + (b.seq m - b.seq n) := by
      rw [Q.sub_eq_add_neg, Q.neg_add, Q.sub_eq_add_neg, Q.sub_eq_add_neg]
      rw [Q.add_assoc, ← Q.add_assoc (b.seq m), Q.add_comm (b.seq m) (-a.seq n), Q.add_assoc (-a.seq n), ← Q.add_assoc]
    rw [hre]
    have hsum : Q.abs (a.seq m - a.seq n) + Q.abs (b.seq m - b.seq n) < ε / 2 + ε / 2 :=
      Q.lt_trans (Q.add_lt_add_right h1 _) (Q.add_lt_add_left h2 _)
    rw [half_add_half] at hsum
    exact Q.lt_of_le_of_lt (Q.abs_add _ _) hsum

def neg (a : CauchyQ) : CauchyQ where
  seq := fun n => -a.seq n
  isCauchy := fun ε hε => by
    obtain ⟨N, hN⟩ := a.isCauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have : -a.seq m - (-a.seq n) = -(a.seq m - a.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
    rw [this, Q.abs_neg]
    exact hN m n hm hn

private theorem mul_lt_mul_of_pos_right {x y z : Q} (h : x < y) (hz : 0 < z) : x * z < y * z := by
  have hd : 0 < y - x := by
    have := Q.add_lt_add_right h (-x); rwa [Q.add_neg_cancel] at this
  have hp := Q.mul_pos hd hz
  rw [Q.sub_eq_add_neg, Q.right_distrib, Q.neg_mul] at hp
  have := Q.add_lt_add_right hp (x * z)
  rwa [Q.zero_add, Q.add_assoc, Q.neg_add_cancel, Q.add_zero] at this

private theorem mul_lt_mul_of_pos_left {x y z : Q} (h : x < y) (hz : 0 < z) : z * x < z * y := by
  rw [Q.mul_comm z x, Q.mul_comm z y]; exact mul_lt_mul_of_pos_right h hz

def mul (a b : CauchyQ) : CauchyQ where
  seq := fun n => a.seq n * b.seq n
  isCauchy := fun ε hε => by
    obtain ⟨Ba, hBa_pos, hBa⟩ := a.bounded
    obtain ⟨Bb, hBb_pos, hBb⟩ := b.bounded
    obtain ⟨N₁, hN₁⟩ := a.isCauchy ((ε / 2) * Bb.inv) (Q.mul_pos (half_pos hε) (Q.inv_pos hBb_pos))
    obtain ⟨N₂, hN₂⟩ := b.isCauchy ((ε / 2) * Ba.inv) (Q.mul_pos (half_pos hε) (Q.inv_pos hBa_pos))
    refine ⟨max N₁ N₂, fun m n hm hn => ?_⟩
    have h1 := hN₁ m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN₂ m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hre : a.seq m * b.seq m - a.seq n * b.seq n =
        (a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.right_distrib, Q.left_distrib,
        Q.neg_mul, Q.mul_neg, Q.add_assoc, ← Q.add_assoc (-(a.seq n * b.seq m)), Q.neg_add_cancel, Q.zero_add]
    rw [hre]
    have ht1 : Q.abs ((a.seq m - a.seq n) * b.seq m) < ε / 2 := by
      rw [Q.abs_mul]
      have hle := Q.mul_le_mul_of_nonneg_left (hBb m) (Q.abs_nonneg (a.seq m - a.seq n))
      have hlt := mul_lt_mul_of_pos_right h1 hBb_pos
      rw [Q.mul_assoc, Q.inv_mul_cancel hBb_pos.2.symm, Q.mul_one] at hlt
      exact Q.lt_of_le_of_lt hle hlt
    have ht2 : Q.abs (a.seq n * (b.seq m - b.seq n)) < ε / 2 := by
      rw [Q.abs_mul]
      have hle := Q.mul_le_mul_of_nonneg_right (hBa n) (Q.abs_nonneg (b.seq m - b.seq n))
      have hlt := mul_lt_mul_of_pos_left h2 hBa_pos
      rw [Q.mul_comm (ε / 2), ← Q.mul_assoc, Q.mul_inv_cancel hBa_pos.2.symm, Q.one_mul] at hlt
      exact Q.lt_of_le_of_lt hle hlt
    have hsum : Q.abs ((a.seq m - a.seq n) * b.seq m) + Q.abs (a.seq n * (b.seq m - b.seq n)) < ε / 2 + ε / 2 :=
      Q.lt_trans (Q.add_lt_add_right ht1 _) (Q.add_lt_add_left ht2 _)
    rw [half_add_half] at hsum
    exact Q.lt_of_le_of_lt (Q.abs_add _ _) hsum

theorem bounded_away_of_not_equiv_zero {a : CauchyQ} (ha : ¬ equiv a (const 0)) :
    ∃ c : Q, 0 < c ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → c ≤ Q.abs (a.seq n) := by
  have h1 : ∃ ε : Q, 0 < ε ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ¬ Q.abs (a.seq n - 0) < ε :=
    Classical.byContradiction fun h => ha fun ε hε =>
      Classical.byContradiction fun h2 => h ⟨ε, hε, fun N =>
        Classical.byContradiction fun h3 => h2 ⟨N, fun n hn =>
          Classical.byContradiction fun h4 => h3 ⟨n, hn, h4⟩⟩⟩
  obtain ⟨ε, hε, hinf⟩ := h1
  obtain ⟨N₀, hN₀⟩ := a.isCauchy (ε / 2) (half_pos hε)
  obtain ⟨k, hk, hge⟩ := hinf N₀
  have hge' : ε ≤ Q.abs (a.seq k) := by
    have h0 : a.seq k - 0 = a.seq k := by rw [Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
    rw [h0] at hge
    exact Classical.byContradiction fun hnot => hge (Q.not_le.mp hnot)
  refine ⟨ε / 2, half_pos hε, N₀, fun n hn => ?_⟩
  have hdiff := hN₀ k n hk hn
  have htri : Q.abs (a.seq k) ≤ Q.abs (a.seq k - a.seq n) + Q.abs (a.seq n) := by
    have hsp : a.seq k = (a.seq k - a.seq n) + a.seq n := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
    have h := Q.abs_add (a.seq k - a.seq n) (a.seq n)
    rwa [← hsp] at h
  have hle : ε ≤ ε / 2 + Q.abs (a.seq n) :=
    Q.le_trans hge' (Q.le_trans htri (Q.add_le_add_right hdiff.1 _))
  have hsub := Q.add_le_add_left hle (-(ε / 2))
  have hl : -(ε / 2) + ε = ε / 2 := by
    calc -(ε / 2) + ε = -(ε / 2) + (ε / 2 + ε / 2) := by rw [half_add_half]
      _ = (-(ε / 2) + ε / 2) + ε / 2 := (Q.add_assoc _ _ _).symm
      _ = ε / 2 := by rw [Q.neg_add_cancel, Q.zero_add]
  have hr : -(ε / 2) + (ε / 2 + Q.abs (a.seq n)) = Q.abs (a.seq n) := by
    rw [← Q.add_assoc, Q.neg_add_cancel, Q.zero_add]
  rwa [hl, hr] at hsub

private theorem q_abs_inv {x : Q} (hx : x ≠ 0) : Q.abs x.inv = (Q.abs x).inv := by
  have h1 : Q.abs x * Q.abs x.inv = 1 := by
    rw [← Q.abs_mul, Q.mul_inv_cancel hx]
    unfold Q.abs; exact if_pos Q.zero_lt_one.1
  have hxabs : Q.abs x ≠ 0 := fun h0 => hx (Q.abs_eq_zero.mp h0)
  calc Q.abs x.inv = (Q.abs x).inv * (Q.abs x * Q.abs x.inv) := by
        rw [← Q.mul_assoc, Q.inv_mul_cancel hxabs, Q.one_mul]
    _ = (Q.abs x).inv * 1 := by rw [h1]
    _ = (Q.abs x).inv := Q.mul_one _

private theorem q_inv_le_inv {x y : Q} (hx : 0 < x) (hxy : x ≤ y) : y.inv ≤ x.inv := by
  have hy : 0 < y := Q.lt_of_lt_of_le hx hxy
  have h1 := Q.mul_le_mul_of_nonneg_left hxy (Q.inv_pos hx).1
  have h2 := Q.mul_le_mul_of_nonneg_right h1 (Q.inv_pos hy).1
  rw [Q.inv_mul_cancel hx.2.symm, Q.one_mul] at h2
  rw [Q.mul_assoc, Q.mul_inv_cancel hy.2.symm, Q.mul_one] at h2
  exact h2

noncomputable def inv (a : CauchyQ) : CauchyQ :=
  letI := Classical.propDecidable (equiv a (const 0))
  if h : equiv a (const 0) then const 0
  else
    let hba := bounded_away_of_not_equiv_zero h
    let c := Classical.choose hba
    let hc := (Classical.choose_spec hba).1
    let N₀ := Classical.choose (Classical.choose_spec hba).2
    let hN₀ := Classical.choose_spec (Classical.choose_spec hba).2
    { seq := fun n => (a.seq n).inv
      isCauchy := fun ε hε => by
        obtain ⟨N₁, hN₁⟩ := a.isCauchy (ε * (c * c)) (Q.mul_pos hε (Q.mul_pos hc hc))
        refine ⟨max N₀ N₁, fun m n hm hn => ?_⟩
        have hm0 := hN₀ m (Nat.le_trans (Nat.le_max_left _ _) hm)
        have hn0 := hN₀ n (Nat.le_trans (Nat.le_max_left _ _) hn)
        have hmn := hN₁ m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
        have ham : a.seq m ≠ 0 := fun hz => by
          rw [hz, Q.abs_zero] at hm0; exact (Q.lt_iff_le_not_le.mp hc).2 hm0
        have han : a.seq n ≠ 0 := fun hz => by
          rw [hz, Q.abs_zero] at hn0; exact (Q.lt_iff_le_not_le.mp hc).2 hn0
        have hdiff : (a.seq m).inv - (a.seq n).inv = (a.seq n - a.seq m) * ((a.seq m).inv * (a.seq n).inv) := by
          rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.right_distrib, Q.neg_mul]
          have t1 : a.seq n * ((a.seq m).inv * (a.seq n).inv) = (a.seq m).inv := by
            rw [Q.mul_comm (a.seq m).inv, ← Q.mul_assoc, Q.mul_inv_cancel han, Q.one_mul]
          have t2 : a.seq m * ((a.seq m).inv * (a.seq n).inv) = (a.seq n).inv := by
            rw [← Q.mul_assoc, Q.mul_inv_cancel ham, Q.one_mul]
          rw [t1, t2]
        rw [hdiff, Q.abs_mul, Q.abs_mul, Q.abs_sub_comm, q_abs_inv ham, q_abs_inv han]
        have hprod_inv : (Q.abs (a.seq m)).inv * (Q.abs (a.seq n)).inv ≤ c.inv * c.inv :=
          Q.le_trans (Q.mul_le_mul_of_nonneg_right (q_inv_le_inv hc hm0) (Q.inv_pos (Q.lt_of_lt_of_le hc hn0)).1)
            (Q.mul_le_mul_of_nonneg_left (q_inv_le_inv hc hn0) (Q.inv_pos hc).1)
        have hstep1 := Q.mul_le_mul_of_nonneg_left hprod_inv (Q.abs_nonneg (a.seq m - a.seq n))
        have hstep2 := mul_lt_mul_of_pos_right hmn (Q.mul_pos (Q.inv_pos hc) (Q.inv_pos hc))
        have hsimp : (ε * (c * c)) * (c.inv * c.inv) = ε := by
          calc (ε * (c * c)) * (c.inv * c.inv)
              = ε * ((c * c) * (c.inv * c.inv)) := Q.mul_assoc _ _ _
            _ = ε * ((c * c.inv) * (c * c.inv)) := by
                rw [Q.mul_assoc c c, ← Q.mul_assoc c c.inv, Q.mul_comm c c.inv,
                  Q.mul_assoc c.inv c, ← Q.mul_assoc c c.inv, Q.mul_comm c.inv c]
            _ = ε * (1 * 1) := by rw [Q.mul_inv_cancel hc.2.symm]
            _ = ε := by rw [Q.mul_one, Q.mul_one]
        exact Q.lt_of_le_of_lt hstep1 (hsimp ▸ hstep2) }

theorem add_resp {a₁ a₂ b₁ b₂ : CauchyQ} (ha : equiv a₁ a₂) (hb : equiv b₁ b₂) :
    equiv (add a₁ b₁) (add a₂ b₂) := fun ε hε => by
  obtain ⟨N₁, hN₁⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hb (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1 := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hre : (a₁.seq n + b₁.seq n) - (a₂.seq n + b₂.seq n) =
      (a₁.seq n - a₂.seq n) + (b₁.seq n - b₂.seq n) := by
    rw [Q.sub_eq_add_neg, Q.neg_add, Q.sub_eq_add_neg, Q.sub_eq_add_neg]
    rw [Q.add_assoc, ← Q.add_assoc (b₁.seq n), Q.add_comm (b₁.seq n) (-a₂.seq n), Q.add_assoc (-a₂.seq n), ← Q.add_assoc]
  show Q.abs ((a₁.seq n + b₁.seq n) - (a₂.seq n + b₂.seq n)) < ε
  rw [hre]
  have hsum : Q.abs (a₁.seq n - a₂.seq n) + Q.abs (b₁.seq n - b₂.seq n) < ε / 2 + ε / 2 :=
    Q.lt_trans (Q.add_lt_add_right h1 _) (Q.add_lt_add_left h2 _)
  rw [half_add_half] at hsum
  exact Q.lt_of_le_of_lt (Q.abs_add _ _) hsum

theorem neg_resp {a₁ a₂ : CauchyQ} (ha : equiv a₁ a₂) : equiv (neg a₁) (neg a₂) := fun ε hε => by
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun n hn => ?_⟩
  show Q.abs (-a₁.seq n - -a₂.seq n) < ε
  have : -a₁.seq n - -a₂.seq n = -(a₁.seq n - a₂.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
  rw [this, Q.abs_neg]
  exact hN n hn

theorem mul_resp {a₁ a₂ b₁ b₂ : CauchyQ} (ha : equiv a₁ a₂) (hb : equiv b₁ b₂) :
    equiv (mul a₁ b₁) (mul a₂ b₂) := fun ε hε => by
  obtain ⟨Ba, hBa_pos, hBa⟩ := a₂.bounded
  obtain ⟨Bb, hBb_pos, hBb⟩ := b₁.bounded
  obtain ⟨N₁, hN₁⟩ := ha ((ε / 2) * Bb.inv) (Q.mul_pos (half_pos hε) (Q.inv_pos hBb_pos))
  obtain ⟨N₂, hN₂⟩ := hb ((ε / 2) * Ba.inv) (Q.mul_pos (half_pos hε) (Q.inv_pos hBa_pos))
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1 := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
  show Q.abs (a₁.seq n * b₁.seq n - a₂.seq n * b₂.seq n) < ε
  have hre : a₁.seq n * b₁.seq n - a₂.seq n * b₂.seq n =
      (a₁.seq n - a₂.seq n) * b₁.seq n + a₂.seq n * (b₁.seq n - b₂.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.right_distrib, Q.left_distrib,
      Q.neg_mul, Q.mul_neg, Q.add_assoc, ← Q.add_assoc (-(a₂.seq n * b₁.seq n)), Q.neg_add_cancel, Q.zero_add]
  rw [hre]
  have ht1 : Q.abs ((a₁.seq n - a₂.seq n) * b₁.seq n) < ε / 2 := by
    rw [Q.abs_mul]
    have hle := Q.mul_le_mul_of_nonneg_left (hBb n) (Q.abs_nonneg (a₁.seq n - a₂.seq n))
    have hlt := mul_lt_mul_of_pos_right h1 hBb_pos
    rw [Q.mul_assoc, Q.inv_mul_cancel hBb_pos.2.symm, Q.mul_one] at hlt
    exact Q.lt_of_le_of_lt hle hlt
  have ht2 : Q.abs (a₂.seq n * (b₁.seq n - b₂.seq n)) < ε / 2 := by
    rw [Q.abs_mul]
    have hle := Q.mul_le_mul_of_nonneg_right (hBa n) (Q.abs_nonneg (b₁.seq n - b₂.seq n))
    have hlt := mul_lt_mul_of_pos_left h2 hBa_pos
    rw [Q.mul_comm (ε / 2), ← Q.mul_assoc, Q.mul_inv_cancel hBa_pos.2.symm, Q.one_mul] at hlt
    exact Q.lt_of_le_of_lt hle hlt
  have hsum : Q.abs ((a₁.seq n - a₂.seq n) * b₁.seq n) + Q.abs (a₂.seq n * (b₁.seq n - b₂.seq n)) < ε / 2 + ε / 2 :=
    Q.lt_trans (Q.add_lt_add_right ht1 _) (Q.add_lt_add_left ht2 _)
  rw [half_add_half] at hsum
  exact Q.lt_of_le_of_lt (Q.abs_add _ _) hsum

theorem inv_resp {a₁ a₂ : CauchyQ} (ha : equiv a₁ a₂) : equiv (inv a₁) (inv a₂) := by
  by_cases h1 : equiv a₁ (const 0)
  · have h2 : equiv a₂ (const 0) := equiv_trans (equiv_symm ha) h1
    unfold inv; simp [h1, h2]; exact equiv_refl _
  · have h2 : ¬ equiv a₂ (const 0) := fun h => h1 (equiv_trans ha h)
    obtain ⟨c₁, hc₁, N₁, hN₁⟩ := bounded_away_of_not_equiv_zero h1
    obtain ⟨c₂, hc₂, N₂, hN₂⟩ := bounded_away_of_not_equiv_zero h2
    intro ε hε
    obtain ⟨N₃, hN₃⟩ := ha (ε * (c₁ * c₂)) (Q.mul_pos hε (Q.mul_pos hc₁ hc₂))
    refine ⟨max (max N₁ N₂) N₃, fun n hn => ?_⟩
    have hn1 := hN₁ n (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hn)
    have hn2 := hN₂ n (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hn)
    have hn3 := hN₃ n (Nat.le_trans (Nat.le_max_right _ _) hn)
    have ha1 : a₁.seq n ≠ 0 := fun hz => by rw [hz, Q.abs_zero] at hn1; exact (Q.lt_iff_le_not_le.mp hc₁).2 hn1
    have ha2 : a₂.seq n ≠ 0 := fun hz => by rw [hz, Q.abs_zero] at hn2; exact (Q.lt_iff_le_not_le.mp hc₂).2 hn2
    have hseq1 : (inv a₁).seq n = (a₁.seq n).inv := by unfold inv; simp [h1]
    have hseq2 : (inv a₂).seq n = (a₂.seq n).inv := by unfold inv; simp [h2]
    rw [hseq1, hseq2]
    have hdiff : (a₁.seq n).inv - (a₂.seq n).inv = (a₂.seq n - a₁.seq n) * ((a₁.seq n).inv * (a₂.seq n).inv) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.right_distrib, Q.neg_mul]
      have t1 : a₂.seq n * ((a₁.seq n).inv * (a₂.seq n).inv) = (a₁.seq n).inv := by
        rw [Q.mul_comm (a₁.seq n).inv, ← Q.mul_assoc, Q.mul_inv_cancel ha2, Q.one_mul]
      have t2 : a₁.seq n * ((a₁.seq n).inv * (a₂.seq n).inv) = (a₂.seq n).inv := by
        rw [← Q.mul_assoc, Q.mul_inv_cancel ha1, Q.one_mul]
      rw [t1, t2]
    rw [hdiff, Q.abs_mul, Q.abs_mul, Q.abs_sub_comm, q_abs_inv ha1, q_abs_inv ha2]
    have hprod_inv : (Q.abs (a₁.seq n)).inv * (Q.abs (a₂.seq n)).inv ≤ c₁.inv * c₂.inv :=
      Q.le_trans (Q.mul_le_mul_of_nonneg_right (q_inv_le_inv hc₁ hn1) (Q.inv_pos (Q.lt_of_lt_of_le hc₂ hn2)).1)
        (Q.mul_le_mul_of_nonneg_left (q_inv_le_inv hc₂ hn2) (Q.inv_pos hc₁).1)
    have hstep1 := Q.mul_le_mul_of_nonneg_left hprod_inv (Q.abs_nonneg (a₁.seq n - a₂.seq n))
    have hstep2 := mul_lt_mul_of_pos_right hn3 (Q.mul_pos (Q.inv_pos hc₁) (Q.inv_pos hc₂))
    have hsimp : (ε * (c₁ * c₂)) * (c₁.inv * c₂.inv) = ε := by
      calc (ε * (c₁ * c₂)) * (c₁.inv * c₂.inv)
          = ε * ((c₁ * c₂) * (c₁.inv * c₂.inv)) := Q.mul_assoc _ _ _
        _ = ε * ((c₁ * c₁.inv) * (c₂ * c₂.inv)) := by
            rw [Q.mul_assoc c₁ c₂, ← Q.mul_assoc c₂ c₁.inv, Q.mul_comm c₂ c₁.inv,
              Q.mul_assoc c₁.inv c₂, ← Q.mul_assoc c₁ c₁.inv]
        _ = ε * (1 * 1) := by rw [Q.mul_inv_cancel hc₁.2.symm, Q.mul_inv_cancel hc₂.2.symm]
        _ = ε := by rw [Q.mul_one, Q.mul_one]
    exact Q.lt_of_le_of_lt hstep1 (hsimp ▸ hstep2)

def le (a b : CauchyQ) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → a.seq n ≤ b.seq n + ε

theorem le_resp {a₁ a₂ b₁ b₂ : CauchyQ} (ha : equiv a₁ a₂) (hb : equiv b₁ b₂) :
    le a₁ b₁ = le a₂ b₂ := by
  have dir : ∀ {x₁ x₂ y₁ y₂ : CauchyQ}, equiv x₁ x₂ → equiv y₁ y₂ → le x₁ y₁ → le x₂ y₂ :=
    fun {x₁ x₂ y₁ y₂} hx hy hle ε hε => by
      have h3 : (0 : Q) < ε / 4 := Q.mul_pos hε (Q.inv_pos (Q.ofNat_pos (show 0 < 4 by omega)))
      obtain ⟨N₁, hN₁⟩ := hx (ε / 4) h3
      obtain ⟨N₂, hN₂⟩ := hy (ε / 4) h3
      obtain ⟨N₃, hN₃⟩ := hle (ε / 2) (half_pos hε)
      refine ⟨max (max N₁ N₂) N₃, fun n hn => ?_⟩
      have h1 := (Q.abs_le.mp (hN₁ n (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hn)).1).1
      have h2 := (Q.abs_le.mp (hN₂ n (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hn)).1).2
      have hle' := hN₃ n (Nat.le_trans (Nat.le_max_right _ _) hn)
      have hx2 : x₂.seq n ≤ x₁.seq n + ε / 4 := by
        have := Q.add_le_add_left h1 (x₂.seq n + ε / 4)
        have hl : x₂.seq n + ε / 4 + -(ε / 4) = x₂.seq n := by
          rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
        have hr : x₂.seq n + ε / 4 + (x₁.seq n - x₂.seq n) = x₁.seq n + ε / 4 := by
          rw [Q.sub_eq_add_neg, Q.add_comm (x₂.seq n) (ε / 4), Q.add_assoc,
            Q.add_comm (x₂.seq n), Q.add_assoc, Q.neg_add_cancel, Q.add_zero, Q.add_comm]
        rwa [hl, hr] at this
      have hy1 : y₁.seq n ≤ y₂.seq n + ε / 4 := by
        have := Q.add_le_add_left h2 (y₂.seq n)
        have hl : y₂.seq n + (y₁.seq n - y₂.seq n) = y₁.seq n := by
          rw [Q.sub_eq_add_neg, Q.add_comm (y₁.seq n), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
        rwa [hl] at this
      have hstep := Q.le_trans hx2 (Q.le_trans (Q.add_le_add_right hle' (ε / 4))
        (Q.add_le_add_right (Q.add_le_add_right hy1 (ε / 2)) (ε / 4)))
      have hsum : y₂.seq n + ε / 4 + ε / 2 + ε / 4 = y₂.seq n + ε := by
        calc y₂.seq n + ε / 4 + ε / 2 + ε / 4
            = y₂.seq n + ((ε / 4 + ε / 4) + ε / 2) := by
              rw [Q.add_assoc, Q.add_assoc, Q.add_comm (ε / 2) (ε / 4), ← Q.add_assoc (ε / 4)]
          _ = y₂.seq n + (ε / 2 + ε / 2) := by
              rw [quarter_eq_half_half, half_add_half]
          _ = y₂.seq n + ε := by rw [half_add_half]
      rwa [hsum] at hstep
  exact propext ⟨dir ha hb, dir (equiv_symm ha) (equiv_symm hb)⟩

end CauchyQ

/-- The real numbers `R`, constructed as Cauchy sequences of rationals modulo equivalence. -/
def R : Type := Quotient CauchyQ.setoid

namespace R

def mk (a : CauchyQ) : R := Quotient.mk CauchyQ.setoid a
def ofQ (q : Q) : R := mk (CauchyQ.const q)
def ofInt (z : Int) : R := ofQ (Q.ofInt z)
def ofNat (n : Nat) : R := ofQ (Q.ofNat n)

instance : OfNat R n := ⟨ofNat n⟩
instance : Coe Nat R := ⟨ofNat⟩
instance : Coe Int R := ⟨ofInt⟩
instance : Coe Q R := ⟨ofQ⟩

def add : R → R → R := Quotient.lift₂ (fun a b => mk (CauchyQ.add a b))
  (fun _ _ _ _ ha hb => Quotient.sound (CauchyQ.add_resp ha hb))
def neg : R → R := Quotient.lift (fun a => mk (CauchyQ.neg a))
  (fun _ _ ha => Quotient.sound (CauchyQ.neg_resp ha))
def sub (a b : R) : R := add a (neg b)
def mul : R → R → R := Quotient.lift₂ (fun a b => mk (CauchyQ.mul a b))
  (fun _ _ _ _ ha hb => Quotient.sound (CauchyQ.mul_resp ha hb))
noncomputable def inv : R → R := Quotient.lift (fun a => mk (CauchyQ.inv a))
  (fun _ _ ha => Quotient.sound (CauchyQ.inv_resp ha))
noncomputable def div (a b : R) : R := mul a (inv b)

def le : R → R → Prop := Quotient.lift₂ CauchyQ.le
  (fun _ _ _ _ ha hb => CauchyQ.le_resp ha hb)
def lt (a b : R) : Prop := le a b ∧ a ≠ b

instance : Add R := ⟨add⟩
instance : Neg R := ⟨neg⟩
instance : Sub R := ⟨sub⟩
instance : Mul R := ⟨mul⟩
noncomputable instance : Div R := ⟨div⟩
instance : LE R := ⟨le⟩
instance : LT R := ⟨lt⟩

noncomputable instance : DecidableEq R := fun a b => Classical.propDecidable (a = b)
noncomputable instance : DecidableRel (· ≤ · : R → R → Prop) := fun a b => Classical.propDecidable (a ≤ b)
noncomputable instance : DecidableRel (· < · : R → R → Prop) := fun a b => Classical.propDecidable (a < b)

-- Field axioms
theorem add_comm (a b : R) : a + b = b + a := by
  refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩)
  change Q.abs ((x.seq n + y.seq n) - (y.seq n + x.seq n)) < ε
  rw [Q.add_comm (x.seq n), Q.sub_eq_add_neg, Q.add_neg_cancel, Q.abs_zero]; exact hε

theorem add_assoc (a b c : R) : (a + b) + c = a + (b + c) := by
  refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩)
  change Q.abs (((x.seq n + y.seq n) + z.seq n) - (x.seq n + (y.seq n + z.seq n))) < ε
  rw [Q.add_assoc, Q.sub_eq_add_neg, Q.add_neg_cancel, Q.abs_zero]; exact hε

theorem zero_add (a : R) : 0 + a = a := by
  refine Quotient.inductionOn a (fun x => Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩)
  change Q.abs ((0 + x.seq n) - x.seq n) < ε
  rw [Q.zero_add, Q.sub_eq_add_neg, Q.add_neg_cancel, Q.abs_zero]; exact hε

theorem add_zero (a : R) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : R) : a + (-a) = 0 := by
  refine Quotient.inductionOn a (fun x => Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩)
  change Q.abs ((x.seq n + -x.seq n) - 0) < ε
  rw [Q.add_neg_cancel, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero, Q.abs_zero]; exact hε

theorem neg_add_cancel (a : R) : (-a) + a = 0 := by rw [add_comm, add_neg_cancel]
theorem sub_eq_add_neg (a b : R) : a - b = a + (-b) := rfl
theorem sub_self (a : R) : a - a = 0 := add_neg_cancel a

theorem mul_comm (a b : R) : a * b = b * a := by
  refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩)
  change Q.abs (x.seq n * y.seq n - y.seq n * x.seq n) < ε
  rw [Q.mul_comm (x.seq n), Q.sub_eq_add_neg, Q.add_neg_cancel, Q.abs_zero]; exact hε

theorem mul_assoc (a b c : R) : (a * b) * c = a * (b * c) := by
  refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩)
  change Q.abs (x.seq n * y.seq n * z.seq n - x.seq n * (y.seq n * z.seq n)) < ε
  rw [Q.mul_assoc, Q.sub_eq_add_neg, Q.add_neg_cancel, Q.abs_zero]; exact hε

theorem one_mul (a : R) : 1 * a = a := by
  refine Quotient.inductionOn a (fun x => Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩)
  change Q.abs (1 * x.seq n - x.seq n) < ε
  rw [Q.one_mul, Q.sub_eq_add_neg, Q.add_neg_cancel, Q.abs_zero]; exact hε

theorem mul_one (a : R) : a * 1 = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : R) : 0 * a = 0 := by
  refine Quotient.inductionOn a (fun x => Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩)
  change Q.abs (0 * x.seq n - 0) < ε
  rw [Q.zero_mul, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero, Q.abs_zero]; exact hε

theorem mul_zero (a : R) : a * 0 = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (a b c : R) : a * (b + c) = a * b + a * c := by
  refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩)
  change Q.abs (x.seq n * (y.seq n + z.seq n) - (x.seq n * y.seq n + x.seq n * z.seq n)) < ε
  rw [Q.left_distrib, Q.sub_eq_add_neg, Q.add_neg_cancel, Q.abs_zero]; exact hε

theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_inv_cancel {a : R} (ha : a ≠ 0) : a * a.inv = 1 := by
  refine Quotient.inductionOn a (fun x hx => Quotient.sound ?_) ha
  have hne : ¬ CauchyQ.equiv x (CauchyQ.const 0) := fun h => hx (Quotient.sound h)
  obtain ⟨c, hc, N, hN⟩ := CauchyQ.bounded_away_of_not_equiv_zero hne
  intro ε hε
  refine ⟨N, fun n hn => ?_⟩
  have hseq : (CauchyQ.inv x).seq n = (x.seq n).inv := by unfold CauchyQ.inv; simp [hne]
  change Q.abs (x.seq n * (CauchyQ.inv x).seq n - 1) < ε
  rw [hseq]
  have hx0 : x.seq n ≠ 0 := fun hz => by
    have := hN n hn; rw [hz, Q.abs_zero] at this; exact (Q.lt_iff_le_not_le.mp hc).2 this
  rw [Q.mul_inv_cancel hx0, Q.sub_eq_add_neg, Q.add_neg_cancel, Q.abs_zero]
  exact hε

theorem inv_mul_cancel {a : R} (ha : a ≠ 0) : a.inv * a = 1 := by
  rw [mul_comm, mul_inv_cancel ha]

theorem zero_ne_one : (0 : R) ≠ 1 := by
  intro h
  have h' : CauchyQ.equiv (CauchyQ.const 0) (CauchyQ.const 1) := Quotient.exact h
  obtain ⟨N, hN⟩ := h' 1 Q.zero_lt_one
  have h1 : Q.abs ((0 : Q) - 1) < 1 := hN N (Nat.le_refl N)
  have h2 : Q.abs ((0 : Q) - 1) = 1 := by
    rw [Q.sub_eq_add_neg, Q.zero_add, Q.abs_neg]
    unfold Q.abs; exact if_pos Q.zero_lt_one.1
  rw [h2] at h1
  exact h1.2 rfl

theorem neg_zero : -(0 : R) = 0 := by have := add_neg_cancel (0 : R); rwa [zero_add] at this

theorem neg_neg (a : R) : -(-a) = a := by
  calc -(-a) = -(-a) + ((-a) + a) := by rw [neg_add_cancel, add_zero]
    _ = (-(-a) + (-a)) + a := (add_assoc _ _ _).symm
    _ = a := by rw [neg_add_cancel, zero_add]

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  have h : (-a) * b + a * b = 0 := by rw [← right_distrib, neg_add_cancel, zero_mul]
  calc (-a) * b = (-a) * b + (a * b + -(a * b)) := by rw [add_neg_cancel, add_zero]
    _ = ((-a) * b + a * b) + -(a * b) := (add_assoc _ _ _).symm
    _ = -(a * b) := by rw [h, zero_add]

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by rw [mul_comm, neg_mul, mul_comm]

theorem neg_add (a b : R) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    rw [add_assoc, ← add_assoc b, add_comm b (-a), add_assoc (-a), ← add_assoc,
      add_neg_cancel, add_neg_cancel, add_zero]
  calc -(a + b) = -(a + b) + ((a + b) + (-a + -b)) := by rw [h, add_zero]
    _ = (-(a + b) + (a + b)) + (-a + -b) := (add_assoc _ _ _).symm
    _ = -a + -b := by rw [neg_add_cancel, zero_add]

theorem mul_div_cancel {a b : R} (hb : b ≠ 0) : a / b * b = a := by
  show a * b.inv * b = a; rw [mul_assoc, inv_mul_cancel hb, mul_one]

theorem div_mul_cancel {a b : R} (hb : b ≠ 0) : a * b / b = a := by
  show a * b * b.inv = a; rw [mul_assoc, mul_inv_cancel hb, mul_one]

-- Order axioms
theorem le_refl (a : R) : a ≤ a := by
  refine Quotient.inductionOn a (fun x ε hε => ⟨0, fun n _ => ?_⟩)
  have := Q.add_le_add_left hε.1 (x.seq n); rwa [Q.add_zero] at this

theorem le_trans {a b c : R} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  refine Quotient.inductionOn₃ a b c (fun x y z h1 h2 ε hε => ?_) hab hbc
  obtain ⟨N₁, hN₁⟩ := h1 (ε / 2) (CauchyQ.half_pos hε)
  obtain ⟨N₂, hN₂⟩ := h2 (ε / 2) (CauchyQ.half_pos hε)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have l1 := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have l2 := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have := Q.le_trans l1 (Q.add_le_add_right l2 (ε / 2))
  rwa [Q.add_assoc, CauchyQ.half_add_half] at this

theorem le_antisymm {a b : R} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  refine Quotient.inductionOn₂ a b (fun x y h1 h2 => Quotient.sound fun ε hε => ?_) hab hba
  obtain ⟨N₁, hN₁⟩ := h1 (ε / 2) (CauchyQ.half_pos hε)
  obtain ⟨N₂, hN₂⟩ := h2 (ε / 2) (CauchyQ.half_pos hε)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have l1 := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have l2 := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hle : Q.abs (x.seq n - y.seq n) ≤ ε / 2 := by
    rw [Q.abs_le]
    constructor
    · have := Q.add_le_add_right l2 (-y.seq n + -(ε / 2))
      have hl : y.seq n + (-y.seq n + -(ε / 2)) = -(ε / 2) := by
        rw [← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
      have hr : x.seq n + ε / 2 + (-y.seq n + -(ε / 2)) = x.seq n - y.seq n := by
        rw [Q.sub_eq_add_neg, Q.add_assoc (x.seq n), Q.add_comm (ε / 2), Q.add_assoc (-y.seq n),
          Q.add_comm (-(ε / 2)), Q.add_neg_cancel, Q.add_zero]
      rwa [hl, hr] at this
    · have := Q.add_le_add_right l1 (-y.seq n)
      have hr : y.seq n + ε / 2 + -y.seq n = ε / 2 := by
        rw [Q.add_comm (y.seq n), Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
      rwa [hr] at this
  have hhalf_lt : ε / 2 < ε := by
    have := Q.add_lt_add_left (CauchyQ.half_pos hε) (ε / 2)
    rwa [Q.add_zero, CauchyQ.half_add_half] at this
  exact Q.lt_of_le_of_lt hle hhalf_lt

theorem le_total (a b : R) : a ≤ b ∨ b ≤ a := by
  refine Quotient.inductionOn₂ a b (fun x y => ?_)
  by_cases h : CauchyQ.le x y
  · exact Or.inl h
  · right
    have hnot : ∃ δ : Q, 0 < δ ∧ ∀ N : Nat, ∃ k : Nat, N ≤ k ∧ ¬ x.seq k ≤ y.seq k + δ :=
      Classical.byContradiction fun hn => h fun δ hδ =>
        Classical.byContradiction fun h2 => hn ⟨δ, hδ, fun N =>
          Classical.byContradiction fun h3 => h2 ⟨N, fun n hn' =>
            Classical.byContradiction fun h4 => h3 ⟨n, hn', h4⟩⟩⟩
    obtain ⟨δ, hδ, hinf⟩ := hnot
    intro ε hε
    obtain ⟨Nx, hNx⟩ := x.isCauchy (ε / 2) (CauchyQ.half_pos hε)
    obtain ⟨Ny, hNy⟩ := y.isCauchy (ε / 2) (CauchyQ.half_pos hε)
    obtain ⟨k, hk, hgt⟩ := hinf (max Nx Ny)
    have hlt : y.seq k + δ < x.seq k := Q.not_le.mp hgt
    have hyx : y.seq k ≤ x.seq k := Q.le_trans (by
      have := Q.add_le_add_left hδ.1 (y.seq k); rwa [Q.add_zero] at this) hlt.1
    refine ⟨max Nx Ny, fun n hn => ?_⟩
    have hx := (Q.abs_le.mp (hNx k n (Nat.le_trans (Nat.le_max_left _ _) hk) (Nat.le_trans (Nat.le_max_left _ _) hn)).1).2
    have hy := (Q.abs_le.mp (hNy n k (Nat.le_trans (Nat.le_max_right _ _) hn) (Nat.le_trans (Nat.le_max_right _ _) hk)).1).2
    have s1 : y.seq n ≤ y.seq k + ε / 2 := by
      have := Q.add_le_add_right hy (y.seq k)
      rwa [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero, Q.add_comm (ε / 2)] at this
    have s2 : x.seq k ≤ x.seq n + ε / 2 := by
      have := Q.add_le_add_right hx (x.seq n)
      rwa [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero, Q.add_comm (ε / 2)] at this
    have s3 := Q.le_trans s1 (Q.le_trans (Q.add_le_add_right hyx (ε / 2)) (Q.add_le_add_right s2 (ε / 2)))
    rwa [Q.add_assoc, CauchyQ.half_add_half] at s3

theorem add_le_add_left {a b : R} (h : a ≤ b) (c : R) : c + a ≤ c + b := by
  refine Quotient.inductionOn₃ a b c (fun x y z hxy ε hε => ?_) h
  obtain ⟨N, hN⟩ := hxy ε hε
  refine ⟨N, fun n hn => ?_⟩
  change z.seq n + x.seq n ≤ z.seq n + y.seq n + ε
  rw [Q.add_assoc]
  exact Q.add_le_add_left (hN n hn) (z.seq n)

theorem add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]; exact add_le_add_left h c

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem mul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  refine Quotient.inductionOn₂ a b (fun x y hx hy ε hε => ?_) ha hb
  obtain ⟨Ba, hBa_pos, hBa⟩ := x.bounded
  obtain ⟨Bb, hBb_pos, hBb⟩ := y.bounded
  have hden : 0 < Ba + Bb + 1 :=
    Q.lt_of_lt_of_le (Q.lt_trans hBa_pos (by
      have := Q.add_lt_add_left hBb_pos Ba; rwa [Q.add_zero] at this))
      (by have := Q.add_le_add_left Q.zero_lt_one.1 (Ba + Bb); rwa [Q.add_zero] at this)
  let δ : Q := if ε * (Ba + Bb + 1).inv ≤ 1 then ε * (Ba + Bb + 1).inv else 1
  have hδpos : 0 < δ := by
    dsimp [δ]; split
    · exact Q.mul_pos hε (Q.inv_pos hden)
    · exact Q.zero_lt_one
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]; split
    · assumption
    · exact Q.le_refl 1
  have hδe : δ ≤ ε * (Ba + Bb + 1).inv := by
    dsimp [δ]; split
    · exact Q.le_refl _
    · rename_i h; exact (Q.not_le.mp h).1
  obtain ⟨N₁, hN₁⟩ := hx δ hδpos
  obtain ⟨N₂, hN₂⟩ := hy δ hδpos
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hx' : (0 : Q) ≤ x.seq n + δ := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hy' : (0 : Q) ≤ y.seq n + δ := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hprod : (0 : Q) ≤ (x.seq n + δ) * (y.seq n + δ) := Q.mul_nonneg hx' hy'
  have hexp : (x.seq n + δ) * (y.seq n + δ) = x.seq n * y.seq n + δ * (x.seq n + y.seq n + δ) := by
    rw [Q.left_distrib, Q.right_distrib, Q.right_distrib, Q.left_distrib, Q.left_distrib]
    rw [Q.mul_comm (x.seq n) δ, Q.add_assoc, Q.add_assoc]
    congr 1
    rw [← Q.add_assoc (δ * y.seq n), Q.add_comm (δ * y.seq n) (δ * x.seq n), Q.add_assoc]
  rw [hexp] at hprod
  have hsum_le : x.seq n + y.seq n + δ ≤ Ba + Bb + 1 :=
    Q.add_le_add (Q.add_le_add (Q.le_trans (Q.le_abs_self _) (hBa n)) (Q.le_trans (Q.le_abs_self _) (hBb n))) hδ1
  have hterm : δ * (x.seq n + y.seq n + δ) ≤ ε := by
    have h1 := Q.mul_le_mul_of_nonneg_left hsum_le hδpos.1
    have h2 := Q.mul_le_mul_of_nonneg_right hδe hden.1
    rw [Q.mul_assoc, Q.inv_mul_cancel hden.2.symm, Q.mul_one] at h2
    exact Q.le_trans h1 h2
  change (0 : Q) ≤ x.seq n * y.seq n + ε
  exact Q.le_trans hprod (Q.add_le_add_left hterm (x.seq n * y.seq n))

-- Derived ordered-field lemmas
theorem neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_right (add_le_add_left h (-b)) (-a)
  rw [neg_add_cancel, zero_add, add_assoc, add_neg_cancel, add_zero] at h1
  exact h1

theorem sub_nonneg {a b : R} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have := add_le_add_right h b
    rwa [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at this
  · intro h
    have := add_le_add_right h (-b)
    rwa [add_neg_cancel] at this

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h1 : 0 ≤ c * (b - a) := mul_nonneg hc (sub_nonneg.mpr h)
  rw [sub_eq_add_neg, left_distrib, mul_neg] at h1
  exact sub_nonneg.mp h1

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem lt_iff_le_not_le {a b : R} : a < b ↔ a ≤ b ∧ ¬ b ≤ a := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h3 => h2 (le_antisymm h1 h3)⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun heq => h2 (heq ▸ le_refl a)⟩

theorem not_le {a b : R} : ¬ a ≤ b ↔ b < a := by
  rw [lt_iff_le_not_le]
  exact ⟨fun h => ⟨(le_total a b).resolve_left h, h⟩, fun ⟨_, h⟩ => h⟩

theorem not_lt {a b : R} : ¬ a < b ↔ b ≤ a := by
  rw [← not_le]; exact Classical.not_not

theorem lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c := by
  rw [lt_iff_le_not_le] at *
  exact ⟨le_trans h1.1 h2.1, fun hca => h1.2 (le_trans h2.1 hca)⟩

theorem lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [lt_iff_le_not_le] at *
  exact ⟨le_trans h1 h2.1, fun hca => h2.2 (le_trans hca h1)⟩

theorem lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff_le_not_le] at *
  exact ⟨le_trans h1.1 h2, fun hca => h1.2 (le_trans h2 hca)⟩

instance : Trans (· ≤ · : R → R → Prop) (· ≤ ·) (· ≤ ·) := ⟨fun h1 h2 => le_trans h1 h2⟩
instance : Trans (· < · : R → R → Prop) (· < ·) (· < ·) := ⟨fun h1 h2 => lt_trans h1 h2⟩
instance : Trans (· ≤ · : R → R → Prop) (· < ·) (· < ·) := ⟨fun h1 h2 => lt_of_le_of_lt h1 h2⟩
instance : Trans (· < · : R → R → Prop) (· ≤ ·) (· < ·) := ⟨fun h1 h2 => lt_of_lt_of_le h1 h2⟩

theorem add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  refine ⟨add_le_add_left h.1 c, fun heq => h.2 ?_⟩
  have := congrArg ((-c) + ·) heq
  simp only at this
  rwa [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at this

theorem add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]; exact add_lt_add_left h c

theorem sub_pos {a b : R} : 0 < a - b ↔ b < a := by
  constructor
  · intro h
    have := add_lt_add_right h b
    rwa [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at this
  · intro h
    have := add_lt_add_right h (-b)
    rwa [add_neg_cancel] at this

theorem mul_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨mul_nonneg ha.1 hb.1, fun heq => ?_⟩
  have h1 : a.inv * (a * b) = 0 := by rw [← heq, mul_zero]
  rw [← mul_assoc, inv_mul_cancel ha.2.symm, one_mul] at h1
  exact hb.2 h1.symm

theorem zero_lt_one : (0 : R) < 1 := by
  refine ⟨fun ε hε => ⟨0, fun _ _ => ?_⟩, zero_ne_one⟩
  change (0 : Q) ≤ 1 + ε
  exact Q.le_trans Q.zero_lt_one.1 (by have := Q.add_le_add_left hε.1 1; rwa [Q.add_zero] at this)

theorem inv_pos {a : R} (ha : 0 < a) : 0 < a.inv := by
  rcases le_total 0 a.inv with h | h
  · refine ⟨h, fun h0 => ?_⟩
    have := mul_inv_cancel ha.2.symm
    rw [← h0, mul_zero] at this; exact zero_ne_one this
  · have hmul : a * a.inv ≤ a * 0 := mul_le_mul_of_nonneg_left h ha.1
    rw [mul_inv_cancel ha.2.symm, mul_zero] at hmul
    exact absurd hmul (lt_iff_le_not_le.mp zero_lt_one).2

theorem div_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := mul_pos ha (inv_pos hb)

theorem inv_zero : (0 : R).inv = 0 := by
  apply Quotient.sound
  unfold CauchyQ.inv
  have h : CauchyQ.equiv (CauchyQ.const (Q.ofNat 0)) (CauchyQ.const 0) := CauchyQ.equiv_refl _
  rw [dif_pos h]
  exact CauchyQ.equiv_refl _

theorem div_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := by
  by_cases h0 : b = 0
  · subst h0
    show 0 ≤ a * (0 : R).inv; rw [inv_zero, mul_zero]; exact le_refl 0
  · exact mul_nonneg ha (inv_pos ⟨hb, fun heq => h0 heq.symm⟩).1

theorem mul_lt_mul_of_pos_left {a b c : R} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have hp := mul_pos hc (sub_pos.mpr h)
  rw [sub_eq_add_neg, left_distrib, mul_neg] at hp
  exact sub_pos.mp hp

theorem mul_lt_mul_of_pos_right {a b c : R} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left h hc

theorem div_le_div_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c := by
  by_cases h0 : c = 0
  · subst h0
    show a * (0 : R).inv ≤ b * (0 : R).inv; rw [inv_zero, mul_zero, mul_zero]; exact le_refl 0
  · exact mul_le_mul_of_nonneg_right h (inv_pos ⟨hc, fun heq => h0 heq.symm⟩).1

theorem le_div_iff {a b c : R} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_right h hc.1
    rwa [mul_div_cancel hc.2.symm] at this
  · intro h
    have := mul_le_mul_of_nonneg_right h (inv_pos hc).1
    rwa [mul_assoc, mul_inv_cancel hc.2.symm, mul_one] at this

theorem div_le_iff {a b c : R} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_right h hc.1
    rwa [mul_div_cancel hc.2.symm] at this
  · intro h
    have := mul_le_mul_of_nonneg_right h (inv_pos hc).1
    rwa [mul_assoc, mul_inv_cancel hc.2.symm, mul_one] at this

theorem inv_le_inv {a b : R} (ha : 0 < a) (hab : a ≤ b) : b.inv ≤ a.inv := by
  have hb := lt_of_lt_of_le ha hab
  have h1 := mul_le_mul_of_nonneg_left hab (inv_pos ha).1
  have h2 := mul_le_mul_of_nonneg_right h1 (inv_pos hb).1
  rw [inv_mul_cancel ha.2.symm, one_mul, mul_assoc, mul_inv_cancel hb.2.symm, mul_one] at h2
  exact h2

-- Homomorphisms from Q and Nat
theorem ofQ_add (p q : Q) : ofQ (p + q) = ofQ p + ofQ q :=
  Quotient.sound (CauchyQ.equiv_refl _)
theorem ofQ_neg (p : Q) : ofQ (-p) = -ofQ p :=
  Quotient.sound (CauchyQ.equiv_refl _)
theorem ofQ_mul (p q : Q) : ofQ (p * q) = ofQ p * ofQ q :=
  Quotient.sound (CauchyQ.equiv_refl _)
theorem ofQ_le {p q : Q} : ofQ p ≤ ofQ q ↔ p ≤ q := by
  constructor
  · intro h
    exact Classical.byContradiction fun hnot => by
      have hlt : q < p := Q.not_le.mp hnot
      have hdiff : 0 < p - q := by
        have := Q.add_lt_add_right hlt (-q); rwa [Q.add_neg_cancel] at this
      obtain ⟨N, hN⟩ := h ((p - q) / 2) (CauchyQ.half_pos hdiff)
      have h1 : p ≤ q + (p - q) / 2 := hN N (Nat.le_refl N)
      have h2 : p - q ≤ (p - q) / 2 := by
        have := Q.add_le_add_right h1 (-q)
        have hr : q + (p - q) / 2 + -q = (p - q) / 2 := by
          rw [Q.add_comm q, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
        rwa [hr] at this
      have h3 : (p - q) / 2 < p - q := by
        have := Q.add_lt_add_left (CauchyQ.half_pos hdiff) ((p - q) / 2)
        rwa [Q.add_zero, CauchyQ.half_add_half] at this
      exact (Q.lt_iff_le_not_le.mp h3).2 h2
  · intro h ε hε
    exact ⟨0, fun _ _ => Q.le_trans h (by have := Q.add_le_add_left hε.1 q; rwa [Q.add_zero] at this)⟩

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  unfold ofNat; rw [Q.ofNat_add, ofQ_add]
theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  unfold ofNat; rw [Q.ofNat_mul, ofQ_mul]
theorem ofNat_le {m n : Nat} : ofNat m ≤ ofNat n ↔ m ≤ n := by
  unfold ofNat; rw [ofQ_le, Q.ofNat_le]
theorem ofNat_pos {n : Nat} (h : 0 < n) : (0 : R) < ofNat n := by
  refine ⟨ofNat_le.mpr (Nat.zero_le n), fun heq => ?_⟩
  have h1 : ofNat n ≤ ofNat 0 := heq ▸ le_refl _
  have := ofNat_le.mp h1; omega
theorem ofNat_nonneg (n : Nat) : (0 : R) ≤ ofNat n := ofNat_le.mpr (Nat.zero_le n)

theorem half_add_half (x : R) : x / 2 + x / 2 = x := by
  have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
  show x * (2 : R).inv + x * (2 : R).inv = x
  rw [← left_distrib]
  have h2eq : (2 : R) = 1 + 1 := ofNat_add 1 1
  have h11 : (2 : R).inv + (2 : R).inv = 1 := by
    calc (2 : R).inv + (2 : R).inv = (1 + 1) * (2 : R).inv := by rw [right_distrib, one_mul]
      _ = 2 * (2 : R).inv := by rw [← h2eq]
      _ = 1 := mul_inv_cancel h2pos.2.symm
  rw [h11, mul_one]

-- abs, max, min, pow
noncomputable def abs (a : R) : R := if 0 ≤ a then a else -a
noncomputable def rmax (a b : R) : R := if a ≤ b then b else a
noncomputable def rmin (a b : R) : R := if a ≤ b then a else b

theorem abs_nonneg (a : R) : 0 ≤ abs a := by
  unfold abs; split
  · assumption
  · rename_i h; have := neg_le_neg (not_le.mp h).1; rwa [neg_zero] at this

theorem abs_neg (a : R) : abs (-a) = abs a := by
  unfold abs
  by_cases h1 : 0 ≤ -a <;> by_cases h2 : 0 ≤ a
  · simp only [h1, h2, ↓reduceIte]
    have h3 : a ≤ 0 := by have := neg_le_neg h1; rwa [neg_neg, neg_zero] at this
    rw [le_antisymm h3 h2, neg_zero]
  · simp [h1, h2]
  · simp [h1, h2, neg_neg]
  · exfalso; exact h1 (by have := neg_le_neg (not_le.mp h2).1; rwa [neg_zero] at this)

theorem le_abs_self (a : R) : a ≤ abs a := by
  unfold abs; split
  · exact le_refl a
  · rename_i h
    have hlt := not_le.mp h
    exact le_trans hlt.1 (by have := neg_le_neg hlt.1; rwa [neg_zero] at this)

theorem neg_le_abs_self (a : R) : -a ≤ abs a := by rw [← abs_neg]; exact le_abs_self (-a)

theorem abs_le {a b : R} : abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_abs_self a) h⟩
    have := neg_le_neg (le_trans (neg_le_abs_self a) h); rwa [neg_neg] at this
  · rintro ⟨h1, h2⟩
    unfold abs; split
    · exact h2
    · have := neg_le_neg h1; rwa [neg_neg] at this

theorem abs_of_nonneg {a : R} (ha : 0 ≤ a) : abs a = a := if_pos ha

theorem abs_add (a b : R) : abs (a + b) ≤ abs a + abs b := by
  rw [abs_le]
  refine ⟨?_, add_le_add (le_abs_self a) (le_abs_self b)⟩
  rw [neg_add]
  exact add_le_add (by have := neg_le_neg (neg_le_abs_self a); rwa [neg_neg] at this)
    (by have := neg_le_neg (neg_le_abs_self b); rwa [neg_neg] at this)

theorem abs_sub_comm (a b : R) : abs (a - b) = abs (b - a) := by
  have : a - b = -(b - a) := by rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
  rw [this, abs_neg]

theorem abs_mul (a b : R) : abs (a * b) = abs a * abs b := by
  unfold abs
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · simp [ha, hb, mul_nonneg ha hb]
  · have hbn : 0 ≤ -b := by have := neg_le_neg (not_le.mp hb).1; rwa [neg_zero] at this
    have hab : a * b ≤ 0 := by
      have := mul_nonneg ha hbn; rw [mul_neg] at this
      have := neg_le_neg this; rwa [neg_neg, neg_zero] at this
    simp only [ha, hb, ↓reduceIte]
    split
    · rename_i h; rw [le_antisymm hab h, mul_neg, le_antisymm hab h, neg_zero]
    · rw [mul_neg]
  · have han : 0 ≤ -a := by have := neg_le_neg (not_le.mp ha).1; rwa [neg_zero] at this
    have hab : a * b ≤ 0 := by
      have := mul_nonneg han hb; rw [neg_mul] at this
      have := neg_le_neg this; rwa [neg_neg, neg_zero] at this
    simp only [ha, hb, ↓reduceIte]
    split
    · rename_i h; rw [le_antisymm hab h, neg_mul, le_antisymm hab h, neg_zero]
    · rw [neg_mul]
  · have han : 0 ≤ -a := by have := neg_le_neg (not_le.mp ha).1; rwa [neg_zero] at this
    have hbn : 0 ≤ -b := by have := neg_le_neg (not_le.mp hb).1; rwa [neg_zero] at this
    have hab : 0 ≤ a * b := by have := mul_nonneg han hbn; rwa [neg_mul, mul_neg, neg_neg] at this
    simp only [ha, hb, hab, ↓reduceIte]; rw [neg_mul, mul_neg, neg_neg]

theorem abs_zero : abs 0 = 0 := if_pos (le_refl 0)

theorem abs_eq_zero {a : R} : abs a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h1 : abs a ≤ 0 := by rw [h]; exact le_refl 0
    have h2 := abs_le.mp h1
    rw [neg_zero] at h2
    exact le_antisymm h2.2 h2.1
  · intro h; rw [h, abs_zero]

theorem le_rmax_left (a b : R) : a ≤ rmax a b := by
  unfold rmax; split
  · assumption
  · exact le_refl a

theorem le_rmax_right (a b : R) : b ≤ rmax a b := by
  unfold rmax; split
  · exact le_refl b
  · rename_i h; exact (not_le.mp h).1

theorem rmax_le {a b c : R} (ha : a ≤ c) (hb : b ≤ c) : rmax a b ≤ c := by
  unfold rmax; split <;> assumption

theorem rmin_le_left (a b : R) : rmin a b ≤ a := by
  unfold rmin; split
  · exact le_refl a
  · rename_i h; exact (not_le.mp h).1

theorem rmin_le_right (a b : R) : rmin a b ≤ b := by
  unfold rmin; split
  · assumption
  · exact le_refl b

def pow (a : R) : Nat → R
  | 0 => 1
  | n + 1 => pow a n * a

instance : HPow R Nat R := ⟨pow⟩

theorem pow_zero (a : R) : a ^ (0 : Nat) = 1 := rfl
theorem pow_succ (a : R) (n : Nat) : a ^ (n + 1) = a ^ n * a := rfl
theorem pow_nonneg {a : R} (ha : 0 ≤ a) (n : Nat) : 0 ≤ a ^ n := by
  induction n with
  | zero => exact zero_lt_one.1
  | succ n ih => exact mul_nonneg ih ha
theorem pow_pos {a : R} (ha : 0 < a) (n : Nat) : 0 < a ^ n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact mul_pos ih ha
theorem abs_pow (a : R) (n : Nat) : abs (a ^ n) = (abs a) ^ n := by
  induction n with
  | zero => exact abs_of_nonneg zero_lt_one.1
  | succ n ih => rw [pow_succ, pow_succ, abs_mul, ih]
theorem mul_pow (a b : R) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, mul_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, ih]
    rw [mul_assoc, ← mul_assoc (b ^ n), mul_comm (b ^ n) a, mul_assoc a, ← mul_assoc]
theorem pow_add (a : R) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ n ih => rw [Nat.add_succ, pow_succ, pow_succ, ih, mul_assoc]

-- Archimedean property & rational density
theorem exists_nat_gt (x : R) : ∃ n : Nat, x < ofNat n := by
  refine Quotient.inductionOn x (fun a => ?_)
  obtain ⟨B, _, hB⟩ := a.bounded
  obtain ⟨n, hn⟩ := Q.exists_nat_gt (B + 1)
  refine ⟨n, ?_⟩
  have hle : mk a ≤ ofQ (B + 1) := fun ε hε => ⟨0, fun k _ =>
    Q.le_trans (Q.le_trans (Q.le_abs_self _) (hB k))
      (Q.le_trans (by have := Q.add_le_add_left Q.zero_lt_one.1 B; rwa [Q.add_zero] at this)
        (by have := Q.add_le_add_left hε.1 (B + 1); rwa [Q.add_zero] at this))⟩
  have hlt : ofQ (B + 1) < ofNat n := by
    rw [lt_iff_le_not_le]
    exact ⟨ofQ_le.mpr hn.1, fun h => (Q.lt_iff_le_not_le.mp hn).2 (ofQ_le.mp h)⟩
  exact lt_of_le_of_lt hle hlt

theorem exists_Q_close (x : R) {ε : Q} (hε : 0 < ε) : ∃ q : Q, abs (x - ofQ q) < ofQ ε := by
  refine Quotient.inductionOn x (fun a => ?_)
  obtain ⟨N, hN⟩ := a.isCauchy (ε / 2) (CauchyQ.half_pos hε)
  refine ⟨a.seq N, ?_⟩
  have hle : abs (mk a - ofQ (a.seq N)) ≤ ofQ (ε / 2) := by
    rw [abs_le]
    constructor
    · show CauchyQ.le (CauchyQ.neg (CauchyQ.const (ε / 2))) (CauchyQ.add a (CauchyQ.neg (CauchyQ.const (a.seq N))))
      intro δ hδ
      refine ⟨N, fun n hn => ?_⟩
      have h1 := (Q.abs_le.mp (hN n N hn (Nat.le_refl N)).1).1
      change -(ε / 2) ≤ (a.seq n + -a.seq N) + δ
      exact Q.le_trans h1 (by have := Q.add_le_add_left hδ.1 (a.seq n - a.seq N); rwa [Q.add_zero] at this)
    · show CauchyQ.le (CauchyQ.add a (CauchyQ.neg (CauchyQ.const (a.seq N)))) (CauchyQ.const (ε / 2))
      intro δ hδ
      refine ⟨N, fun n hn => ?_⟩
      have h1 := (Q.abs_le.mp (hN n N hn (Nat.le_refl N)).1).2
      change a.seq n + -a.seq N ≤ ε / 2 + δ
      exact Q.le_trans h1 (by have := Q.add_le_add_left hδ.1 (ε / 2); rwa [Q.add_zero] at this)
  have hhalf : ofQ (ε / 2) < ofQ ε := by
    rw [lt_iff_le_not_le]
    have hlt : ε / 2 < ε := by
      have := Q.add_lt_add_left (CauchyQ.half_pos hε) (ε / 2)
      rwa [Q.add_zero, CauchyQ.half_add_half] at this
    exact ⟨ofQ_le.mpr hlt.1, fun h => (Q.lt_iff_le_not_le.mp hlt).2 (ofQ_le.mp h)⟩
  exact lt_of_le_of_lt hle hhalf

/-- Cauchy sequences and limits in `R`. -/
def IsCauchyR (f : Nat → R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → abs (f m - f n) < ε

def TendsTo (f : Nat → R) (L : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → abs (f n - L) < ε

theorem exists_inv_nat_lt {ε : R} (hε : 0 < ε) : ∃ N : Nat, 0 < N ∧ (ofNat N).inv < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt ε.inv
  have hpos : 0 < N := Classical.byContradiction fun h0 => by
    have hN0 : N = 0 := by omega
    rw [hN0] at hN
    exact (lt_iff_le_not_le.mp (lt_trans (inv_pos hε) hN)).2 (le_refl 0)
  refine ⟨N, hpos, ?_⟩
  have hNpos := ofNat_pos hpos
  have h1 := mul_lt_mul_of_pos_right hN (mul_pos hε (inv_pos hNpos))
  have hl : ε.inv * (ε * (ofNat N).inv) = (ofNat N).inv := by
    rw [← mul_assoc, inv_mul_cancel hε.2.symm, one_mul]
  have hr : ofNat N * (ε * (ofNat N).inv) = ε := by
    rw [mul_comm ε, ← mul_assoc, mul_inv_cancel hNpos.2.symm, one_mul]
  rwa [hl, hr] at h1

theorem exists_limit {f : Nat → R} (hf : IsCauchyR f) : ∃ L : R, TendsTo f L := by
  have hq : ∀ n : Nat, ∃ q : Q, abs (f n - ofQ q) < ofQ (Q.ofNat (n + 1)).inv :=
    fun n => exists_Q_close (f n) (Q.inv_pos (Q.ofNat_pos (show 0 < n + 1 by omega)))
  let q : Nat → Q := fun n => Classical.choose (hq n)
  have hq_spec : ∀ n : Nat, abs (f n - ofQ (q n)) < ofQ (Q.ofNat (n + 1)).inv :=
    fun n => Classical.choose_spec (hq n)
  have hq_cauchy : ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Q.abs (q m - q n) < ε := by
    intro ε hε
    have hε3 : (0 : Q) < ε / 4 := Q.mul_pos hε (Q.inv_pos (Q.ofNat_pos (show 0 < 4 by omega)))
    obtain ⟨N₁, hN₁_pos, hN₁⟩ := Q.exists_inv_nat_lt hε3
    have hε2 : (0 : R) < ofQ (ε / 2) := by
      rw [lt_iff_le_not_le]
      exact ⟨ofQ_le.mpr (CauchyQ.half_pos hε).1, fun h => (Q.lt_iff_le_not_le.mp (CauchyQ.half_pos hε)).2 (ofQ_le.mp h)⟩
    obtain ⟨N₂, hN₂⟩ := hf (ofQ (ε / 2)) hε2
    refine ⟨max N₁ N₂, fun m n hm hn => ?_⟩
    have hm1 : N₁ ≤ m + 1 := by omega
    have hn1 : N₁ ≤ n + 1 := by omega
    have hinv_m : (Q.ofNat (m + 1)).inv < ε / 4 :=
      Q.lt_of_le_of_lt (by
        have hle : Q.ofNat N₁ ≤ Q.ofNat (m + 1) := Q.ofNat_le.mpr hm1
        have hpos1 := Q.ofNat_pos hN₁_pos
        have hpos2 := Q.ofNat_pos (show 0 < m + 1 by omega)
        have s1 := Q.mul_le_mul_of_nonneg_left hle (Q.inv_pos hpos1).1
        have s2 := Q.mul_le_mul_of_nonneg_right s1 (Q.inv_pos hpos2).1
        rwa [Q.inv_mul_cancel hpos1.2.symm, Q.one_mul, Q.mul_assoc, Q.mul_inv_cancel hpos2.2.symm, Q.mul_one] at s2) hN₁
    have hinv_n : (Q.ofNat (n + 1)).inv < ε / 4 :=
      Q.lt_of_le_of_lt (by
        have hle : Q.ofNat N₁ ≤ Q.ofNat (n + 1) := Q.ofNat_le.mpr hn1
        have hpos1 := Q.ofNat_pos hN₁_pos
        have hpos2 := Q.ofNat_pos (show 0 < n + 1 by omega)
        have s1 := Q.mul_le_mul_of_nonneg_left hle (Q.inv_pos hpos1).1
        have s2 := Q.mul_le_mul_of_nonneg_right s1 (Q.inv_pos hpos2).1
        rwa [Q.inv_mul_cancel hpos1.2.symm, Q.one_mul, Q.mul_assoc, Q.mul_inv_cancel hpos2.2.symm, Q.mul_one] at s2) hN₁
    have hfm := hq_spec m
    have hfn := hq_spec n
    have hfmn := hN₂ m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hR : abs (ofQ (q m) - ofQ (q n)) < ofQ ε := by
      have hsp : ofQ (q m) - ofQ (q n) = (ofQ (q m) - f m) + ((f m - f n) + (f n - ofQ (q n))) := by
        have h1 : (f m - f n) + (f n - ofQ (q n)) = f m - ofQ (q n) := by
          rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-f n), neg_add_cancel, zero_add]
        rw [h1, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-f m), neg_add_cancel, zero_add]
      rw [hsp]
      have t1 : abs ((ofQ (q m) - f m) + ((f m - f n) + (f n - ofQ (q n)))) ≤
          abs (ofQ (q m) - f m) + (abs (f m - f n) + abs (f n - ofQ (q n))) :=
        le_trans (abs_add _ _) (add_le_add_left (abs_add _ _) _)
      rw [abs_sub_comm (ofQ (q m)) (f m)] at t1
      have h1 : abs (f m - ofQ (q m)) < ofQ (ε / 4) := lt_of_lt_of_le hfm (ofQ_le.mpr hinv_m.1)
      have h2 : abs (f n - ofQ (q n)) < ofQ (ε / 4) := lt_of_lt_of_le hfn (ofQ_le.mpr hinv_n.1)
      have hsum : abs (f m - ofQ (q m)) + (abs (f m - f n) + abs (f n - ofQ (q n))) <
          ofQ (ε / 4) + (ofQ (ε / 2) + ofQ (ε / 4)) :=
        lt_trans (add_lt_add_right h1 _) (add_lt_add_left (lt_trans (add_lt_add_right hfmn _) (add_lt_add_left h2 _)) _)
      have hεeq : ofQ (ε / 4) + (ofQ (ε / 2) + ofQ (ε / 4)) = ofQ ε := by
        rw [← ofQ_add, ← ofQ_add, Q.add_comm (ε / 2), ← Q.add_assoc,
          CauchyQ.quarter_eq_half_half, CauchyQ.half_add_half, CauchyQ.half_add_half]
      rw [hεeq] at hsum
      exact lt_of_le_of_lt t1 hsum
    have habsQ : ofQ (Q.abs (q m - q n)) = abs (ofQ (q m) - ofQ (q n)) := by
      have hsub : ofQ (q m - q n) = ofQ (q m) - ofQ (q n) := by
        rw [Q.sub_eq_add_neg, ofQ_add, ofQ_neg, sub_eq_add_neg]
      rw [← hsub]
      unfold Q.abs abs
      by_cases h0 : (0 : Q) ≤ q m - q n
      · rw [if_pos h0, if_pos (show (0 : R) ≤ ofQ (q m - q n) from ofQ_le.mpr h0)]
      · rw [if_neg h0, if_neg (show ¬ (0 : R) ≤ ofQ (q m - q n) from fun h => h0 (ofQ_le.mp h)), ofQ_neg]
    rw [← habsQ] at hR
    exact Classical.byContradiction fun hnot =>
      (lt_iff_le_not_le.mp hR).2 (ofQ_le.mpr (Classical.byContradiction fun h2 => hnot (Q.not_le.mp h2)))
  let c : CauchyQ := ⟨q, hq_cauchy⟩
  refine ⟨mk c, fun ε hε => ?_⟩
  obtain ⟨N₀, hN₀_pos, hN₀⟩ := exists_inv_nat_lt (div_pos hε (ofNat_pos (show 0 < 2 by omega)))
  obtain ⟨N₁, hN₁⟩ := hq_cauchy ((Q.ofNat N₀).inv) (Q.inv_pos (Q.ofNat_pos hN₀_pos))
  refine ⟨max N₀ N₁, fun n hn => ?_⟩
  have hn0 : N₀ ≤ n + 1 := by omega
  have hinvEq : ∀ k : Nat, 0 < k → ofQ (Q.ofNat k).inv = (ofNat k).inv := fun k hk => by
    have hk0 : ofNat k ≠ 0 := (ofNat_pos hk).2.symm
    have hq0 : Q.ofNat k ≠ 0 := (Q.ofNat_pos hk).2.symm
    have hmul : ofNat k * ofQ (Q.ofNat k).inv = 1 := by
      unfold ofNat; rw [← ofQ_mul, Q.mul_inv_cancel hq0]; rfl
    calc ofQ (Q.ofNat k).inv = (ofNat k).inv * (ofNat k * ofQ (Q.ofNat k).inv) := by
          rw [← mul_assoc, inv_mul_cancel hk0, one_mul]
      _ = (ofNat k).inv := by rw [hmul, mul_one]
  have h1 : abs (f n - ofQ (q n)) < ε / 2 := by
    have hqle : ofQ (Q.ofNat (n + 1)).inv ≤ (ofNat N₀).inv := by
      rw [hinvEq (n + 1) (by omega)]
      exact inv_le_inv (ofNat_pos hN₀_pos) (ofNat_le.mpr hn0)
    exact lt_trans (lt_of_lt_of_le (hq_spec n) hqle) hN₀
  have h2 : abs (ofQ (q n) - mk c) < ε / 2 := by
    have hle : abs (ofQ (q n) - mk c) ≤ ofQ (Q.ofNat N₀).inv := by
      rw [abs_le]
      constructor
      · show CauchyQ.le (CauchyQ.neg (CauchyQ.const (Q.ofNat N₀).inv)) (CauchyQ.add (CauchyQ.const (q n)) (CauchyQ.neg c))
        intro δ hδ
        refine ⟨N₁, fun k hk => ?_⟩
        have hkn := (Q.abs_le.mp (hN₁ n k (Nat.le_trans (Nat.le_max_right _ _) hn) hk).1).1
        change -(Q.ofNat N₀).inv ≤ (q n + -q k) + δ
        exact Q.le_trans hkn (by have := Q.add_le_add_left hδ.1 (q n - q k); rwa [Q.add_zero] at this)
      · show CauchyQ.le (CauchyQ.add (CauchyQ.const (q n)) (CauchyQ.neg c)) (CauchyQ.const (Q.ofNat N₀).inv)
        intro δ hδ
        refine ⟨N₁, fun k hk => ?_⟩
        have hkn := (Q.abs_le.mp (hN₁ n k (Nat.le_trans (Nat.le_max_right _ _) hn) hk).1).2
        change q n + -q k ≤ (Q.ofNat N₀).inv + δ
        exact Q.le_trans hkn (by have := Q.add_le_add_left hδ.1 (Q.ofNat N₀).inv; rwa [Q.add_zero] at this)
    rw [hinvEq N₀ hN₀_pos] at hle
    exact lt_of_le_of_lt hle hN₀
  have hsp : f n - mk c = (f n - ofQ (q n)) + (ofQ (q n) - mk c) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-ofQ (q n)),
      neg_add_cancel, zero_add]
  rw [hsp]
  have hsum : abs (f n - ofQ (q n)) + abs (ofQ (q n) - mk c) < ε / 2 + ε / 2 :=
    lt_trans (add_lt_add_right h1 _) (add_lt_add_left h2 _)
  rw [half_add_half] at hsum
  exact lt_of_le_of_lt (abs_add _ _) hsum

theorem tendsTo_unique {f : Nat → R} {L₁ L₂ : R} (h1 : TendsTo f L₁) (h2 : TendsTo f L₂) : L₁ = L₂ := by
  exact Classical.byContradiction fun hne => by
    have hd : 0 < abs (L₁ - L₂) := by
      refine ⟨abs_nonneg _, fun h0 => hne ?_⟩
      have hsub : L₁ - L₂ = 0 := abs_eq_zero.mp h0.symm
      calc L₁ = (L₁ - L₂) + L₂ := by rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
        _ = L₂ := by rw [hsub, zero_add]
    have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
    obtain ⟨N₁, hN₁⟩ := h1 (abs (L₁ - L₂) / 2) (div_pos hd h2pos)
    obtain ⟨N₂, hN₂⟩ := h2 (abs (L₁ - L₂) / 2) (div_pos hd h2pos)
    let n := max N₁ N₂
    have e1 := hN₁ n (Nat.le_max_left _ _)
    have e2 := hN₂ n (Nat.le_max_right _ _)
    have hsp : L₁ - L₂ = (L₁ - f n) + (f n - L₂) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-f n), neg_add_cancel, zero_add]
    have htri : abs (L₁ - L₂) ≤ abs (f n - L₁) + abs (f n - L₂) := by
      rw [hsp, abs_sub_comm (f n) L₁]; exact abs_add _ _
    have hsum : abs (f n - L₁) + abs (f n - L₂) < abs (L₁ - L₂) / 2 + abs (L₁ - L₂) / 2 :=
      lt_trans (add_lt_add_right e1 _) (add_lt_add_left e2 _)
    rw [half_add_half] at hsum
    exact (lt_iff_le_not_le.mp (lt_of_le_of_lt htri hsum)).2 (le_refl _)

theorem tendsTo_le {f g : Nat → R} {L₁ L₂ : R} (hf : TendsTo f L₁) (hg : TendsTo g L₂)
    (hle : ∃ N : Nat, ∀ n : Nat, N ≤ n → f n ≤ g n) : L₁ ≤ L₂ := by
  exact Classical.byContradiction fun hnot => by
    have hd : 0 < L₁ - L₂ := sub_pos.mpr (not_le.mp hnot)
    have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
    obtain ⟨N₁, hN₁⟩ := hf ((L₁ - L₂) / 2) (div_pos hd h2pos)
    obtain ⟨N₂, hN₂⟩ := hg ((L₁ - L₂) / 2) (div_pos hd h2pos)
    obtain ⟨N₃, hN₃⟩ := hle
    let n := max (max N₁ N₂) N₃
    have e1 := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    have e2 := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    have e3 := hN₃ n (Nat.le_max_right _ _)
    have h1 : L₁ - (L₁ - L₂) / 2 < f n := by
      have ha := (abs_le.mp e1.1).1
      have hlt : -((L₁ - L₂) / 2) < f n - L₁ := by
        refine ⟨ha, fun heq => e1.2 ?_⟩
        rw [← heq, abs_neg, abs_of_nonneg (div_pos hd h2pos).1]
      have hadd := add_lt_add_right hlt L₁
      have hl : -((L₁ - L₂) / 2) + L₁ = L₁ - (L₁ - L₂) / 2 := add_comm _ _
      have hr : f n - L₁ + L₁ = f n := by rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
      rwa [hl, hr] at hadd
    have h2 : g n < L₂ + (L₁ - L₂) / 2 := by
      have ha := (abs_le.mp e2.1).2
      have hlt : g n - L₂ < (L₁ - L₂) / 2 := by
        refine ⟨ha, fun heq => e2.2 ?_⟩
        rw [heq, abs_of_nonneg (div_pos hd h2pos).1]
      have hadd := add_lt_add_right hlt L₂
      have hl : g n - L₂ + L₂ = g n := by rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
      have hr : (L₁ - L₂) / 2 + L₂ = L₂ + (L₁ - L₂) / 2 := add_comm _ _
      rwa [hl, hr] at hadd
    have hlt := lt_trans (lt_of_lt_of_le h1 e3) h2
    have heq : L₁ - (L₁ - L₂) / 2 = L₂ + (L₁ - L₂) / 2 := by
      calc L₁ - (L₁ - L₂) / 2
          = (L₂ + (L₁ - L₂)) - (L₁ - L₂) / 2 := by
            rw [sub_eq_add_neg L₁ L₂, add_comm L₂, add_assoc, neg_add_cancel, add_zero]
        _ = L₂ + (((L₁ - L₂) / 2 + (L₁ - L₂) / 2) + -((L₁ - L₂) / 2)) := by
            rw [half_add_half, sub_eq_add_neg, add_assoc]
        _ = L₂ + (L₁ - L₂) / 2 := by
            rw [add_assoc, add_neg_cancel, add_zero]
    rw [heq] at hlt
    exact hlt.2 rfl

theorem tendsTo_const (c : R) : TendsTo (fun _ => c) c := fun ε hε =>
  ⟨0, fun _ _ => by rw [sub_self, abs_zero]; exact hε⟩

theorem tendsTo_add {f g : Nat → R} {L₁ L₂ : R} (hf : TendsTo f L₁) (hg : TendsTo g L₂) :
    TendsTo (fun n => f n + g n) (L₁ + L₂) := fun ε hε => by
  have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
  obtain ⟨N₁, hN₁⟩ := hf (ε / 2) (div_pos hε h2pos)
  obtain ⟨N₂, hN₂⟩ := hg (ε / 2) (div_pos hε h2pos)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have e1 := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have e2 := hN₂ n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hsp : (f n + g n) - (L₁ + L₂) = (f n - L₁) + (g n - L₂) := by
    rw [sub_eq_add_neg, neg_add, sub_eq_add_neg, sub_eq_add_neg]
    rw [add_assoc, ← add_assoc (g n), add_comm (g n) (-L₁), add_assoc (-L₁), ← add_assoc]
  rw [hsp]
  have hsum : abs (f n - L₁) + abs (g n - L₂) < ε / 2 + ε / 2 :=
    lt_trans (add_lt_add_right e1 _) (add_lt_add_left e2 _)
  rw [half_add_half] at hsum
  exact lt_of_le_of_lt (abs_add _ _) hsum

theorem tendsTo_mul_const {f : Nat → R} {L : R} (c : R) (hf : TendsTo f L) :
    TendsTo (fun n => c * f n) (c * L) := fun ε hε => by
  by_cases hc : c = 0
  · subst hc; refine ⟨0, fun n _ => ?_⟩
    show abs (0 * f n - 0 * L) < ε
    rw [zero_mul, zero_mul, sub_self, abs_zero]; exact hε
  · have hcpos : 0 < abs c := ⟨abs_nonneg c, fun h0 => hc (abs_eq_zero.mp h0.symm)⟩
    obtain ⟨N, hN⟩ := hf (ε / abs c) (div_pos hε hcpos)
    refine ⟨N, fun n hn => ?_⟩
    have h1 : c * f n - c * L = c * (f n - L) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, left_distrib, mul_neg]
    rw [h1, abs_mul]
    have h2 := mul_lt_mul_of_pos_left (hN n hn) hcpos
    have hr : abs c * (ε / abs c) = ε := by rw [mul_comm, mul_div_cancel hcpos.2.symm]
    rwa [hr] at h2

/-- Finite sum `∑_{i=0}^{n-1} f i`. -/
def natSum (n : Nat) (f : Nat → R) : R :=
  match n with
  | 0 => 0
  | k + 1 => natSum k f + f k

theorem natSum_zero (f : Nat → R) : natSum 0 f = 0 := rfl
theorem natSum_succ (n : Nat) (f : Nat → R) : natSum (n + 1) f = natSum n f + f n := rfl

theorem natSum_add (n : Nat) (f g : Nat → R) :
    natSum n (fun i => f i + g i) = natSum n f + natSum n g := by
  induction n with
  | zero => simp [natSum, add_zero]
  | succ n ih =>
    rw [natSum_succ, natSum_succ, natSum_succ, ih]
    rw [add_assoc, ← add_assoc (natSum n g), add_comm (natSum n g) (f n), add_assoc (f n), ← add_assoc]

theorem natSum_mul_left (n : Nat) (c : R) (f : Nat → R) :
    natSum n (fun i => c * f i) = c * natSum n f := by
  induction n with
  | zero => simp [natSum, mul_zero]
  | succ n ih => rw [natSum_succ, natSum_succ, ih, left_distrib]

theorem natSum_le (n : Nat) {f g : Nat → R} (h : ∀ i < n, f i ≤ g i) :
    natSum n f ≤ natSum n g := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    rw [natSum_succ, natSum_succ]
    exact add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem natSum_nonneg (n : Nat) {f : Nat → R} (h : ∀ i < n, 0 ≤ f i) : 0 ≤ natSum n f := by
  have h0 : ∀ m, natSum m (fun _ => 0) = 0 := by
    intro m; induction m with
    | zero => rfl
    | succ k ih => rw [natSum_succ, ih, add_zero]
  rw [← h0 n]; exact natSum_le n h

theorem natSum_const (n : Nat) (c : R) : natSum n (fun _ => c) = ofNat n * c := by
  induction n with
  | zero => exact (zero_mul c).symm
  | succ n ih =>
    rw [natSum_succ, ih, ofNat_add n 1, right_distrib]
    change ofNat n * c + c = ofNat n * c + 1 * c
    rw [one_mul]

theorem abs_natSum_le (n : Nat) (f : Nat → R) :
    abs (natSum n f) ≤ natSum n (fun i => abs (f i)) := by
  induction n with
  | zero => simp [natSum, abs_zero, le_refl]
  | succ n ih =>
    rw [natSum_succ, natSum_succ]
    exact le_trans (abs_add _ _) (add_le_add_right ih _)

/-- Finite sum over `Fin n`. -/
def finSum {n : Nat} (f : Fin n → R) : R :=
  natSum n (fun i => if h : i < n then f ⟨i, h⟩ else 0)

theorem finSum_le {n : Nat} {f g : Fin n → R} (h : ∀ i : Fin n, f i ≤ g i) :
    finSum f ≤ finSum g := by
  unfold finSum
  exact natSum_le n fun i hi => by simp [hi, h ⟨i, hi⟩]

theorem finSum_nonneg {n : Nat} {f : Fin n → R} (h : ∀ i : Fin n, 0 ≤ f i) :
    0 ≤ finSum f := by
  unfold finSum
  exact natSum_nonneg n fun i hi => by simp [hi, h ⟨i, hi⟩]

theorem finSum_add {n : Nat} (f g : Fin n → R) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  unfold finSum
  rw [← natSum_add]
  congr 1; funext i
  by_cases h : i < n <;> simp [h, add_zero]

theorem finSum_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    finSum (fun i => c * f i) = c * finSum f := by
  unfold finSum
  rw [← natSum_mul_left]
  congr 1; funext i
  by_cases h : i < n <;> simp [h, mul_zero]

theorem finSum_const {n : Nat} (c : R) : finSum (fun _ : Fin n => c) = ofNat n * c := by
  unfold finSum
  have : natSum n (fun i => if _ : i < n then c else 0) = natSum n (fun _ => c) := by
    have hgen : ∀ k ≤ n, natSum k (fun i => if _ : i < n then c else 0) = natSum k (fun _ => c) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [natSum_succ, natSum_succ, ih (by omega)]
        simp [show k < n by omega]
    exact hgen n (Nat.le_refl n)
  rw [this, natSum_const]

theorem exists_nat_ge (x : R) : ∃ n : Nat, x ≤ ofNat n := by
  obtain ⟨n, hn⟩ := exists_nat_gt x
  exact ⟨n, hn.1⟩

/-- Natural ceiling `⌈x⌉₊` for `x : R` (returns `0` if `x ≤ 0`). -/
noncomputable def natCeil (x : R) : Nat :=
  natFind (exists_nat_ge x)

theorem le_natCeil (x : R) : x ≤ ofNat (natCeil x) :=
  natFind_spec (exists_nat_ge x)

theorem natCeil_le {x : R} {n : Nat} (h : x ≤ ofNat n) : natCeil x ≤ n :=
  natFind_min (exists_nat_ge x) h

theorem natCeil_lt_add_one {x : R} (hx : 0 ≤ x) : ofNat (natCeil x) < x + 1 := by
  by_cases h0 : natCeil x = 0
  · rw [h0]
    exact lt_of_le_of_lt hx (by have := add_lt_add_left zero_lt_one x; rwa [add_zero] at this)
  · have hnot : ¬ x ≤ ofNat (natCeil x - 1) := fun h => by
      have hle := natCeil_le h; omega
    have hgt : ofNat (natCeil x - 1) < x := not_le.mp hnot
    have heq : ofNat (natCeil x) = ofNat (natCeil x - 1) + 1 := by
      have hn : natCeil x = (natCeil x - 1) + 1 := by omega
      calc ofNat (natCeil x) = ofNat ((natCeil x - 1) + 1) := congrArg ofNat hn
        _ = ofNat (natCeil x - 1) + 1 := ofNat_add _ 1
    rw [heq]
    exact add_lt_add_right hgt 1

/-- Natural floor `⌊x⌋₊` for `x : R` (returns `0` if `x < 1`). -/
noncomputable def natFloor (x : R) : Nat :=
  natFind (exists_nat_gt x) - 1

theorem natFloor_le {x : R} (hx : 0 ≤ x) : ofNat (natFloor x) ≤ x := by
  unfold natFloor
  let k := natFind (exists_nat_gt x)
  by_cases hk0 : k = 0
  · show ofNat (k - 1) ≤ x; rw [hk0]; exact hx
  · have hnot : ¬ x < ofNat (k - 1) := fun h => by
      have hle : k ≤ k - 1 := natFind_min (exists_nat_gt x) h
      omega
    exact not_lt.mp hnot

theorem lt_natFloor_add_one (x : R) : x < ofNat (natFloor x) + 1 := by
  unfold natFloor
  let k := natFind (exists_nat_gt x)
  have hk_spec : x < ofNat k := natFind_spec (exists_nat_gt x)
  by_cases hk0 : k = 0
  · show x < ofNat (k - 1) + 1
    rw [hk0] at hk_spec ⊢
    exact lt_trans hk_spec (by have := add_lt_add_left zero_lt_one (0 : R); rwa [add_zero] at this)
  · have heq : ofNat k = ofNat (k - 1) + 1 := by
      have hn : k = (k - 1) + 1 := by omega
      calc ofNat k = ofNat ((k - 1) + 1) := congrArg ofNat hn
        _ = ofNat (k - 1) + 1 := ofNat_add _ 1
    show x < ofNat (k - 1) + 1
    rwa [heq] at hk_spec

theorem le_natFloor {x : R} {n : Nat} (h : ofNat n ≤ x) : n ≤ natFloor x := by
  unfold natFloor
  have hlt : n < natFind (exists_nat_gt x) := Classical.byContradiction fun hnot => by
    have hge : natFind (exists_nat_gt x) ≤ n := by omega
    have h1 : x < ofNat (natFind (exists_nat_gt x)) := natFind_spec (exists_nat_gt x)
    exact (lt_iff_le_not_le.mp (lt_of_le_of_lt h (lt_of_lt_of_le h1 (ofNat_le.mpr hge)))).2 (le_refl _)
  omega

end R

end EdgeConductance
