import EdgeConductance.Main

/-!
# EdgeConductance.CurvatureBridge

Cross-area synthesis connecting:
1. **Optimal Transport (Ollivier–Ricci curvature `κ`)**
2. **Electrical Networks (Dirichlet energy & effective conductance `G_ij = 1 / R_ij`)**
3. **Algebraic Topology & Combinatorics (Foster's theorem, first Betti number `β_1`, UST inclusion)**
4. **Algorithmic Probability (Curvature-amplified `VisitBeforeReturn` MCMC sample complexity)**

All theorems are proved unconditionally in zero-dependency Lean 4 (`v4.23.0`) over our
constructive reals `R`, with standard axioms only, zero `sorry`, zero `native_decide`,
and concrete non-vacuity witnesses on `K_3` and `K_4`.
-/

namespace EdgeConductance

open R

/-! ### Part 1: Common Neighbors (Triangles on an Edge) -/

namespace FiniteGraph

variable {n : Nat} (G : FiniteGraph n)

/-- Number of common neighbors (triangles supported on `(i, j)`): `t_ij = |∂_i ∩ ∂_j|`. -/
def commonNeighborsNat (i j : Fin n) : Nat :=
  (List.finRange n).countP (fun k => G.adj i k && G.adj j k)

/-- Common neighbor count `t_ij` as a real number `R`. -/
def commonNeighbors (i j : Fin n) : R :=
  ofNat (G.commonNeighborsNat i j)

theorem commonNeighborsNat_comm (i j : Fin n) :
    G.commonNeighborsNat i j = G.commonNeighborsNat j i := by
  unfold commonNeighborsNat
  congr 1; funext k; exact Bool.and_comm (G.adj i k) (G.adj j k)

theorem commonNeighbors_comm (i j : Fin n) :
    G.commonNeighbors i j = G.commonNeighbors j i := by
  unfold commonNeighbors; rw [G.commonNeighborsNat_comm]

private theorem countP_mono {α : Type} (p q : α → Bool) (hpq : ∀ x, p x = true → q x = true) :
    ∀ l : List α, l.countP p ≤ l.countP q := by
  intro l
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.countP_cons]
    cases hp : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact Nat.le_trans ih (Nat.le_add_right _ _)
    · have hq : q x = true := hpq x hp
      simp only [hq, ↓reduceIte]
      exact Nat.add_le_add_right ih 1

theorem commonNeighborsNat_le_degNat_left (i j : Fin n) :
    G.commonNeighborsNat i j ≤ G.degNat i := by
  unfold commonNeighborsNat degNat
  exact countP_mono _ _ (fun k hk => (Bool.and_eq_true _ _ |>.mp hk).1) _

theorem commonNeighborsNat_le_degNat_right (i j : Fin n) :
    G.commonNeighborsNat i j ≤ G.degNat j := by
  rw [G.commonNeighborsNat_comm]
  exact G.commonNeighborsNat_le_degNat_left j i

theorem commonNeighborsNat_le_dMinPairNat (i j : Fin n) :
    G.commonNeighborsNat i j ≤ G.dMinPairNat i j :=
  Nat.le_min.mpr ⟨G.commonNeighborsNat_le_degNat_left i j, G.commonNeighborsNat_le_degNat_right i j⟩

theorem commonNeighbors_le_dMinPair (i j : Fin n) :
    G.commonNeighbors i j ≤ G.dMinPair i j :=
  ofNat_le.mpr (G.commonNeighborsNat_le_dMinPairNat i j)

/-! ### Part 2: Dirichlet Energy & Variational Effective Conductance -/

/-- Dirichlet energy of a vertex potential `φ : Fin n → R`:
    `E(φ) = (1 / 2) ∑_{u, v} A_{uv} (φ(u) - φ(v))^2`. -/
noncomputable def dirichletEnergy (φ : Fin n → R) : R :=
  (1 / 2) * finSum (fun u : Fin n =>
    finSum (fun v : Fin n => if G.adj u v then (φ u - φ v) * (φ u - φ v) else 0))

/-- Unit potential boundary conditions for effective conductance between `i` and `j`. -/
def IsBoundaryPotential (i j : Fin n) (φ : Fin n → R) : Prop :=
  φ i = 1 ∧ φ j = 0

/-- Variational (Dirichlet-principle) characterization of effective conductance `G_ij`:
    `G_ij = min { E(φ) | φ(i) = 1, φ(j) = 0 }`. -/
def IsEffectiveConductance (i j : Fin n) (Gij : R) : Prop :=
  (∀ φ : Fin n → R, IsBoundaryPotential i j φ → Gij ≤ G.dirichletEnergy φ) ∧
  (∃ φ : Fin n → R, IsBoundaryPotential i j φ ∧ G.dirichletEnergy φ = Gij)

end FiniteGraph

/-! ### Helper Lemmas on `finSum` and Squares -/

private theorem sq_nonneg (x : R) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact mul_nonneg h h
  · have hlt : x < 0 := not_le.mp h
    have hneg : 0 ≤ -x := by
      have := neg_le_neg hlt.1; rwa [neg_zero] at this
    have hmul := mul_nonneg hneg hneg
    rwa [neg_mul, mul_neg, neg_neg] at hmul

private theorem finSum_indicator_eq_countP {n : Nat} (p : Fin n → Bool) :
    finSum (fun k : Fin n => if p k then (1 : R) else 0) =
    ofNat ((List.finRange n).countP p) := by
  have hgen : ∀ (m : Nat) (l : List (Fin n)),
      (l.foldl (fun acc x => acc + if p x then (1 : R) else 0) 0) =
      ofNat (l.countP p) := by
    intro _ l
    have hfold : ∀ (xs : List (Fin n)) (init : R),
        xs.foldl (fun acc x => acc + if p x then (1 : R) else 0) init =
        init + ofNat (xs.countP p) := by
      intro xs
      induction xs with
      | nil => intro init; show init = init + 0; rw [add_zero]
      | cons x xs ih =>
        intro init
        simp only [List.foldl_cons, List.countP_cons]
        rw [ih]
        cases hp : p x
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.add_zero]
        · simp only [↓reduceIte, ofNat_add, add_assoc]
          show init + (1 + ofNat (xs.countP p)) = init + (ofNat (xs.countP p) + 1)
          rw [add_comm (ofNat (xs.countP p)) 1]
    have h := hfold l 0
    rwa [zero_add] at h
  -- Relate `finSum` to `foldl` over `List.finRange n`
  have hfinSum_eq : ∀ (f : Fin n → R),
      finSum f = (List.finRange n).foldl (fun acc x => acc + f x) 0 := by
    intro f
    have hfold_init : ∀ (l : List (Fin n)) (init : R),
        l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
      intro l; induction l with
      | nil => intro init; simp [add_zero]
      | cons x xs ih =>
        intro init
        simp only [List.foldl_cons, zero_add]
        rw [ih (init + f x), ih (f x), add_assoc]
    have hstep : ∀ (k : Nat) (hk : k ≤ n),
        natSum k (fun r => if h : r < n then f ⟨r, h⟩ else 0) =
        ((List.finRange n).take k).foldl (fun acc x => acc + f x) 0 := by
      intro k
      induction k with
      | zero => intro _; simp [natSum]
      | succ k ih =>
        intro hk
        rw [natSum_succ, ih (by omega)]
        have hkn : k < n := by omega
        simp only [hkn, ↓reduceDIte]
        have htake : (List.finRange n).take (k + 1) =
            (List.finRange n).take k ++ [⟨k, hkn⟩] := by
          have hlen : k < (List.finRange n).length := by simp [hkn]
          rw [List.take_succ_eq_append_getElem hlen]
          simp
        rw [htake, List.foldl_append]
        rfl
    have hfull := hstep n (Nat.le_refl n)
    have htake_all : (List.finRange n).take n = List.finRange n := by
      apply List.take_of_length_le; simp
    rw [htake_all] at hfull
    exact hfull
  rw [hfinSum_eq]
  exact hgen n (List.finRange n)

private theorem finSum_single {n : Nat} (k : Fin n) (f : Fin n → R) :
    finSum (fun i : Fin n => if i = k then f i else 0) = f k := by
  unfold finSum
  have hgen : ∀ (r : Nat) (hr : r ≤ n),
      natSum r (fun i => if h : i < n then (if (⟨i, h⟩ : Fin n) = k then f ⟨i, h⟩ else 0) else 0) =
      if k.val < r then f k else 0 := by
    intro r
    induction r with
    | zero => intro _; simp [natSum]
    | succ r ih =>
      intro hr
      rw [natSum_succ, ih (by omega)]
      have hrn : r < n := by omega
      simp only [hrn, ↓reduceDIte]
      by_cases hkr : k.val < r
      · have hkr1 : k.val < r + 1 := by omega
        have hne : (⟨r, hrn⟩ : Fin n) ≠ k := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        simp only [hkr, hkr1, hne, ↓reduceIte, add_zero]
      · by_cases hkeq : k.val = r
        · have hkr1 : k.val < r + 1 := by omega
          have heq : (⟨r, hrn⟩ : Fin n) = k := Fin.ext hkeq.symm
          simp only [hkr, hkr1, heq, ↓reduceIte, zero_add]
        · have hkr1 : ¬ (k.val < r + 1) := by omega
          have hne : (⟨r, hrn⟩ : Fin n) ≠ k := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          simp only [hkr, hkr1, hne, ↓reduceIte, add_zero]
  simpa [k.isLt] using hgen n (Nat.le_refl n)

private theorem finSum_single_le {n : Nat} {f : Fin n → R} (hnn : ∀ i, 0 ≤ f i) (k : Fin n) :
    f k ≤ finSum f := by
  rw [← finSum_single k f]
  apply finSum_le
  intro i
  by_cases h : i = k
  · simp [h, le_refl]
  · simp [h, hnn i]

private theorem finSum_pair_le {n : Nat} {f : Fin n → R} (hnn : ∀ i, 0 ≤ f i)
    {a b : Fin n} (hab : a ≠ b) :
    f a + f b ≤ finSum f := by
  have hsplit : finSum (fun i : Fin n => (if i = a then f i else 0) + (if i = b then f i else 0)) =
      f a + f b := by
    rw [finSum_add, finSum_single a f, finSum_single b f]
  rw [← hsplit]
  apply finSum_le
  intro i
  by_cases hia : i = a
  · subst hia
    simp only [↓reduceIte, hab, add_zero, le_refl]
  · by_cases hib : i = b
    · subst hib
      simp only [hia, ↓reduceIte, zero_add, le_refl]
    · simp only [hia, hib, ↓reduceIte, add_zero, hnn i]

private theorem finSum_add_const_mul {n : Nat} (c : R) (f : Fin n → R) :
    finSum (fun i : Fin n => c * f i) = c * finSum f := by
  unfold finSum
  have hgen : ∀ (k : Nat),
      natSum k (fun r => if h : r < n then c * f ⟨r, h⟩ else 0) =
      c * natSum k (fun r => if h : r < n then f ⟨r, h⟩ else 0) := by
    intro k
    induction k with
    | zero => simp [natSum, mul_zero]
    | succ k ih =>
      rw [natSum_succ, natSum_succ, ih, left_distrib]
      congr 1
      by_cases hk : k < n
      · simp [hk]
      · simp [hk, mul_zero]
  exact hgen n

private theorem finSum_swap {n : Nat} (f : Fin n → Fin n → R) :
    finSum (fun u : Fin n => finSum (fun v : Fin n => f u v)) =
    finSum (fun v : Fin n => finSum (fun u : Fin n => f u v)) := by
  unfold finSum
  have hgen : ∀ (k : Nat),
      natSum k (fun r => if h : r < n then natSum n (fun s => if hs : s < n then f ⟨r, h⟩ ⟨s, hs⟩ else 0) else 0) =
      natSum n (fun s => if hs : s < n then natSum k (fun r => if h : r < n then f ⟨r, h⟩ ⟨s, hs⟩ else 0) else 0) := by
    intro k
    induction k with
    | zero =>
      simp only [natSum]
      symm
      have h0 : ∀ m, natSum m (fun s => if _ : s < n then (0 : R) else 0) = 0 := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => rw [natSum_succ, ihm, zero_add]; split <;> rfl
      exact h0 n
    | succ k ih =>
      rw [natSum_succ, ih]
      have hadd : ∀ m (g h : Nat → R), natSum m g + natSum m h = natSum m (fun s => g s + h s) := by
        intro m g h; induction m with
        | zero => simp [natSum, add_zero]
        | succ m ihm =>
          rw [natSum_succ, natSum_succ, natSum_succ, ← ihm]
          rw [add_assoc (natSum m g), ← add_assoc (g m), add_comm (g m) (natSum m h),
            add_assoc (natSum m h), ← add_assoc (natSum m g)]
      by_cases hk : k < n
      · simp only [hk, ↓reduceDIte]
        rw [hadd]
        apply natSum_congr
        intro s hs
        simp only [hs, ↓reduceDIte, natSum_succ, hk]
      · simp only [hk, ↓reduceDIte, add_zero]
        apply natSum_congr
        intro s hs
        simp only [hs, ↓reduceDIte, natSum_succ, hk, add_zero]
  exact hgen n

/-- Elementary algebraic identity: `(1 - x)^2 + x^2 = 1/2 + 2*(x - 1/2)^2 ≥ 1/2`,
    stated in denominator-free form `1 ≤ 2*(1 - x)^2 + 2*x^2`. -/
private theorem one_le_two_sq_add_two_sq (x : R) :
    1 ≤ 2 * ((1 - x) * (1 - x)) + 2 * (x * x) := by
  have hsq : 0 ≤ (2 * x - 1) * (2 * x - 1) := sq_nonneg (2 * x - 1)
  have hid : 2 * ((1 - x) * (1 - x)) + 2 * (x * x) = 1 + (2 * x - 1) * (2 * x - 1) := by
    have h21 : (2 : R) = 1 + 1 := (ofNat_add 1 1).symm
    have h42 : (4 : R) = 2 + 2 := (ofNat_add 2 2).symm
    have h4m : (2 : R) * 2 = 4 := (ofNat_mul 2 2).symm
    have h1 : (1 - x) * (1 - x) = 1 + (-(x + x) + x * x) := by
      rw [sub_eq_add_neg, left_distrib, right_distrib, right_distrib,
        one_mul, mul_one, mul_neg, neg_mul, mul_neg, neg_neg, one_mul,
        add_assoc (1 : R) (-x), ← add_assoc (-x) (-x) (x * x), ← neg_add]
    have h2 : (2 * x - 1) * (2 * x - 1) = (4 * (x * x) + -(2 * x + 2 * x)) + 1 := by
      rw [sub_eq_add_neg, left_distrib, right_distrib, right_distrib,
        mul_neg, neg_mul, mul_neg, neg_mul, neg_neg, mul_one, one_mul, mul_one,
        mul_assoc 2 x (2 * x), mul_comm x (2 * x), ← mul_assoc 2 (2 * x) x,
        ← mul_assoc 2 2 x, h4m, mul_assoc 4 x x,
        add_assoc (4 * (x * x)) (-(2 * x)), ← add_assoc (-(2 * x)) (-(2 * x)) 1,
        ← neg_add, ← add_assoc]
    have h3 : 2 * (1 + (-(x + x) + x * x)) + 2 * (x * x) = 2 + (-(2 * x + 2 * x) + 4 * (x * x)) := by
      rw [left_distrib 2 1 (-(x + x) + x * x), mul_one,
        left_distrib 2 (-(x + x)) (x * x), mul_neg, left_distrib 2 x x,
        add_assoc (2 : R) (-(2 * x + 2 * x) + 2 * (x * x)) (2 * (x * x)),
        add_assoc (-(2 * x + 2 * x)) (2 * (x * x)) (2 * (x * x))]
      congr 1; congr 1
      rw [← right_distrib 2 2 (x * x), ← h42]
    rw [h1, h2, h3]
    have h4 : (2 : R) + (-(2 * x + 2 * x) + 4 * (x * x)) =
        1 + (4 * (x * x) + -(2 * x + 2 * x) + 1) := by
      have hswap : -(2 * x + 2 * x) + 4 * (x * x) = 4 * (x * x) + -(2 * x + 2 * x) := add_comm _ _
      rw [hswap]
      let T := 4 * (x * x) + -(2 * x + 2 * x)
      change (2 : R) + T = 1 + (T + 1)
      rw [h21, add_assoc (1 : R) 1 T, add_comm (1 : R) T]
    exact h4
  rw [hid]
  have := add_le_add_left hsq 1
  rwa [add_zero] at this

/-! ### Part 3: Dirichlet Energy Triangle Lower Bound & Degree Upper Bound -/

/-- Helper: any vertex with an incident edge has degree `≥ 1`. -/
private theorem degNat_pos_of_adj {n : Nat} (G : FiniteGraph n) {i j : Fin n}
    (hij : G.adj i j = true) : 0 < G.degNat i := by
  have h1 : ofNat 1 ≤ ofNat (G.degNat i) := by
    change (1 : R) ≤ G.deg i
    unfold FiniteGraph.deg FiniteGraph.degNat
    rw [← finSum_indicator_eq_countP]
    have h := finSum_single_le (f := fun k => if G.adj i k then (1 : R) else 0)
      (fun k => by
        dsimp only
        cases G.adj i k
        · exact le_refl 0
        · exact zero_lt_one.1) j
    simpa [hij] using h
  have := ofNat_le.mp h1
  omega

/-- **Dirichlet Energy Triangle Lower Bound (Unconditional):**
    For any edge `(i, j) ∈ E` and any potential `φ` with `φ(i) = 1`, `φ(j) = 0`,
    `1 + t_ij / 2 ≤ E(φ)`. -/
theorem dirichletEnergy_ge_one_add_half_triangles {n : Nat} (G : FiniteGraph n)
    {i j : Fin n} (hij : G.adj i j = true) {φ : Fin n → R}
    (hφ : FiniteGraph.IsBoundaryPotential i j φ) :
    1 + G.commonNeighbors i j / 2 ≤ G.dirichletEnergy φ := by
  have hij_ne : i ≠ j := fun h => by
    subst h; rw [G.loopless] at hij; cases hij
  have hji : G.adj j i = true := by rw [G.symm]; exact hij
  have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
  unfold FiniteGraph.dirichletEnergy
  -- Suffices to show `2 + t_ij ≤ ∑_u ∑_v A_{uv} (φ u - φ v)^2`
  have hdouble : 2 + G.commonNeighbors i j ≤
      finSum (fun u : Fin n => finSum (fun v : Fin n =>
        if G.adj u v then (φ u - φ v) * (φ u - φ v) else 0)) := by
    let term : Fin n → Fin n → R := fun u v =>
      if G.adj u v then (φ u - φ v) * (φ u - φ v) else 0
    have hterm_nn : ∀ u v, 0 ≤ term u v := fun u v => by
      dsimp [term]; split
      · exact sq_nonneg _
      · exact le_refl 0
    -- Split each row `u` into its contribution to `(i, j)` / `(j, i)` and common-neighbor triangles `k`:
    -- Specifically, define a lower-bounding nonnegative matrix `L u v ≤ term u v`!
    -- Even simpler: compare `∑_u ∑_v term u v` against `term i j + term j i + ∑_{k ∈ ∂_i ∩ ∂_j} (term i k + term k i + term j k + term k j)`!
    -- Notice: for every `k` with `adj i k ∧ adj j k`, `k ≠ i` and `k ≠ j` by `loopless`!
    -- Define `rowLB u := ∑_v L u v` where:
    --   if `u = i`: `L i v := if v = j then 1 else if adj i v && adj j v then (1 - φ v)^2 else 0`
    --   if `u = j`: `L j v := if v = i then 1 else if adj i v && adj j v then (φ v)^2 else 0`
    --   else (`u ≠ i ∧ u ≠ j`): `L u v := if adj i u && adj j u then (if v = i then (1 - φ u)^2 else if v = j then (φ u)^2 else 0) else 0`.
    let L : Fin n → Fin n → R := fun u v =>
      if u = i then
        if v = j then (1 : R)
        else if G.adj i v && G.adj j v then (1 - φ v) * (1 - φ v)
        else 0
      else if u = j then
        if v = i then (1 : R)
        else if G.adj i v && G.adj j v then φ v * φ v
        else 0
      else
        if G.adj i u && G.adj j u then
          if v = i then (1 - φ u) * (1 - φ u)
          else if v = j then φ u * φ u
          else 0
        else 0
    have hL_le : ∀ u v, L u v ≤ term u v := by
      intro u v
      dsimp [L, term]
      by_cases hui : u = i
      · subst hui
        simp only [↓reduceIte]
        by_cases hvj : v = j
        · subst hvj
          simp only [↓reduceIte, hij, hφ.1, hφ.2, sub_eq_add_neg, neg_zero, add_zero, mul_one]
          exact le_refl _
        · simp only [hvj, ↓reduceIte]
          cases hboth : (G.adj u v && G.adj j v)
          · simp only [Bool.false_eq_true, ↓reduceIte]; split
            · exact sq_nonneg _
            · exact le_refl 0
          · have hiv : G.adj u v = true := (Bool.and_eq_true _ _ |>.mp hboth).1
            simp only [↓reduceIte, hiv, hφ.1]; exact le_refl _
      · by_cases huj : u = j
        · subst huj
          simp only [hui, ↓reduceIte]
          by_cases hvi : v = i
          · subst hvi
            simp only [↓reduceIte, hji, hφ.1, hφ.2, sub_eq_add_neg, zero_add, mul_neg, neg_neg, mul_one]
            exact le_refl _
          · simp only [hvi, ↓reduceIte]
            cases hboth : (G.adj i v && G.adj u v)
            · simp only [Bool.false_eq_true, ↓reduceIte]; split
              · exact sq_nonneg _
              · exact le_refl 0
            · have hjv : G.adj u v = true := (Bool.and_eq_true _ _ |>.mp hboth).2
              simp only [↓reduceIte, hjv, hφ.2, sub_eq_add_neg, zero_add, neg_mul, mul_neg, neg_neg]
              exact le_refl _
        · simp only [hui, huj, ↓reduceIte]
          cases hboth : (G.adj i u && G.adj j u)
          · simp only [Bool.false_eq_true, ↓reduceIte]; split
            · exact sq_nonneg _
            · exact le_refl 0
          · have hiu : G.adj i u = true := (Bool.and_eq_true _ _ |>.mp hboth).1
            have hju : G.adj j u = true := (Bool.and_eq_true _ _ |>.mp hboth).2
            simp only [↓reduceIte]
            by_cases hvi : v = i
            · subst hvi
              have hui_adj : G.adj u v = true := by rw [G.symm]; exact hiu
              simp only [↓reduceIte, hui_adj, hφ.1]
              have hneg : (φ u - 1) * (φ u - 1) = (1 - φ u) * (1 - φ u) := by
                have h : φ u - 1 = -(1 - φ u) := by
                  rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
                rw [h, neg_mul, mul_neg, neg_neg]
              rw [hneg]; exact le_refl _
            · by_cases hvj : v = j
              · subst hvj
                have huj_adj : G.adj u v = true := by rw [G.symm]; exact hju
                simp only [hvi, ↓reduceIte, huj_adj, hφ.2, sub_eq_add_neg, neg_zero, add_zero]
                exact le_refl _
              · simp only [hvi, hvj, ↓reduceIte]; split
                · exact sq_nonneg _
                · exact le_refl 0
    have hsum_L_le : finSum (fun u => finSum (fun v => L u v)) ≤
        finSum (fun u => finSum (fun v => term u v)) :=
      finSum_le fun u => finSum_le fun v => hL_le u v
    -- Now compute `finSum (fun u => finSum (fun v => L u v))` explicitly!
    -- Row `u = i` sums to `1 + ∑_k [adj i k ∧ adj j k] (1 - φ k)^2`
    -- Row `u = j` sums to `1 + ∑_k [adj i k ∧ adj j k] (φ k)^2`
    -- Rows `u ∉ {i, j}` sum to `∑_k [adj i k ∧ adj j k] ((1 - φ k)^2 + (φ k)^2)`
    -- Total = `2 + ∑_k [adj i k ∧ adj j k] (2 (1 - φ k)^2 + 2 (φ k)^2) ≥ 2 + ∑_k [adj i k ∧ adj j k] 1 = 2 + t_ij`!
    let S1 : R := finSum (fun k : Fin n => if G.adj i k && G.adj j k then (1 - φ k) * (1 - φ k) else 0)
    let S2 : R := finSum (fun k : Fin n => if G.adj i k && G.adj j k then φ k * φ k else 0)
    have hrow_i : finSum (fun v => L i v) = 1 + S1 := by
      have hcongr : ∀ v : Fin n, L i v =
          (if v = j then (1 : R) else 0) +
          (if G.adj i v && G.adj j v then (1 - φ v) * (1 - φ v) else 0) := by
        intro v
        dsimp [L]
        simp only [↓reduceIte]
        by_cases hvj : v = j
        · subst hvj
          simp only [↓reduceIte, G.loopless, Bool.and_false, Bool.false_eq_true, add_zero]
        · simp only [hvj, ↓reduceIte, zero_add]
      have h := finSum_add (fun v => if v = j then (1 : R) else 0)
        (fun v => if G.adj i v && G.adj j v then (1 - φ v) * (1 - φ v) else 0)
      have h1 : finSum (fun v => L i v) = finSum (fun v =>
          (if v = j then (1 : R) else 0) +
          (if G.adj i v && G.adj j v then (1 - φ v) * (1 - φ v) else 0)) := by
        congr 1; funext v; exact hcongr v
      rw [h1, h, finSum_single j (fun _ => (1 : R))]
    have hrow_j : finSum (fun v => L j v) = 1 + S2 := by
      have hcongr : ∀ v : Fin n, L j v =
          (if v = i then (1 : R) else 0) +
          (if G.adj i v && G.adj j v then φ v * φ v else 0) := by
        intro v
        dsimp [L]
        have hji_ne : j ≠ i := fun h => hij_ne h.symm
        simp only [hji_ne, ↓reduceIte]
        by_cases hvi : v = i
        · subst hvi
          simp only [↓reduceIte, G.loopless, Bool.false_and, Bool.false_eq_true, add_zero]
        · simp only [hvi, ↓reduceIte, zero_add]
      have h := finSum_add (fun v => if v = i then (1 : R) else 0)
        (fun v => if G.adj i v && G.adj j v then φ v * φ v else 0)
      have h1 : finSum (fun v => L j v) = finSum (fun v =>
          (if v = i then (1 : R) else 0) +
          (if G.adj i v && G.adj j v then φ v * φ v else 0)) := by
        congr 1; funext v; exact hcongr v
      rw [h1, h, finSum_single i (fun _ => (1 : R))]
    have hrow_other : ∀ u : Fin n, u ≠ i → u ≠ j →
        finSum (fun v => L u v) =
        (if G.adj i u && G.adj j u then (1 - φ u) * (1 - φ u) else 0) +
        (if G.adj i u && G.adj j u then φ u * φ u else 0) := by
      intro u hui huj
      cases hboth : (G.adj i u && G.adj j u)
      · have hzero : ∀ v, L u v = 0 := fun v => by
          dsimp [L]; simp [hui, huj, hboth]
        have h1 : finSum (fun v => L u v) = finSum (fun _ : Fin n => (0 : R)) := by
          congr 1; funext v; exact hzero v
        rw [h1, finSum_const, mul_zero]
        simp [add_zero]
      · have hcongr : ∀ v, L u v =
            (if v = i then (1 - φ u) * (1 - φ u) else 0) +
            (if v = j then φ u * φ u else 0) := by
          intro v
          dsimp [L]; simp only [hui, huj, hboth, ↓reduceIte]
          by_cases hvi : v = i
          · subst hvi; simp [hij_ne, add_zero]
          · by_cases hvj : v = j
            · subst hvj; simp [hvi, zero_add]
            · simp [hvi, hvj, add_zero]
        have h1 : finSum (fun v => L u v) = finSum (fun v =>
            (if v = i then (1 - φ u) * (1 - φ u) else 0) +
            (if v = j then φ u * φ u else 0)) := by
          congr 1; funext v; exact hcongr v
        rw [h1, finSum_add, finSum_single i (fun _ => (1 - φ u) * (1 - φ u)),
          finSum_single j (fun _ => φ u * φ u)]
        simp
    -- Now sum `finSum (fun v => L u v)` over `u : Fin n`!
    have hrow_decomp : ∀ u : Fin n, finSum (fun v => L u v) =
        (if u = i then 1 + S1 else 0) +
        ((if u = j then 1 + S2 else 0) +
         ((if G.adj i u && G.adj j u then (1 - φ u) * (1 - φ u) else 0) +
          (if G.adj i u && G.adj j u then φ u * φ u else 0))) := by
      intro u
      by_cases hui : u = i
      · subst hui
        simp only [↓reduceIte, hij_ne, G.loopless, Bool.false_and, Bool.false_eq_true, add_zero]
        exact hrow_i
      · by_cases huj : u = j
        · subst huj
          simp only [hui, ↓reduceIte, G.loopless, Bool.and_false, Bool.false_eq_true, zero_add, add_zero]
          exact hrow_j
        · simp only [hui, huj, ↓reduceIte, zero_add]
          exact hrow_other u hui huj
    have htotal : finSum (fun u => finSum (fun v => L u v)) = 2 + (2 * S1 + 2 * S2) := by
      have h1 : finSum (fun u => finSum (fun v => L u v)) =
          finSum (fun u =>
            (if u = i then 1 + S1 else 0) +
            ((if u = j then 1 + S2 else 0) +
             ((if G.adj i u && G.adj j u then (1 - φ u) * (1 - φ u) else 0) +
              (if G.adj i u && G.adj j u then φ u * φ u else 0)))) := by
        congr 1; funext u; exact hrow_decomp u
      rw [h1, finSum_add, finSum_add, finSum_add,
        finSum_single i (fun _ => 1 + S1), finSum_single j (fun _ => 1 + S2)]
      change (1 + S1) + ((1 + S2) + (S1 + S2)) = 2 + (2 * S1 + 2 * S2)
      have h21 : (2 : R) = 1 + 1 := (ofNat_add 1 1).symm
      rw [h21, right_distrib 1 1 S1, right_distrib 1 1 S2, one_mul, one_mul]
      rw [add_assoc (1 : R) S1 ((1 + S2) + (S1 + S2)),
        ← add_assoc S1 (1 + S2) (S1 + S2), ← add_assoc S1 1 S2,
        add_comm S1 1, add_assoc 1 S1 S2, add_assoc 1 (S1 + S2) (S1 + S2),
        ← add_assoc (1 : R) 1 ((S1 + S2) + (S1 + S2))]
      congr 1
      rw [add_assoc S1 S2 (S1 + S2), ← add_assoc S2 S1 S2, add_comm S2 S1,
        add_assoc S1 S2 S2, ← add_assoc S1 S1 (S2 + S2)]
    -- Show `t_ij ≤ 2 * S1 + 2 * S2`
    have htri_le : G.commonNeighbors i j ≤ 2 * S1 + 2 * S2 := by
      unfold FiniteGraph.commonNeighbors FiniteGraph.commonNeighborsNat
      rw [← finSum_indicator_eq_countP]
      have h2S : 2 * S1 + 2 * S2 = finSum (fun k : Fin n =>
          if G.adj i k && G.adj j k then 2 * ((1 - φ k) * (1 - φ k)) + 2 * (φ k * φ k) else 0) := by
        dsimp [S1, S2]
        rw [← finSum_add_const_mul, ← finSum_add_const_mul, ← finSum_add]
        congr 1; funext k
        cases (G.adj i k && G.adj j k) <;> simp [mul_zero, add_zero]
      rw [h2S]
      apply finSum_le
      intro k
      cases (G.adj i k && G.adj j k)
      · simp [le_refl]
      · simp only [↓reduceIte]; exact one_le_two_sq_add_two_sq (φ k)
    have hfinal := add_le_add_left htri_le 2
    rw [← htotal] at hfinal
    exact le_trans hfinal hsum_L_le
  -- Multiply by `1 / 2`!
  have hhalf := mul_le_mul_of_nonneg_left hdouble (div_nonneg zero_lt_one.1 h2pos.1)
  have hlhs : (1 / 2) * (2 + G.commonNeighbors i j) = 1 + G.commonNeighbors i j / 2 := by
    rw [left_distrib]
    have h1 : (1 / 2 : R) * 2 = 1 := by
      show (1 * (2 : R).inv) * 2 = 1; rw [one_mul, inv_mul_cancel h2pos.2.symm]
    have h2 : (1 / 2 : R) * G.commonNeighbors i j = G.commonNeighbors i j / 2 := by
      show (1 * (2 : R).inv) * G.commonNeighbors i j = G.commonNeighbors i j * (2 : R).inv
      rw [one_mul, mul_comm]
    rw [h1, h2]
  rwa [hlhs] at hhalf

/-- **Effective Conductance Triangle Lower Bound (Unconditional):**
    If `G_ij` is the Dirichlet effective conductance of an edge `(i, j) ∈ E`, then
    `1 + t_ij / 2 ≤ G_ij`. -/
theorem effectiveConductance_ge_one_add_half_triangles {n : Nat} (G : FiniteGraph n)
    {i j : Fin n} (hij : G.adj i j = true) {Gij : R}
    (hG : G.IsEffectiveConductance i j Gij) :
    1 + G.commonNeighbors i j / 2 ≤ Gij := by
  obtain ⟨φ, hφ, hE⟩ := hG.2
  rw [← hE]
  exact dirichletEnergy_ge_one_add_half_triangles G hij hφ

/-- **Dirichlet Degree Upper Bound (Unconditional):**
    For any edge `(i, j) ∈ E` with `2 < d_i + d_j` and effective conductance `G_ij`,
    `G_ij ≤ 1 + (d_i - 1)(d_j - 1) / (d_i + d_j - 2)`. -/
theorem effectiveConductance_le_degree_bound {n : Nat} (G : FiniteGraph n)
    {i j : Fin n} (hij : G.adj i j = true) (hd : 2 < G.degNat i + G.degNat j)
    {Gij : R} (hG : G.IsEffectiveConductance i j Gij) :
    Gij ≤ 1 + ((G.deg i - 1) * (G.deg j - 1)) / (G.deg i + G.deg j - 2) := by
  have hij_ne : i ≠ j := fun h => by
    subst h; rw [G.loopless] at hij; cases hij
  have hji : G.adj j i = true := by rw [G.symm]; exact hij
  have hdi1 : 1 ≤ G.degNat i := degNat_pos_of_adj G hij
  have hdj1 : 1 ≤ G.degNat j := degNat_pos_of_adj G hji
  let a : R := G.deg i - 1
  let b : R := G.deg j - 1
  have hab_eq : a + b = G.deg i + G.deg j - 2 := by
    dsimp [a, b]
    have h21 : (2 : R) = 1 + 1 := (ofNat_add 1 1).symm
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, h21, neg_add]
    rw [add_assoc (G.deg i) (-1), ← add_assoc (-1 : R) (G.deg j),
      add_comm (-1 : R) (G.deg j), add_assoc (G.deg j) (-1), ← add_assoc (G.deg i)]
  have hab_pos : 0 < a + b := by
    rw [hab_eq]
    have hpos : (0 : R) < ofNat (G.degNat i + G.degNat j - 2) := ofNat_pos (by omega)
    have hnat : G.deg i + G.deg j - 2 = ofNat (G.degNat i + G.degNat j - 2) := by
      unfold FiniteGraph.deg
      rw [← ofNat_add, sub_eq_add_neg]
      have h : ofNat (G.degNat i + G.degNat j) = ofNat (G.degNat i + G.degNat j - 2) + 2 := by
        have hnat' : G.degNat i + G.degNat j = (G.degNat i + G.degNat j - 2) + 2 := by omega
        rw [hnat', ofNat_add]; rfl
      rw [h, add_assoc, add_neg_cancel, add_zero]
    rwa [hnat]
  let c : R := a / (a + b)
  let φ : Fin n → R := fun u => if u = i then 1 else if u = j then 0 else c
  have hφ : FiniteGraph.IsBoundaryPotential i j φ := by
    refine ⟨by simp [φ], by simp [φ, hij_ne.symm]⟩
  have hle := hG.1 φ hφ
  -- Compute `G.dirichletEnergy φ` exactly!
  have h1mc : 1 - c = b / (a + b) := by
    dsimp [c]
    have hne := hab_pos.2.symm
    have h1 : (1 : R) = (a + b) / (a + b) := (mul_inv_cancel hne).symm
    rw [h1, sub_eq_add_neg]
    show (a + b) * (a + b).inv + -(a * (a + b).inv) = b * (a + b).inv
    rw [← neg_mul, ← right_distrib, add_comm a b, add_assoc b a (-a), add_neg_cancel, add_zero]
  have hE_eq : G.dirichletEnergy φ = 1 + (a * b) / (a + b) := by
    unfold FiniteGraph.dirichletEnergy
    have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
    -- Compute the double sum `∑_u ∑_v A_{uv} (φ u - φ v)^2`:
    -- For `u = i`: `1 + a * (1 - c)^2`
    -- For `u = j`: `1 + b * c^2`
    -- For `u ∉ {i, j}`: `if adj i u then (1 - c)^2 else 0` + `if adj j u then c^2 else 0`
    have hsum_i : finSum (fun v : Fin n => if G.adj i v then (φ i - φ v) * (φ i - φ v) else 0) =
        1 + a * ((1 - c) * (1 - c)) := by
      have hcongr : ∀ v : Fin n,
          (if G.adj i v then (φ i - φ v) * (φ i - φ v) else 0) =
          (if v = j then (1 : R) else 0) +
          ((1 - c) * (1 - c)) * (if G.adj i v && decide (v ≠ j) then (1 : R) else 0) := by
        intro v
        by_cases hvj : v = j
        · subst hvj
          simp only [↓reduceIte, hij, hφ.1, hφ.2, sub_eq_add_neg, neg_zero, add_zero, mul_one,
            ne_eq, not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, mul_zero]
        · by_cases hvi : v = i
          · subst hvi
            simp only [G.loopless, Bool.false_eq_true, ↓reduceIte, hvj, Bool.false_and, mul_zero, add_zero]
          · simp only [hvj, ↓reduceIte, zero_add, ne_eq, not_false_eq_true, decide_true, Bool.and_true]
            cases h : G.adj i v
            · simp [mul_zero]
            · simp only [↓reduceIte, hφ.1, mul_one]
              have hφv : φ v = c := by simp [φ, hvi, hvj]
              rw [hφv]
      have h1 : finSum (fun v => if G.adj i v then (φ i - φ v) * (φ i - φ v) else 0) =
          finSum (fun v => (if v = j then (1 : R) else 0) +
            ((1 - c) * (1 - c)) * (if G.adj i v && decide (v ≠ j) then (1 : R) else 0)) := by
        congr 1; funext v; exact hcongr v
      rw [h1, finSum_add, finSum_single j (fun _ => (1 : R)), finSum_add_const_mul]
      -- Show `finSum (if adj i v ∧ v ≠ j then 1 else 0) = a = deg i - 1`
      have hcnt : finSum (fun v : Fin n => if G.adj i v && decide (v ≠ j) then (1 : R) else 0) = a := by
        have hsplit : ∀ v : Fin n,
            (if G.adj i v then (1 : R) else 0) =
            (if v = j then (1 : R) else 0) + (if G.adj i v && decide (v ≠ j) then (1 : R) else 0) := by
          intro v
          by_cases hvj : v = j
          · subst hvj; simp [hij, add_zero]
          · simp [hvj, zero_add]
        have hsum : G.deg i = 1 + finSum (fun v : Fin n => if G.adj i v && decide (v ≠ j) then (1 : R) else 0) := by
          unfold FiniteGraph.deg FiniteGraph.degNat
          rw [← finSum_indicator_eq_countP]
          have h2 : finSum (fun v => if G.adj i v then (1 : R) else 0) =
              finSum (fun v => (if v = j then (1 : R) else 0) +
                (if G.adj i v && decide (v ≠ j) then (1 : R) else 0)) := by
            congr 1; funext v; exact hsplit v
          rw [h2, finSum_add, finSum_single j (fun _ => (1 : R))]
        dsimp [a]
        rw [hsum, sub_eq_add_neg, add_comm 1, add_assoc, add_neg_cancel, add_zero]
      rw [hcnt, mul_comm]
    have hsum_j : finSum (fun v : Fin n => if G.adj j v then (φ j - φ v) * (φ j - φ v) else 0) =
        1 + b * (c * c) := by
      have hcongr : ∀ v : Fin n,
          (if G.adj j v then (φ j - φ v) * (φ j - φ v) else 0) =
          (if v = i then (1 : R) else 0) +
          (c * c) * (if G.adj j v && decide (v ≠ i) then (1 : R) else 0) := by
        intro v
        by_cases hvi : v = i
        · subst hvi
          simp only [↓reduceIte, hji, hφ.1, hφ.2, sub_eq_add_neg, zero_add, mul_neg,
            neg_neg, mul_one, ne_eq, not_true_eq_false, decide_false, Bool.and_false,
            Bool.false_eq_true, mul_zero, add_zero]
        · by_cases hvj : v = j
          · subst hvj
            simp only [G.loopless, Bool.false_eq_true, ↓reduceIte, hvi, Bool.false_and, mul_zero, add_zero]
          · simp only [hvi, ↓reduceIte, zero_add, ne_eq, not_false_eq_true, decide_true, Bool.and_true]
            cases h : G.adj j v
            · simp [mul_zero]
            · simp only [↓reduceIte, hφ.2, mul_one, sub_eq_add_neg, zero_add, neg_mul, mul_neg, neg_neg]
              have hφv : φ v = c := by simp [φ, hvi, hvj]
              rw [hφv]
      have h1 : finSum (fun v => if G.adj j v then (φ j - φ v) * (φ j - φ v) else 0) =
          finSum (fun v => (if v = i then (1 : R) else 0) +
            (c * c) * (if G.adj j v && decide (v ≠ i) then (1 : R) else 0)) := by
        congr 1; funext v; exact hcongr v
      rw [h1, finSum_add, finSum_single i (fun _ => (1 : R)), finSum_add_const_mul]
      have hcnt : finSum (fun v : Fin n => if G.adj j v && decide (v ≠ i) then (1 : R) else 0) = b := by
        have hsplit : ∀ v : Fin n,
            (if G.adj j v then (1 : R) else 0) =
            (if v = i then (1 : R) else 0) + (if G.adj j v && decide (v ≠ i) then (1 : R) else 0) := by
          intro v
          by_cases hvi : v = i
          · subst hvi; simp [hji, add_zero]
          · simp [hvi, zero_add]
        have hsum : G.deg j = 1 + finSum (fun v : Fin n => if G.adj j v && decide (v ≠ i) then (1 : R) else 0) := by
          unfold FiniteGraph.deg FiniteGraph.degNat
          rw [← finSum_indicator_eq_countP]
          have h2 : finSum (fun v => if G.adj j v then (1 : R) else 0) =
              finSum (fun v => (if v = i then (1 : R) else 0) +
                (if G.adj j v && decide (v ≠ i) then (1 : R) else 0)) := by
            congr 1; funext v; exact hsplit v
          rw [h2, finSum_add, finSum_single i (fun _ => (1 : R))]
        dsimp [b]
        rw [hsum, sub_eq_add_neg, add_comm 1, add_assoc, add_neg_cancel, add_zero]
      rw [hcnt, mul_comm]
    have hsum_other : ∀ u : Fin n, u ≠ i → u ≠ j →
        finSum (fun v : Fin n => if G.adj u v then (φ u - φ v) * (φ u - φ v) else 0) =
        ((1 - c) * (1 - c)) * (if G.adj i u && decide (u ≠ j) then (1 : R) else 0) +
        (c * c) * (if G.adj j u && decide (u ≠ i) then (1 : R) else 0) := by
      intro u hui huj
      have hφu : φ u = c := by simp [φ, hui, huj]
      have hcongr : ∀ v : Fin n,
          (if G.adj u v then (φ u - φ v) * (φ u - φ v) else 0) =
          (if v = i then (if G.adj u i then (1 - c) * (1 - c) else 0) else 0) +
          (if v = j then (if G.adj u j then c * c else 0) else 0) := by
        intro v
        by_cases hvi : v = i
        · subst hvi
          simp only [↓reduceIte, hij_ne, add_zero, hφu, hφ.1]
          cases G.adj u v
          · rfl
          · simp only [↓reduceIte]
            have h : c - 1 = -(1 - c) := by
              rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
            rw [h, neg_mul, mul_neg, neg_neg]
        · by_cases hvj : v = j
          · subst hvj
            simp only [hvi, ↓reduceIte, zero_add, hφu, hφ.2, sub_eq_add_neg, neg_zero, add_zero]
          · have hφv : φ v = c := by simp [φ, hvi, hvj]
            simp only [hvi, hvj, ↓reduceIte, add_zero, hφu, hφv, sub_eq_add_neg, add_neg_cancel, mul_zero]
            split <;> rfl
      have h1 : finSum (fun v => if G.adj u v then (φ u - φ v) * (φ u - φ v) else 0) =
          finSum (fun v =>
            (if v = i then (if G.adj u i then (1 - c) * (1 - c) else 0) else 0) +
            (if v = j then (if G.adj u j then c * c else 0) else 0)) := by
        congr 1; funext v; exact hcongr v
      rw [h1, finSum_add,
        finSum_single i (fun _ => if G.adj u i then (1 - c) * (1 - c) else 0),
        finSum_single j (fun _ => if G.adj u j then c * c else 0)]
      rw [G.symm u i, G.symm u j]
      simp only [ne_eq, huj, not_false_eq_true, decide_true, Bool.and_true, hui]
      cases G.adj i u <;> cases G.adj j u <;> simp [mul_zero, mul_one]
    -- Sum over all `u : Fin n`!
    have htotal : finSum (fun u => finSum (fun v => if G.adj u v then (φ u - φ v) * (φ u - φ v) else 0)) =
        2 * (1 + a * ((1 - c) * (1 - c)) + b * (c * c)) := by
      have hdecomp : ∀ u : Fin n,
          finSum (fun v => if G.adj u v then (φ u - φ v) * (φ u - φ v) else 0) =
          (if u = i then 1 + a * ((1 - c) * (1 - c)) else 0) +
          ((if u = j then 1 + b * (c * c) else 0) +
           (((1 - c) * (1 - c)) * (if G.adj i u && decide (u ≠ j) then (1 : R) else 0) +
            (c * c) * (if G.adj j u && decide (u ≠ i) then (1 : R) else 0))) := by
        intro u
        by_cases hui : u = i
        · subst hui
          simp only [↓reduceIte, hij_ne, G.loopless, Bool.false_and, Bool.false_eq_true,
            ne_eq, not_true_eq_false, decide_false, Bool.and_false, mul_zero, add_zero]
          exact hsum_i
        · by_cases huj : u = j
          · subst huj
            simp only [hui, ↓reduceIte, G.loopless, Bool.false_and, Bool.false_eq_true,
              ne_eq, not_true_eq_false, decide_false, Bool.and_false, mul_zero, zero_add, add_zero]
            exact hsum_j
          · simp only [hui, huj, ↓reduceIte, zero_add]
            exact hsum_other u hui huj
      have h1 : finSum (fun u => finSum (fun v => if G.adj u v then (φ u - φ v) * (φ u - φ v) else 0)) =
          finSum (fun u =>
            (if u = i then 1 + a * ((1 - c) * (1 - c)) else 0) +
            ((if u = j then 1 + b * (c * c) else 0) +
             (((1 - c) * (1 - c)) * (if G.adj i u && decide (u ≠ j) then (1 : R) else 0) +
              (c * c) * (if G.adj j u && decide (u ≠ i) then (1 : R) else 0)))) := by
        congr 1; funext u; exact hdecomp u
      rw [h1, finSum_add, finSum_add, finSum_add,
        finSum_single i (fun _ => 1 + a * ((1 - c) * (1 - c))),
        finSum_single j (fun _ => 1 + b * (c * c)),
        finSum_add_const_mul, finSum_add_const_mul]
      -- Reuse `a` and `b` counts
      have hcnt_a : finSum (fun u : Fin n => if G.adj i u && decide (u ≠ j) then (1 : R) else 0) = a := by
        have hsplit : ∀ v : Fin n,
            (if G.adj i v then (1 : R) else 0) =
            (if v = j then (1 : R) else 0) + (if G.adj i v && decide (v ≠ j) then (1 : R) else 0) := by
          intro v; by_cases hvj : v = j
          · subst hvj; simp [hij, add_zero]
          · simp [hvj, zero_add]
        have hsum : G.deg i = 1 + finSum (fun v : Fin n => if G.adj i v && decide (v ≠ j) then (1 : R) else 0) := by
          unfold FiniteGraph.deg FiniteGraph.degNat
          rw [← finSum_indicator_eq_countP]
          have h2 : finSum (fun v => if G.adj i v then (1 : R) else 0) =
              finSum (fun v => (if v = j then (1 : R) else 0) +
                (if G.adj i v && decide (v ≠ j) then (1 : R) else 0)) := by
            congr 1; funext v; exact hsplit v
          rw [h2, finSum_add, finSum_single j (fun _ => (1 : R))]
        dsimp [a]; rw [hsum, sub_eq_add_neg, add_comm 1, add_assoc, add_neg_cancel, add_zero]
      have hcnt_b : finSum (fun u : Fin n => if G.adj j u && decide (u ≠ i) then (1 : R) else 0) = b := by
        have hsplit : ∀ v : Fin n,
            (if G.adj j v then (1 : R) else 0) =
            (if v = i then (1 : R) else 0) + (if G.adj j v && decide (v ≠ i) then (1 : R) else 0) := by
          intro v; by_cases hvi : v = i
          · subst hvi; simp [hji, add_zero]
          · simp [hvi, zero_add]
        have hsum : G.deg j = 1 + finSum (fun v : Fin n => if G.adj j v && decide (v ≠ i) then (1 : R) else 0) := by
          unfold FiniteGraph.deg FiniteGraph.degNat
          rw [← finSum_indicator_eq_countP]
          have h2 : finSum (fun v => if G.adj j v then (1 : R) else 0) =
              finSum (fun v => (if v = i then (1 : R) else 0) +
                (if G.adj j v && decide (v ≠ i) then (1 : R) else 0)) := by
            congr 1; funext v; exact hsplit v
          rw [h2, finSum_add, finSum_single i (fun _ => (1 : R))]
        dsimp [b]; rw [hsum, sub_eq_add_neg, add_comm 1, add_assoc, add_neg_cancel, add_zero]
      rw [hcnt_a, hcnt_b, mul_comm ((1 - c) * (1 - c)) a, mul_comm (c * c) b]
      have h21 : (2 : R) = 1 + 1 := (ofNat_add 1 1).symm
      rw [h21, right_distrib 1 1, one_mul]
      let X := a * ((1 - c) * (1 - c))
      let Y := b * (c * c)
      change (1 + X) + ((1 + Y) + (X + Y)) = (1 + X + Y) + (1 + X + Y)
      rw [add_assoc 1 X Y]
      have hrearr : (1 + X) + ((1 + Y) + (X + Y)) = (1 + (X + Y)) + (1 + (X + Y)) := by
        rw [add_assoc (1 : R) X ((1 + Y) + (X + Y)), ← add_assoc X (1 + Y) (X + Y),
          ← add_assoc X 1 Y, add_comm X 1, add_assoc 1 X Y,
          add_assoc (1 : R) (X + Y) (X + Y), ← add_assoc (1 : R) 1 ((X + Y) + (X + Y)),
          add_assoc (1 : R) 1 ((X + Y) + (X + Y)), ← add_assoc (1 : R) (X + Y) (X + Y),
          add_comm (1 : R) (X + Y), add_assoc (X + Y) 1 (X + Y),
          ← add_assoc (1 : R) (X + Y) (1 + (X + Y))]
        rw [add_comm (1 : R) (X + Y)]
      exact hrearr
    rw [htotal]
    have hhalf2 : (1 / 2 : R) * (2 * (1 + a * ((1 - c) * (1 - c)) + b * (c * c))) =
        1 + a * ((1 - c) * (1 - c)) + b * (c * c) := by
      show (1 * (2 : R).inv) * (2 * (1 + a * ((1 - c) * (1 - c)) + b * (c * c))) = _
      rw [one_mul, ← mul_assoc, inv_mul_cancel h2pos.2.symm, one_mul]
    rw [hhalf2, add_assoc 1]
    congr 1
    -- Algebra: `a * (b/(a+b))^2 + b * (a/(a+b))^2 = (a * b) / (a + b)`!
    rw [h1mc]
    dsimp [c]
    have hne := hab_pos.2.symm
    show a * ((b * (a + b).inv) * (b * (a + b).inv)) +
         b * ((a * (a + b).inv) * (a * (a + b).inv)) = (a * b) * (a + b).inv
    have ht1 : a * ((b * (a + b).inv) * (b * (a + b).inv)) =
        (a * b) * (b * ((a + b).inv * (a + b).inv)) := by
      rw [mul_assoc b (a + b).inv (b * (a + b).inv),
        ← mul_assoc (a + b).inv b (a + b).inv, mul_comm (a + b).inv b,
        mul_assoc b (a + b).inv (a + b).inv, ← mul_assoc a b (b * ((a + b).inv * (a + b).inv))]
    have ht2 : b * ((a * (a + b).inv) * (a * (a + b).inv)) =
        (a * b) * (a * ((a + b).inv * (a + b).inv)) := by
      rw [mul_assoc a (a + b).inv (a * (a + b).inv),
        ← mul_assoc (a + b).inv a (a + b).inv, mul_comm (a + b).inv a,
        mul_assoc a (a + b).inv (a + b).inv, ← mul_assoc b a (a * ((a + b).inv * (a + b).inv)),
        mul_comm b a]
    rw [ht1, ht2, ← left_distrib, ← right_distrib, add_comm b a,
      ← mul_assoc (a + b) (a + b).inv (a + b).inv, mul_inv_cancel hne, one_mul]
  rw [hE_eq, hab_eq] at hle
  exact hle

/-! ### Part 4: Optimal Transport & Ollivier–Ricci Curvature (Theorem A) -/

namespace FiniteGraph

variable {n : Nat} (G : FiniteGraph n)

/-- Simple random walk one-step neighborhood distribution `μ_i(u) = 1/d_i` if `u ∈ ∂_i`, else `0`. -/
noncomputable def srwDist (i u : Fin n) : R :=
  if G.adj i u then 1 / G.deg i else 0

/-- A transport coupling `γ` between `μ_i` and `μ_j` on `Fin n × Fin n`. -/
def IsCoupling (i j : Fin n) (γ : Fin n → Fin n → R) : Prop :=
  (∀ u v, 0 ≤ γ u v) ∧
  (∀ u, finSum (fun v => γ u v) = G.srwDist i u) ∧
  (∀ v, finSum (fun u => γ u v) = G.srwDist j v)

/-- Transport cost `∑_{u, v} dist(u, v) γ(u, v)` of a coupling `γ` under a graph metric `dist`. -/
noncomputable def couplingCost (dist : Fin n → Fin n → Nat) (γ : Fin n → Fin n → R) : R :=
  finSum (fun u : Fin n => finSum (fun v : Fin n => ofNat (dist u v) * γ u v))

/-- Ollivier–Ricci curvature `κ(i, j) = 1 - W_1(μ_i, μ_j)` characterized via optimal couplings:
    `κ = sup_γ (1 - cost(γ))` attained by an optimal coupling `γ*`. -/
def IsOllivierRicci (dist : Fin n → Fin n → Nat) (i j : Fin n) (κ : R) : Prop :=
  (∀ γ, G.IsCoupling i j γ → 1 - couplingCost dist γ ≤ κ) ∧
  (∃ γ, G.IsCoupling i j γ ∧ 1 - couplingCost dist γ = κ)

theorem sum_srwDist_eq_one {i : Fin n} (hdi : 0 < G.degNat i) :
    finSum (fun u : Fin n => G.srwDist i u) = 1 := by
  unfold srwDist
  have h1 : finSum (fun u : Fin n => if G.adj i u then 1 / G.deg i else 0) =
      (1 / G.deg i) * finSum (fun u : Fin n => if G.adj i u then (1 : R) else 0) := by
    rw [← finSum_add_const_mul]
    congr 1; funext u
    cases G.adj i u <;> simp [mul_one, mul_zero]
  rw [h1, finSum_indicator_eq_countP]
  change (1 / G.deg i) * G.deg i = 1
  have hpos : (0 : R) < G.deg i := ofNat_pos hdi
  show (1 * (G.deg i).inv) * G.deg i = 1
  rw [one_mul, inv_mul_cancel hpos.2.symm]

end FiniteGraph

/-- **Jost–Liu Coupling Lower Bound on `W_1` (Unconditional):**
    For any transport coupling `γ` between `μ_i` and `μ_j` and any metric `dist` with
    `u ≠ v → 1 ≤ dist u v`,
    `1 - t_ij / D_ij ≤ couplingCost dist γ`. -/
theorem couplingCost_ge_one_sub_triangles_div_dMaxPair {n : Nat} (G : FiniteGraph n)
    {dist : Fin n → Fin n → Nat} (hdist : ∀ u v : Fin n, u ≠ v → 1 ≤ dist u v)
    {i j : Fin n} (hdi : 0 < G.degNat i) (_hdj : 0 < G.degNat j)
    {γ : Fin n → Fin n → R} (hγ : G.IsCoupling i j γ) :
    1 - G.commonNeighbors i j / G.dMaxPair i j ≤ FiniteGraph.couplingCost dist γ := by
  have hDpos : 0 < G.dMaxPair i j :=
    lt_of_lt_of_le (ofNat_pos hdi) (G.le_dMaxPair_left i j)
  -- Step 1: `∑_u ∑_v γ u v = 1`
  have htot : finSum (fun u => finSum (fun v => γ u v)) = 1 := by
    have h1 : finSum (fun u => finSum (fun v => γ u v)) = finSum (fun u => G.srwDist i u) := by
      congr 1; funext u; exact hγ.2.1 u
    rw [h1, G.sum_srwDist_eq_one hdi]
  -- Step 2: `1 - ∑_u γ u u ≤ couplingCost dist γ`
  have hdiag_le : 1 - finSum (fun u => γ u u) ≤ FiniteGraph.couplingCost dist γ := by
    unfold FiniteGraph.couplingCost
    have hsplit : finSum (fun u => finSum (fun v => γ u v)) =
        finSum (fun u => γ u u) + finSum (fun u => finSum (fun v => if u = v then 0 else γ u v)) := by
      rw [← finSum_add]
      congr 1; funext u
      have hr : finSum (fun v => γ u v) =
          finSum (fun v => (if v = u then γ u v else 0) + (if u = v then 0 else γ u v)) := by
        congr 1; funext v
        by_cases huv : u = v
        · subst huv; simp [add_zero]
        · have hvu : v ≠ u := fun h => huv h.symm
          simp [huv, hvu, zero_add]
      rw [hr, finSum_add, finSum_single u (fun v => γ u v)]
    have hoff_le : finSum (fun u => finSum (fun v => if u = v then 0 else γ u v)) ≤
        finSum (fun u => finSum (fun v => ofNat (dist u v) * γ u v)) := by
      apply finSum_le; intro u; apply finSum_le; intro v
      by_cases huv : u = v
      · subst huv; simp only [↓reduceIte]
        exact mul_nonneg (ofNat_nonneg _) (hγ.1 u u)
      · simp only [huv, ↓reduceIte]
        have h1 : (1 : R) ≤ ofNat (dist u v) := ofNat_le.mpr (hdist u v huv)
        have hmul := mul_le_mul_of_nonneg_right h1 (hγ.1 u v)
        rwa [one_mul] at hmul
    have hsub : 1 - finSum (fun u => γ u u) =
        finSum (fun u => finSum (fun v => if u = v then 0 else γ u v)) := by
      rw [← htot, hsplit, sub_eq_add_neg, add_comm (finSum (fun u => γ u u)),
        add_assoc, add_neg_cancel, add_zero]
    rwa [hsub]
  -- Step 3: `∑_u γ u u ≤ t_ij / D_ij`
  have hdiag_ub : finSum (fun u => γ u u) ≤ G.commonNeighbors i j / G.dMaxPair i j := by
    have hterm : ∀ u : Fin n, γ u u ≤
        if G.adj i u && G.adj j u then 1 / G.dMaxPair i j else 0 := by
      intro u
      have hle_i : γ u u ≤ G.srwDist i u := by
        rw [← hγ.2.1 u]
        exact finSum_single_le (fun v => hγ.1 u v) u
      have hle_j : γ u u ≤ G.srwDist j u := by
        rw [← hγ.2.2 u]
        exact finSum_single_le (fun w => hγ.1 w u) u
      cases hi : G.adj i u
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        unfold FiniteGraph.srwDist at hle_i
        simpa [hi] using hle_i
      · cases hj : G.adj j u
        · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          unfold FiniteGraph.srwDist at hle_j
          simpa [hj] using hle_j
        · simp only [Bool.and_self, ↓reduceIte]
          unfold FiniteGraph.srwDist at hle_i hle_j
          simp only [hi, hj, ↓reduceIte] at hle_i hle_j
          -- Either `D_ij = d_i` or `D_ij = d_j`
          by_cases hcmp : G.degNat i ≤ G.degNat j
          · have hD : G.dMaxPair i j = G.deg j := by
              unfold FiniteGraph.dMaxPair FiniteGraph.dMaxPairNat
              rw [Nat.max_eq_right hcmp]; rfl
            rw [hD]; exact hle_j
          · have hD : G.dMaxPair i j = G.deg i := by
              unfold FiniteGraph.dMaxPair FiniteGraph.dMaxPairNat
              rw [Nat.max_eq_left (by omega)]; rfl
            rw [hD]; exact hle_i
    have hsum_le := finSum_le hterm
    have hrhs : finSum (fun u : Fin n => if G.adj i u && G.adj j u then 1 / G.dMaxPair i j else 0) =
        G.commonNeighbors i j / G.dMaxPair i j := by
      have h1 : finSum (fun u : Fin n => if G.adj i u && G.adj j u then 1 / G.dMaxPair i j else 0) =
          (1 / G.dMaxPair i j) * finSum (fun u : Fin n => if G.adj i u && G.adj j u then (1 : R) else 0) := by
        rw [← finSum_add_const_mul]
        congr 1; funext u
        cases (G.adj i u && G.adj j u) <;> simp [mul_one, mul_zero]
      rw [h1, finSum_indicator_eq_countP]
      change (1 * (G.dMaxPair i j).inv) * G.commonNeighbors i j = G.commonNeighbors i j * (G.dMaxPair i j).inv
      rw [one_mul, mul_comm]
    rwa [hrhs] at hsum_le
  -- Combine Steps 2 and 3
  have hcomb : 1 - G.commonNeighbors i j / G.dMaxPair i j ≤ 1 - finSum (fun u => γ u u) := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact add_le_add_left (neg_le_neg hdiag_ub) 1
  exact le_trans hcomb hdiag_le

/-- **Jost–Liu Curvature Upper Bound (2014):**
    `κ(i, j) ≤ t_ij / D_ij` and consequently `D_ij * κ_+(i, j) ≤ t_ij`. -/
theorem ollivierRicci_le_triangles_div_dMaxPair {n : Nat} (G : FiniteGraph n)
    {dist : Fin n → Fin n → Nat} (hdist : ∀ u v : Fin n, u ≠ v → 1 ≤ dist u v)
    {i j : Fin n} (hdi : 0 < G.degNat i) (hdj : 0 < G.degNat j)
    {κ : R} (hκ : G.IsOllivierRicci dist i j κ) :
    κ ≤ G.commonNeighbors i j / G.dMaxPair i j := by
  obtain ⟨γ, hγ, hκ_eq⟩ := hκ.2
  rw [← hκ_eq]
  have hcost := couplingCost_ge_one_sub_triangles_div_dMaxPair G hdist hdi hdj hγ
  have h1 := neg_le_neg hcost
  have h2 := add_le_add_left h1 1
  rw [sub_eq_add_neg, neg_add, neg_neg] at h2
  rw [sub_eq_add_neg]
  have hl : 1 + (-1 + G.commonNeighbors i j / G.dMaxPair i j) = G.commonNeighbors i j / G.dMaxPair i j := by
    rw [← add_assoc, add_neg_cancel, zero_add]
  rwa [hl] at h2

theorem dMaxPair_mul_kplus_le_triangles {n : Nat} (G : FiniteGraph n)
    {dist : Fin n → Fin n → Nat} (hdist : ∀ u v : Fin n, u ≠ v → 1 ≤ dist u v)
    {i j : Fin n} (hdi : 0 < G.degNat i) (hdj : 0 < G.degNat j)
    {κ : R} (hκ : G.IsOllivierRicci dist i j κ) :
    G.dMaxPair i j * rmax 0 κ ≤ G.commonNeighbors i j := by
  have hDpos : 0 < G.dMaxPair i j :=
    lt_of_lt_of_le (ofNat_pos hdi) (G.le_dMaxPair_left i j)
  have hle := ollivierRicci_le_triangles_div_dMaxPair G hdist hdi hdj hκ
  have hkp : rmax 0 κ ≤ G.commonNeighbors i j / G.dMaxPair i j := by
    unfold rmax
    by_cases h0 : 0 ≤ κ
    · simp only [h0, ↓reduceIte]; exact hle
    · simp only [h0, ↓reduceIte]
      exact div_nonneg (ofNat_nonneg _) hDpos.1
  have hmul := mul_le_mul_of_nonneg_left hkp hDpos.1
  have hr : G.dMaxPair i j * (G.commonNeighbors i j / G.dMaxPair i j) = G.commonNeighbors i j := by
    rw [mul_comm, mul_div_cancel hDpos.2.symm]
  rwa [hr] at hmul

/-- **Theorem A (Optimal-Transport to Effective Conductance Sandwich — Unconditional):**
    For any edge `(i, j) ∈ E` with `2 < d_i + d_j`, Ollivier–Ricci curvature `κ`,
    and Dirichlet effective conductance `G_ij`:
    `1 + (D_ij / 2) * κ_+ ≤ 1 + t_ij / 2 ≤ G_ij ≤ 1 + (d_i - 1)(d_j - 1) / (d_i + d_j - 2)`. -/
theorem theoremA_curvature_conductance_sandwich {n : Nat} (G : FiniteGraph n)
    {dist : Fin n → Fin n → Nat} (hdist : ∀ u v : Fin n, u ≠ v → 1 ≤ dist u v)
    {i j : Fin n} (hij : G.adj i j = true) (hd : 2 < G.degNat i + G.degNat j)
    {κ Gij : R} (hκ : G.IsOllivierRicci dist i j κ) (hG : G.IsEffectiveConductance i j Gij) :
    (1 + (G.dMaxPair i j / 2) * rmax 0 κ ≤ 1 + G.commonNeighbors i j / 2) ∧
    (1 + G.commonNeighbors i j / 2 ≤ Gij) ∧
    (Gij ≤ 1 + ((G.deg i - 1) * (G.deg j - 1)) / (G.deg i + G.deg j - 2)) := by
  have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
  have hji : G.adj j i = true := by rw [G.symm]; exact hij
  have hdi : 0 < G.degNat i := degNat_pos_of_adj G hij
  have hdj : 0 < G.degNat j := degNat_pos_of_adj G hji
  refine ⟨?_, effectiveConductance_ge_one_add_half_triangles G hij hG,
          effectiveConductance_le_degree_bound G hij hd hG⟩
  have h1 := dMaxPair_mul_kplus_le_triangles G hdist hdi hdj hκ
  have h2 := div_le_div_of_nonneg_right h1 h2pos.1
  have hl : (G.dMaxPair i j * rmax 0 κ) / 2 = (G.dMaxPair i j / 2) * rmax 0 κ := by
    show (G.dMaxPair i j * rmax 0 κ) * (2 : R).inv = (G.dMaxPair i j * (2 : R).inv) * rmax 0 κ
    rw [mul_assoc, mul_comm (rmax 0 κ) (2 : R).inv, ← mul_assoc]
  rw [hl] at h2
  exact add_le_add_left h2 1

/-! ### Part 5: Sharpness of Theorem A on Complete Graphs `K_n` -/

/-- The complete graph `K_n` on `n` vertices. -/
def completeGraph (n : Nat) : FiniteGraph n where
  adj := fun i j => decide (i ≠ j)
  symm := fun i j => by
    by_cases h : i = j
    · subst h; simp
    · have hji : j ≠ i := fun e => h e.symm
      simp [h, hji]
  loopless := fun i => by simp

/-- Shortest-path metric on `K_n` (discrete metric: `0` if `u = v`, `1` otherwise). -/
def discreteDist {n : Nat} (u v : Fin n) : Nat :=
  if u = v then 0 else 1

theorem completeGraph_degNat {n : Nat} (i : Fin n) :
    (completeGraph n).degNat i = n - 1 := by
  have h1 : (completeGraph n).deg i = ofNat (n - 1) := by
    unfold FiniteGraph.deg FiniteGraph.degNat
    rw [← finSum_indicator_eq_countP]
    have hsplit : ∀ k : Fin n, (1 : R) =
        (if k = i then (1 : R) else 0) + (if (completeGraph n).adj i k then (1 : R) else 0) := by
      intro k
      by_cases hki : k = i
      · subst hki; simp [completeGraph, add_zero]
      · have hik : i ≠ k := fun h => hki h.symm
        simp [completeGraph, hki, hik, zero_add]
    have hsum : ofNat n = 1 + finSum (fun k : Fin n => if (completeGraph n).adj i k then (1 : R) else 0) := by
      have hconst : ofNat n = finSum (fun _ : Fin n => (1 : R)) := by rw [finSum_const, mul_one]
      rw [hconst]
      have h2 : finSum (fun _ : Fin n => (1 : R)) =
          finSum (fun k : Fin n => (if k = i then (1 : R) else 0) +
            (if (completeGraph n).adj i k then (1 : R) else 0)) := by
        congr 1; funext k; exact hsplit k
      rw [h2, finSum_add, finSum_single i (fun _ => (1 : R))]
    have hn1 : 1 ≤ n := by have := i.isLt; omega
    have hsub : ofNat n = 1 + ofNat (n - 1) := by
      have hnat : n = 1 + (n - 1) := by omega
      have h2 := congrArg ofNat hnat
      rw [ofNat_add] at h2
      exact h2
    rw [hsub] at hsum
    have := congrArg (fun x => -1 + x) hsum
    dsimp at this
    rw [← add_assoc, neg_add_cancel, zero_add, ← add_assoc, neg_add_cancel, zero_add] at this
    exact this.symm
  exact Nat.le_antisymm (ofNat_le.mp (h1 ▸ le_refl _)) (ofNat_le.mp (h1.symm ▸ le_refl _))

theorem completeGraph_commonNeighborsNat {n : Nat} {i j : Fin n} (hij : i ≠ j) :
    (completeGraph n).commonNeighborsNat i j = n - 2 := by
  have h1 : (completeGraph n).commonNeighbors i j = ofNat (n - 2) := by
    unfold FiniteGraph.commonNeighbors FiniteGraph.commonNeighborsNat
    rw [← finSum_indicator_eq_countP]
    have hsplit : ∀ k : Fin n, (1 : R) =
        (if k = i then (1 : R) else 0) +
        ((if k = j then (1 : R) else 0) +
         (if (completeGraph n).adj i k && (completeGraph n).adj j k then (1 : R) else 0)) := by
      intro k
      by_cases hki : k = i
      · subst hki; simp [completeGraph, hij, add_zero]
      · by_cases hkj : k = j
        · subst hkj; simp [completeGraph, hki, zero_add, add_zero]
        · have hik : i ≠ k := fun h => hki h.symm
          have hjk : j ≠ k := fun h => hkj h.symm
          simp [completeGraph, hki, hkj, hik, hjk, zero_add]
    have hsum : ofNat n = 2 + finSum (fun k : Fin n =>
        if (completeGraph n).adj i k && (completeGraph n).adj j k then (1 : R) else 0) := by
      have hconst : ofNat n = finSum (fun _ : Fin n => (1 : R)) := by rw [finSum_const, mul_one]
      rw [hconst]
      have h2 : finSum (fun _ : Fin n => (1 : R)) =
          finSum (fun k : Fin n => (if k = i then (1 : R) else 0) +
            ((if k = j then (1 : R) else 0) +
             (if (completeGraph n).adj i k && (completeGraph n).adj j k then (1 : R) else 0))) := by
        congr 1; funext k; exact hsplit k
      rw [h2, finSum_add, finSum_add, finSum_single i (fun _ => (1 : R)),
        finSum_single j (fun _ => (1 : R)), ← add_assoc]
      have h21 : (1 : R) + 1 = 2 := ofNat_add 1 1
      rw [h21]
    have hn2 : 2 ≤ n := by
      have hi := i.isLt; have hj := j.isLt
      by_cases h : i.val = j.val
      · exact absurd (Fin.ext h) hij
      · omega
    have hsub : ofNat n = 2 + ofNat (n - 2) := by
      have hnat : n = 2 + (n - 2) := by omega
      have h2 := congrArg ofNat hnat
      rw [ofNat_add] at h2
      exact h2
    rw [hsub] at hsum
    have := congrArg (fun x => -2 + x) hsum
    dsimp at this
    rw [← add_assoc, neg_add_cancel, zero_add, ← add_assoc, neg_add_cancel, zero_add] at this
    exact this.symm
  exact Nat.le_antisymm (ofNat_le.mp (h1 ▸ le_refl _)) (ofNat_le.mp (h1.symm ▸ le_refl _))

/-- **Sharpness of Theorem A on every Complete Graph `K_n` (`n ≥ 2`):**
    For every edge `(i, j)` in `K_n`, `G_ij = n / 2`, `κ(i, j) = (n - 2) / (n - 1)`,
    and all four expressions in Theorem A equal `n / 2`! -/
theorem completeGraph_effectiveConductance {n : Nat} (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    (completeGraph n).IsEffectiveConductance i j (ofNat n / 2) := by
  have hij_adj : (completeGraph n).adj i j = true := by simp [completeGraph, hij]
  have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
  have htri : (completeGraph n).commonNeighbors i j = ofNat (n - 2) := by
    unfold FiniteGraph.commonNeighbors; rw [completeGraph_commonNeighborsNat hij]
  have hhalf_eq : 1 + (completeGraph n).commonNeighbors i j / 2 = ofNat n / 2 := by
    rw [htri]
    have h1 : (1 : R) = (2 : R) / 2 := (mul_inv_cancel h2pos.2.symm).symm
    rw [h1]
    show (2 : R) * (2 : R).inv + ofNat (n - 2) * (2 : R).inv = ofNat n * (2 : R).inv
    rw [← right_distrib]
    have hsum : (2 : R) + ofNat (n - 2) = ofNat n := by
      have hnat : 2 + (n - 2) = n := by omega
      have h2 := congrArg ofNat hnat
      rw [ofNat_add] at h2
      exact h2
    rw [hsum]
  constructor
  · intro φ hφ
    rw [← hhalf_eq]
    exact dirichletEnergy_ge_one_add_half_triangles (completeGraph n) hij_adj hφ
  · -- Witness potential: `φ(i) = 1`, `φ(j) = 0`, `φ(k) = 1/2` for `k ∉ {i, j}`
    let φ : Fin n → R := fun u => if u = i then 1 else if u = j then 0 else 1 / 2
    have hφ : FiniteGraph.IsBoundaryPotential i j φ := ⟨by simp [φ], by simp [φ, hij.symm]⟩
    refine ⟨φ, hφ, ?_⟩
    -- Compute `dirichletEnergy φ`: every pair `(u, v)` with `u, v ∉ {i, j}` has `φ u - φ v = 0`,
    -- while `(i, j), (j, i)` give `2 * 1 = 2` and each `k ∉ {i, j}` gives `4 * (1/2)^2 = 1`!
    -- Even easier: when `n = 2`, there are no other vertices; when `n > 2`, use `1/2 = (d_i - 1)/(d_i + d_j - 2)`!
    -- Let's compute directly for all `n ≥ 2`!
    have h1mhalf : (1 : R) - 1 / 2 = 1 / 2 := by
      rw [sub_eq_add_neg]
      have h := half_add_half (1 : R)
      have h' := congrArg (fun x => x + -(1 / 2 : R)) h
      dsimp at h'
      rw [add_assoc, add_neg_cancel, add_zero] at h'
      exact h'.symm
    have hsq_half : (1 / 2 : R) * (1 / 2 : R) = 1 / 4 := by
      have h4 : (4 : R) = 2 * 2 := (ofNat_mul 2 2).symm
      show (1 * (2 : R).inv) * (1 * (2 : R).inv) = 1 * (4 : R).inv
      rw [one_mul, one_mul]
      have h4pos : (0 : R) < 4 := ofNat_pos (show 0 < 4 by omega)
      have hprod : ((2 : R).inv * (2 : R).inv) * 4 = 1 := by
        rw [h4, ← mul_assoc, mul_assoc (2 : R).inv (2 : R).inv 2, inv_mul_cancel h2pos.2.symm,
          mul_one, inv_mul_cancel h2pos.2.symm]
      calc (2 : R).inv * (2 : R).inv
          = ((2 : R).inv * (2 : R).inv) * (4 * (4 : R).inv) := by rw [mul_inv_cancel h4pos.2.symm, mul_one]
        _ = (4 : R).inv := by rw [← mul_assoc, hprod, one_mul]
    have hquarter : (1 / 4 : R) + 1 / 4 = 1 / 2 := by
      have h4pos : (0 : R) < 4 := ofNat_pos (show 0 < 4 by omega)
      have h42 : (4 : R) = 2 * 2 := (ofNat_mul 2 2).symm
      show 1 * (4 : R).inv + 1 * (4 : R).inv = 1 * (2 : R).inv
      rw [← right_distrib, one_mul]
      have h11 : (1 : R) + 1 = 2 := (ofNat_add 1 1).symm
      rw [h11]
      have hprod : (2 * (4 : R).inv) * 2 = 1 := by
        rw [mul_comm (2 : R) (4 : R).inv, mul_assoc (4 : R).inv 2 2, ← h42, inv_mul_cancel h4pos.2.symm]
      calc 2 * (4 : R).inv = (2 * (4 : R).inv) * (2 * (2 : R).inv) := by rw [mul_inv_cancel h2pos.2.symm, mul_one]
        _ = (2 : R).inv := by rw [← mul_assoc, hprod, one_mul]
    unfold FiniteGraph.dirichletEnergy
    have hrow_i : finSum (fun v : Fin n => if (completeGraph n).adj i v then (φ i - φ v) * (φ i - φ v) else 0) =
        1 + ofNat (n - 2) * (1 / 4) := by
      have hcongr : ∀ v : Fin n,
          (if (completeGraph n).adj i v then (φ i - φ v) * (φ i - φ v) else 0) =
          (if v = j then (1 : R) else 0) +
          (1 / 4) * (if (completeGraph n).adj i v && (completeGraph n).adj j v then (1 : R) else 0) := by
        intro v
        by_cases hvj : v = j
        · subst hvj
          simp only [completeGraph, hij, hij.symm, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
            not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, mul_zero,
            add_zero, φ, sub_eq_add_neg, neg_zero]
          exact mul_one 1
        · by_cases hvi : v = i
          · subst hvi; simp [completeGraph, hvj, mul_zero, add_zero]
          · have hiv : i ≠ v := fun h => hvi h.symm
            have hjv : j ≠ v := fun h => hvj h.symm
            simp only [completeGraph, hiv, hjv, ne_eq, not_false_eq_true, decide_true,
              Bool.and_self, ↓reduceIte, hvj, zero_add, mul_one, φ, hvi, h1mhalf, hsq_half]
      have h1 : finSum (fun v => if (completeGraph n).adj i v then (φ i - φ v) * (φ i - φ v) else 0) =
          finSum (fun v => (if v = j then (1 : R) else 0) +
            (1 / 4) * (if (completeGraph n).adj i v && (completeGraph n).adj j v then (1 : R) else 0)) := by
        congr 1; funext v; exact hcongr v
      rw [h1, finSum_add, finSum_single j (fun _ => (1 : R)), finSum_add_const_mul,
        finSum_indicator_eq_countP]
      change 1 + (1 / 4) * (completeGraph n).commonNeighbors i j = 1 + ofNat (n - 2) * (1 / 4)
      rw [htri, mul_comm]
    have hrow_j : finSum (fun v : Fin n => if (completeGraph n).adj j v then (φ j - φ v) * (φ j - φ v) else 0) =
        1 + ofNat (n - 2) * (1 / 4) := by
      have hcongr : ∀ v : Fin n,
          (if (completeGraph n).adj j v then (φ j - φ v) * (φ j - φ v) else 0) =
          (if v = i then (1 : R) else 0) +
          (1 / 4) * (if (completeGraph n).adj i v && (completeGraph n).adj j v then (1 : R) else 0) := by
        intro v
        by_cases hvi : v = i
        · subst hvi
          simp only [completeGraph, hij.symm, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
            not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, mul_zero,
            add_zero, φ, sub_eq_add_neg, zero_add, mul_neg, neg_neg, mul_one]
        · by_cases hvj : v = j
          · subst hvj; simp [completeGraph, hvi, mul_zero, add_zero]
          · have hiv : i ≠ v := fun h => hvi h.symm
            have hjv : j ≠ v := fun h => hvj h.symm
            simp only [completeGraph, hiv, hjv, ne_eq, not_false_eq_true, decide_true,
              Bool.and_self, ↓reduceIte, hvi, zero_add, mul_one, φ, hvj, hij.symm,
              sub_eq_add_neg, zero_add, neg_mul, mul_neg, neg_neg, hsq_half]
      have h1 : finSum (fun v => if (completeGraph n).adj j v then (φ j - φ v) * (φ j - φ v) else 0) =
          finSum (fun v => (if v = i then (1 : R) else 0) +
            (1 / 4) * (if (completeGraph n).adj i v && (completeGraph n).adj j v then (1 : R) else 0)) := by
        congr 1; funext v; exact hcongr v
      rw [h1, finSum_add, finSum_single i (fun _ => (1 : R)), finSum_add_const_mul,
        finSum_indicator_eq_countP]
      change 1 + (1 / 4) * (completeGraph n).commonNeighbors i j = 1 + ofNat (n - 2) * (1 / 4)
      rw [htri, mul_comm]
    have hrow_other : ∀ u : Fin n, u ≠ i → u ≠ j →
        finSum (fun v : Fin n => if (completeGraph n).adj u v then (φ u - φ v) * (φ u - φ v) else 0) =
        1 / 2 := by
      intro u hui huj
      have hcongr : ∀ v : Fin n,
          (if (completeGraph n).adj u v then (φ u - φ v) * (φ u - φ v) else 0) =
          (if v = i then (1 / 4 : R) else 0) + (if v = j then (1 / 4 : R) else 0) := by
        intro v
        by_cases hvi : v = i
        · subst hvi
          simp only [completeGraph, hui, huj, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
            hij, add_zero, φ]
          have h : (1 / 2 : R) - 1 = -(1 / 2 : R) := by
            have hneg := congrArg (fun x => -x) h1mhalf
            dsimp at hneg
            rw [sub_eq_add_neg, neg_add, neg_neg, add_comm] at hneg
            rwa [sub_eq_add_neg]
          rw [h, neg_mul, mul_neg, neg_neg, hsq_half]
        · by_cases hvj : v = j
          · subst hvj
            simp only [completeGraph, huj, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
              hvi, zero_add, φ, hui, sub_eq_add_neg, neg_zero, add_zero, hsq_half]
          · simp only [hvi, hvj, ↓reduceIte, add_zero, φ, hui, huj, sub_eq_add_neg, add_neg_cancel, mul_zero]
            split <;> rfl
      have h1 : finSum (fun v => if (completeGraph n).adj u v then (φ u - φ v) * (φ u - φ v) else 0) =
          finSum (fun v => (if v = i then (1 / 4 : R) else 0) + (if v = j then (1 / 4 : R) else 0)) := by
        congr 1; funext v; exact hcongr v
      rw [h1, finSum_add, finSum_single i (fun _ => (1 / 4 : R)), finSum_single j (fun _ => (1 / 4 : R)), hquarter]
    have hdecomp : ∀ u : Fin n,
        finSum (fun v => if (completeGraph n).adj u v then (φ u - φ v) * (φ u - φ v) else 0) =
        (if u = i then 1 + ofNat (n - 2) * (1 / 4) else 0) +
        ((if u = j then 1 + ofNat (n - 2) * (1 / 4) else 0) +
         (1 / 2) * (if (completeGraph n).adj i u && (completeGraph n).adj j u then (1 : R) else 0)) := by
      intro u
      by_cases hui : u = i
      · subst hui
        simp only [↓reduceIte, hij, completeGraph, ne_eq, not_true_eq_false, decide_false,
          Bool.false_and, Bool.false_eq_true, mul_zero, add_zero]
        exact hrow_i
      · by_cases huj : u = j
        · subst huj
          simp only [hui, ↓reduceIte, completeGraph, ne_eq, not_true_eq_false, decide_false,
            Bool.and_false, Bool.false_eq_true, mul_zero, zero_add, add_zero]
          exact hrow_j
        · have hiu : i ≠ u := fun h => hui h.symm
          have hju : j ≠ u := fun h => huj h.symm
          simp only [hui, huj, completeGraph, hiu, hju, ne_eq, not_false_eq_true, decide_true,
            Bool.and_self, ↓reduceIte, zero_add, mul_one]
          exact hrow_other u hui huj
    have htotal : finSum (fun u => finSum (fun v =>
        if (completeGraph n).adj u v then (φ u - φ v) * (φ u - φ v) else 0)) = ofNat n := by
      have h1 : finSum (fun u => finSum (fun v =>
          if (completeGraph n).adj u v then (φ u - φ v) * (φ u - φ v) else 0)) =
          finSum (fun u =>
            (if u = i then 1 + ofNat (n - 2) * (1 / 4) else 0) +
            ((if u = j then 1 + ofNat (n - 2) * (1 / 4) else 0) +
             (1 / 2) * (if (completeGraph n).adj i u && (completeGraph n).adj j u then (1 : R) else 0))) := by
        congr 1; funext u; exact hdecomp u
      rw [h1, finSum_add, finSum_add,
        finSum_single i (fun _ => 1 + ofNat (n - 2) * (1 / 4)),
        finSum_single j (fun _ => 1 + ofNat (n - 2) * (1 / 4)),
        finSum_add_const_mul, finSum_indicator_eq_countP]
      change (1 + ofNat (n - 2) * (1 / 4)) + ((1 + ofNat (n - 2) * (1 / 4)) + (1 / 2) * (completeGraph n).commonNeighbors i j) = ofNat n
      rw [htri]
      have hcomb : (1 + ofNat (n - 2) * (1 / 4)) + ((1 + ofNat (n - 2) * (1 / 4)) + (1 / 2) * ofNat (n - 2)) =
          2 + ofNat (n - 2) := by
        rw [mul_comm (1 / 2 : R) (ofNat (n - 2))]
        have h11 : (1 : R) + 1 = 2 := (ofNat_add 1 1).symm
        let A := ofNat (n - 2) * (1 / 4)
        let B := ofNat (n - 2) * (1 / 2)
        have hAB : A + A + B = ofNat (n - 2) := by
          dsimp [A, B]
          rw [← left_distrib, hquarter, ← left_distrib, half_add_half, mul_one]
        change (1 + A) + ((1 + A) + B) = 2 + ofNat (n - 2)
        rw [← h11, ← hAB, add_assoc 1 A ((1 + A) + B), ← add_assoc A (1 + A) B,
          ← add_assoc A 1 A, add_comm A 1, add_assoc 1 A A, add_assoc 1 (A + A) B,
          ← add_assoc 1 1 (A + A + B)]
      rw [hcomb]
      have hnat : 2 + (n - 2) = n := by omega
      have h2 := congrArg ofNat hnat
      rw [ofNat_add] at h2
      exact h2
    rw [htotal]
    show (1 * (2 : R).inv) * ofNat n = ofNat n * (2 : R).inv
    rw [one_mul, mul_comm]

theorem completeGraph_ollivierRicci {n : Nat} (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    (completeGraph n).IsOllivierRicci discreteDist i j (ofNat (n - 2) / ofNat (n - 1)) := by
  have hdi : 0 < (completeGraph n).degNat i := by rw [completeGraph_degNat]; omega
  have hdj : 0 < (completeGraph n).degNat j := by rw [completeGraph_degNat]; omega
  have hD : (completeGraph n).dMaxPair i j = ofNat (n - 1) := by
    unfold FiniteGraph.dMaxPair FiniteGraph.dMaxPairNat
    rw [completeGraph_degNat, completeGraph_degNat, Nat.max_self]
  have htri : (completeGraph n).commonNeighbors i j = ofNat (n - 2) := by
    unfold FiniteGraph.commonNeighbors; rw [completeGraph_commonNeighborsNat hij]
  have hdist : ∀ u v : Fin n, u ≠ v → 1 ≤ discreteDist u v := fun u v huv => by
    simp [discreteDist, huv]
  constructor
  · intro γ hγ
    have hcost := couplingCost_ge_one_sub_triangles_div_dMaxPair (completeGraph n) hdist hdi hdj hγ
    rw [htri, hD] at hcost
    have h1 := neg_le_neg hcost
    have h2 := add_le_add_left h1 1
    rw [sub_eq_add_neg, neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add] at h2
    rwa [sub_eq_add_neg]
  · -- Explicit optimal coupling: keep mass `1/(n-1)` in place on each common neighbor `k ∉ {i, j}`,
    -- and move the remaining mass `1/(n-1)` from `j` (in `μ_i`) to `i` (in `μ_j`)!
    let d : R := ofNat (n - 1)
    have hdpos : 0 < d := ofNat_pos (by omega)
    let γ : Fin n → Fin n → R := fun u v =>
      if u = j ∧ v = i then 1 / d
      else if u = v ∧ u ≠ i ∧ u ≠ j then 1 / d
      else 0
    have hγ : (completeGraph n).IsCoupling i j γ := by
      refine ⟨?_, ?_, ?_⟩
      · intro u v; dsimp [γ]; split
        · exact div_nonneg zero_lt_one.1 hdpos.1
        · split
          · exact div_nonneg zero_lt_one.1 hdpos.1
          · exact le_refl 0
      · intro u
        have hdeg : (completeGraph n).deg i = d := by
          unfold FiniteGraph.deg; rw [completeGraph_degNat]
        unfold FiniteGraph.srwDist; rw [hdeg]
        by_cases hui : u = i
        · subst hui
          simp only [completeGraph, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          have h0 : ∀ v, γ u v = 0 := fun v => by
            dsimp [γ]; simp [hij]
          have h1 : finSum (fun v => γ u v) = finSum (fun _ : Fin n => (0 : R)) := by
            congr 1; funext v; exact h0 v
          rw [h1, finSum_const, mul_zero]
        · by_cases huj : u = j
          · subst huj
            simp only [completeGraph, hij, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
            have h1 : finSum (fun v => γ u v) = finSum (fun v => if v = i then 1 / d else 0) := by
              congr 1; funext v; dsimp [γ]
              by_cases hvi : v = i <;> simp [hvi]
            rw [h1, finSum_single i (fun _ => 1 / d)]
          · have hiu : i ≠ u := fun h => hui h.symm
            simp only [completeGraph, hiu, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
            have h1 : finSum (fun v => γ u v) = finSum (fun v => if v = u then 1 / d else 0) := by
              congr 1; funext v; dsimp [γ]
              by_cases hvu : v = u
              · subst hvu; simp [hui, huj]
              · have huv : u ≠ v := fun h => hvu h.symm
                simp [huj, huv, hvu]
            rw [h1, finSum_single u (fun _ => 1 / d)]
      · intro v
        have hdeg : (completeGraph n).deg j = d := by
          unfold FiniteGraph.deg; rw [completeGraph_degNat]
        unfold FiniteGraph.srwDist; rw [hdeg]
        by_cases hvj : v = j
        · subst hvj
          simp only [completeGraph, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          have h0 : ∀ u, γ u v = 0 := fun u => by
            dsimp [γ]
            have h1 : ¬ (u = v ∧ v = i) := fun ⟨_, h2⟩ => hij h2.symm
            have h2 : ¬ (u = v ∧ u ≠ i ∧ u ≠ v) := fun ⟨huv, _, hne⟩ => hne huv
            simp [h1, h2]
          have h1 : finSum (fun u => γ u v) = finSum (fun _ : Fin n => (0 : R)) := by
            congr 1; funext u; exact h0 u
          rw [h1, finSum_const, mul_zero]
        · by_cases hvi : v = i
          · subst hvi
            simp only [completeGraph, hij.symm, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
            have h1 : finSum (fun u => γ u v) = finSum (fun u => if u = j then 1 / d else 0) := by
              congr 1; funext u; dsimp [γ]
              by_cases huj : u = j <;> simp [huj]
            rw [h1, finSum_single j (fun _ => 1 / d)]
          · have hjv : j ≠ v := fun h => hvj h.symm
            simp only [completeGraph, hjv, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
            have h1 : finSum (fun u => γ u v) = finSum (fun u => if u = v then 1 / d else 0) := by
              congr 1; funext u; dsimp [γ]
              by_cases huv : u = v
              · subst huv; simp [hvi, hvj]
              · have h1 : ¬ (u = j ∧ v = i) := fun ⟨_, h2⟩ => hvi h2
                simp [h1, huv]
            rw [h1, finSum_single v (fun _ => 1 / d)]
    refine ⟨γ, hγ, ?_⟩
    -- Compute `couplingCost discreteDist γ = 1 / d`!
    have hcost : FiniteGraph.couplingCost discreteDist γ = 1 / d := by
      unfold FiniteGraph.couplingCost
      have hterm : ∀ u v : Fin n, ofNat (discreteDist u v) * γ u v =
          if u = j ∧ v = i then 1 / d else 0 := by
        intro u v
        dsimp [discreteDist, γ]
        by_cases huv : u = v
        · subst huv
          have hne : ¬ (u = j ∧ u = i) := fun ⟨h1, h2⟩ => hij (h2.symm.trans h1)
          simp only [↓reduceIte, hne]
          exact zero_mul _
        · simp only [huv, ↓reduceIte, false_and]
          show (1 : R) * (if u = j ∧ v = i then 1 / d else 0) = if u = j ∧ v = i then 1 / d else 0
          exact one_mul _
      have h1 : finSum (fun u => finSum (fun v => ofNat (discreteDist u v) * γ u v)) =
          finSum (fun u => if u = j then 1 / d else 0) := by
        congr 1; funext u
        have h2 : finSum (fun v => ofNat (discreteDist u v) * γ u v) =
            finSum (fun v => if v = i then (if u = j then 1 / d else 0) else 0) := by
          congr 1; funext v; rw [hterm]
          by_cases hvi : v = i <;> by_cases huj : u = j <;> simp [hvi, huj]
        rw [h2, finSum_single i (fun _ => if u = j then 1 / d else 0)]
      rw [h1, finSum_single j (fun _ => 1 / d)]
    rw [hcost]
    -- `1 - 1 / (n - 1) = (n - 2) / (n - 1)`
    have h1 : (1 : R) = d * d.inv := (mul_inv_cancel hdpos.2.symm).symm
    show 1 - 1 * d.inv = ofNat (n - 2) * d.inv
    rw [sub_eq_add_neg, one_mul]
    calc 1 + -d.inv = d * d.inv + -(1 * d.inv) := by rw [← h1, one_mul]
      _ = (d + -1) * d.inv := by rw [← neg_mul, ← right_distrib]
      _ = ofNat (n - 2) * d.inv := by
          congr 1
          dsimp [d]
          have hnat : n - 1 = (n - 2) + 1 := by omega
          have h2 : ofNat (n - 1) = ofNat (n - 2) + 1 := by
            have := congrArg ofNat hnat; rwa [ofNat_add] at this
          rw [h2, add_assoc, add_neg_cancel, add_zero]

/-! ### Part 6: Theorem B — Foster–Ollivier Topological Curvature Ceiling & UST Suppression -/

/-- **Theorem B1 (Foster–Ollivier Sum Inequality):**
    Given `M` edges `e : Fin M → Fin n × Fin n` with effective conductances `Gtrue k`
    and Ollivier–Ricci curvatures `κ k` satisfying Foster's theorem `∑_k (1 / Gtrue k) = n - 1`:
    `n - 1 ≤ ∑_k 2 / (2 + t_{e_k}) ≤ ∑_k 2 / (2 + D_{e_k} * κ_+(e_k))`. -/
theorem theoremB_foster_ollivier_sum {n M : Nat} (G : FiniteGraph n)
    {dist : Fin n → Fin n → Nat} (hdist : ∀ u v : Fin n, u ≠ v → 1 ≤ dist u v)
    (e : Fin M → Fin n × Fin n) (Gtrue κ : Fin M → R)
    (hedge : ∀ k, G.adj (e k).1 (e k).2 = true)
    (hG : ∀ k, G.IsEffectiveConductance (e k).1 (e k).2 (Gtrue k))
    (hκ : ∀ k, G.IsOllivierRicci dist (e k).1 (e k).2 (κ k))
    (hfoster : finSum (fun k : Fin M => 1 / Gtrue k) = ofNat (n - 1)) :
    (ofNat (n - 1) ≤ finSum (fun k : Fin M => 2 / (2 + G.commonNeighbors (e k).1 (e k).2))) ∧
    (finSum (fun k : Fin M => 2 / (2 + G.commonNeighbors (e k).1 (e k).2)) ≤
     finSum (fun k : Fin M => 2 / (2 + G.dMaxPair (e k).1 (e k).2 * rmax 0 (κ k)))) := by
  have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
  constructor
  · rw [← hfoster]
    apply finSum_le
    intro k
    have hlow := effectiveConductance_ge_one_add_half_triangles G (hedge k) (hG k)
    have hpos_low : 0 < 1 + G.commonNeighbors (e k).1 (e k).2 / 2 :=
      lt_of_lt_of_le zero_lt_one (by
        have := add_le_add_left (div_nonneg (ofNat_nonneg (G.commonNeighborsNat (e k).1 (e k).2)) h2pos.1) 1
        rwa [add_zero] at this)
    have hinv := inv_le_inv hpos_low hlow
    have heq : (1 + G.commonNeighbors (e k).1 (e k).2 / 2).inv =
        2 / (2 + G.commonNeighbors (e k).1 (e k).2) := by
      have hden_pos : 0 < 2 + G.commonNeighbors (e k).1 (e k).2 :=
        lt_of_lt_of_le h2pos (by
          have := add_le_add_left (ofNat_nonneg (G.commonNeighborsNat (e k).1 (e k).2)) 2
          rwa [add_zero] at this)
      have hprod : (1 + G.commonNeighbors (e k).1 (e k).2 / 2) * (2 / (2 + G.commonNeighbors (e k).1 (e k).2)) = 1 := by
        have hnum : (1 + G.commonNeighbors (e k).1 (e k).2 / 2) * 2 = 2 + G.commonNeighbors (e k).1 (e k).2 := by
          rw [right_distrib, one_mul, mul_div_cancel h2pos.2.symm]
        show (1 + G.commonNeighbors (e k).1 (e k).2 / 2) * (2 * (2 + G.commonNeighbors (e k).1 (e k).2).inv) = 1
        rw [← mul_assoc, hnum, mul_inv_cancel hden_pos.2.symm]
      calc (1 + G.commonNeighbors (e k).1 (e k).2 / 2).inv
          = (1 + G.commonNeighbors (e k).1 (e k).2 / 2).inv *
            ((1 + G.commonNeighbors (e k).1 (e k).2 / 2) * (2 / (2 + G.commonNeighbors (e k).1 (e k).2))) := by
              rw [hprod, mul_one]
        _ = 2 / (2 + G.commonNeighbors (e k).1 (e k).2) := by
              rw [← mul_assoc, inv_mul_cancel hpos_low.2.symm, one_mul]
    rw [heq] at hinv
    show 1 * (Gtrue k).inv ≤ 2 / (2 + G.commonNeighbors (e k).1 (e k).2)
    rwa [one_mul]
  · apply finSum_le
    intro k
    have hji : G.adj (e k).2 (e k).1 = true := by rw [G.symm]; exact hedge k
    have hdi : 0 < G.degNat (e k).1 := degNat_pos_of_adj G (hedge k)
    have hdj : 0 < G.degNat (e k).2 := degNat_pos_of_adj G hji
    have hle := dMaxPair_mul_kplus_le_triangles G hdist hdi hdj (hκ k)
    have hpos : 0 < 2 + G.dMaxPair (e k).1 (e k).2 * rmax 0 (κ k) :=
      lt_of_lt_of_le h2pos (by
        have hnn := mul_nonneg (ofNat_nonneg (G.dMaxPairNat (e k).1 (e k).2)) (le_rmax_left 0 (κ k))
        have := add_le_add_left hnn 2; rwa [add_zero] at this)
    have hinv := inv_le_inv hpos (add_le_add_left hle 2)
    exact mul_le_mul_of_nonneg_left hinv h2pos.1

/-- **Theorem B2 (Betti-Number Topological Curvature Ceiling):**
    For any connected graph with `n ≥ 2` vertices, `M` edges, first Betti number
    `β_1 = M - (n - 1)`, and uniform scaled curvature lower bound
    `c ≤ D_e * κ_+(e)` (with `0 ≤ c`) across all edges:
    `c ≤ 2 * (M - (n - 1)) / (n - 1)`. -/
theorem theoremB_betti_curvature_ceiling {n M : Nat} (G : FiniteGraph n)
    (hn : 2 ≤ n)
    {dist : Fin n → Fin n → Nat} (hdist : ∀ u v : Fin n, u ≠ v → 1 ≤ dist u v)
    (e : Fin M → Fin n × Fin n) (Gtrue κ : Fin M → R)
    (hedge : ∀ k, G.adj (e k).1 (e k).2 = true)
    (hG : ∀ k, G.IsEffectiveConductance (e k).1 (e k).2 (Gtrue k))
    (hκ : ∀ k, G.IsOllivierRicci dist (e k).1 (e k).2 (κ k))
    (hfoster : finSum (fun k : Fin M => 1 / Gtrue k) = ofNat (n - 1))
    {c : R} (hc0 : 0 ≤ c) (hc : ∀ k, c ≤ G.dMaxPair (e k).1 (e k).2 * rmax 0 (κ k)) :
    c ≤ 2 * (ofNat M - ofNat (n - 1)) / ofNat (n - 1) := by
  have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
  have hn1_pos : (0 : R) < ofNat (n - 1) := ofNat_pos (by omega)
  have h2c_pos : 0 < 2 + c := lt_of_lt_of_le h2pos (by have := add_le_add_left hc0 2; rwa [add_zero] at this)
  have hB1 := theoremB_foster_ollivier_sum G hdist e Gtrue κ hedge hG hκ hfoster
  have hsum_le : finSum (fun k : Fin M => 2 / (2 + G.dMaxPair (e k).1 (e k).2 * rmax 0 (κ k))) ≤
      ofNat M * (2 / (2 + c)) := by
    rw [← finSum_const (2 / (2 + c))]
    apply finSum_le
    intro k
    exact mul_le_mul_of_nonneg_left (inv_le_inv h2c_pos (add_le_add_left (hc k) 2)) h2pos.1
  have h1 : ofNat (n - 1) ≤ ofNat M * (2 / (2 + c)) :=
    le_trans (le_trans hB1.1 hB1.2) hsum_le
  -- Multiply by `2 + c > 0`: `(n - 1) * (2 + c) ≤ 2 * M`
  have h2 := mul_le_mul_of_nonneg_right h1 h2c_pos.1
  have hrhs : ofNat M * (2 / (2 + c)) * (2 + c) = 2 * ofNat M := by
    rw [mul_assoc, mul_div_cancel h2c_pos.2.symm, mul_comm]
  rw [hrhs, left_distrib] at h2
  -- Subtract `2 * (n - 1)`: `(n - 1) * c ≤ 2 * M - 2 * (n - 1) = 2 * (M - (n - 1))`
  have h3 := add_le_add_right h2 (-(ofNat (n - 1) * 2))
  rw [add_comm (ofNat (n - 1) * 2), add_assoc, add_neg_cancel, add_zero] at h3
  have hfac : 2 * ofNat M + -(ofNat (n - 1) * 2) = 2 * (ofNat M - ofNat (n - 1)) := by
    rw [mul_comm (ofNat (n - 1)) 2, sub_eq_add_neg, left_distrib, mul_neg]
  rw [hfac] at h3
  -- Divide by `n - 1 > 0`
  have h4 := div_le_div_of_nonneg_right h3 hn1_pos.1
  have hl : ofNat (n - 1) * c / ofNat (n - 1) = c := by
    rw [mul_comm, div_mul_cancel hn1_pos.2.symm]
  rwa [hl] at h4

/-- **Theorem B3 (Sharp Regular-Graph Curvature Ceiling):**
    For a connected `d`-regular graph (`n ≥ 2`, `d > 0`, `2M = n d`) with `κ_0 ≤ κ_+(e)`
    on all edges (`0 ≤ κ_0`),
    `κ_0 ≤ n / (n - 1) - 2 / d` (exact equality on every `K_n`!). -/
theorem theoremB_regular_curvature_ceiling {n M d : Nat} (G : FiniteGraph n)
    (hn : 2 ≤ n) (hd : 0 < d) (h2M : 2 * M = n * d)
    {dist : Fin n → Fin n → Nat} (hdist : ∀ u v : Fin n, u ≠ v → 1 ≤ dist u v)
    (e : Fin M → Fin n × Fin n) (Gtrue κ : Fin M → R)
    (hreg : ∀ k, G.dMaxPairNat (e k).1 (e k).2 = d)
    (hedge : ∀ k, G.adj (e k).1 (e k).2 = true)
    (hG : ∀ k, G.IsEffectiveConductance (e k).1 (e k).2 (Gtrue k))
    (hκ : ∀ k, G.IsOllivierRicci dist (e k).1 (e k).2 (κ k))
    (hfoster : finSum (fun k : Fin M => 1 / Gtrue k) = ofNat (n - 1))
    {κ0 : R} (hκ0_nn : 0 ≤ κ0) (hκ0 : ∀ k, κ0 ≤ rmax 0 (κ k)) :
    κ0 ≤ ofNat n / ofNat (n - 1) - 2 / ofNat d := by
  have hdpos : (0 : R) < ofNat d := ofNat_pos hd
  have hn1_pos : (0 : R) < ofNat (n - 1) := ofNat_pos (by omega)
  have hbetti := theoremB_betti_curvature_ceiling G hn hdist e Gtrue κ hedge hG hκ hfoster
    (c := ofNat d * κ0) (mul_nonneg hdpos.1 hκ0_nn) (fun k => by
      have hD : G.dMaxPair (e k).1 (e k).2 = ofNat d := by
        unfold FiniteGraph.dMaxPair; rw [hreg k]
      rw [hD]
      exact mul_le_mul_of_nonneg_left (hκ0 k) hdpos.1)
  have h2M_R : 2 * ofNat M = ofNat n * ofNat d := by
    have h := congrArg ofNat h2M
    rw [ofNat_mul, ofNat_mul] at h
    exact h
  have hdiv := div_le_div_of_nonneg_right hbetti hdpos.1
  have hl : ofNat d * κ0 / ofNat d = κ0 := by rw [mul_comm, div_mul_cancel hdpos.2.symm]
  rw [hl] at hdiv
  have hr : (2 * (ofNat M - ofNat (n - 1)) / ofNat (n - 1)) / ofNat d =
      ofNat n / ofNat (n - 1) - 2 / ofNat d := by
    have hnum : 2 * (ofNat M - ofNat (n - 1)) = ofNat n * ofNat d - 2 * ofNat (n - 1) := by
      rw [sub_eq_add_neg, left_distrib, mul_neg, h2M_R, ← sub_eq_add_neg]
    rw [hnum, sub_eq_add_neg, sub_eq_add_neg]
    show ((ofNat n * ofNat d + -(2 * ofNat (n - 1))) * (ofNat (n - 1)).inv) * (ofNat d).inv =
      ofNat n * (ofNat (n - 1)).inv + -(2 * (ofNat d).inv)
    rw [right_distrib, right_distrib, neg_mul, neg_mul]
    congr 1
    · rw [mul_assoc (ofNat n), mul_comm (ofNat d) (ofNat (n - 1)).inv,
        ← mul_assoc (ofNat n) (ofNat (n - 1)).inv, mul_assoc (ofNat n * (ofNat (n - 1)).inv),
        mul_inv_cancel hdpos.2.symm, mul_one]
    · congr 1
      rw [mul_assoc 2 (ofNat (n - 1)), mul_inv_cancel hn1_pos.2.symm, mul_one]
  rwa [hr] at hdiv

/-- **Theorem B4 (Uniform Spanning Tree Edge-Inclusion Suppression):**
    Under Kirchhoff's identity `p_UST = 1 / G_ij`, positive Ollivier–Ricci curvature
    suppresses UST edge inclusion while local degree bounds it from below:
    `(d_i + d_j - 2) / (d_i * d_j - 1) ≤ p_UST ≤ 2 / (2 + t_ij) ≤ 2 / (2 + D_ij * κ_+)`. -/
theorem theoremB_ust_suppression {n : Nat} (G : FiniteGraph n)
    {dist : Fin n → Fin n → Nat} (hdist : ∀ u v : Fin n, u ≠ v → 1 ≤ dist u v)
    {i j : Fin n} (hij : G.adj i j = true) (hd : 2 < G.degNat i + G.degNat j)
    {κ Gij pUST : R} (hκ : G.IsOllivierRicci dist i j κ)
    (hG : G.IsEffectiveConductance i j Gij) (hKirchhoff : pUST = 1 / Gij) :
    ((G.deg i + G.deg j - 2) / (G.deg i * G.deg j - 1) ≤ pUST) ∧
    (pUST ≤ 2 / (2 + G.commonNeighbors i j)) ∧
    (2 / (2 + G.commonNeighbors i j) ≤ 2 / (2 + G.dMaxPair i j * rmax 0 κ)) := by
  have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
  have hA := theoremA_curvature_conductance_sandwich G hdist hij hd hκ hG
  have hGpos : 0 < Gij := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (by
    have := add_le_add_left (div_nonneg (ofNat_nonneg (G.commonNeighborsNat i j)) h2pos.1) 1
    rwa [add_zero] at this)) hA.2.1
  have hden_pos : 0 < G.deg i + G.deg j - 2 := by
    have hnat : G.deg i + G.deg j - 2 = ofNat (G.degNat i + G.degNat j - 2) := by
      unfold FiniteGraph.deg; rw [← ofNat_add, sub_eq_add_neg]
      have h : ofNat (G.degNat i + G.degNat j) = ofNat (G.degNat i + G.degNat j - 2) + 2 := by
        have hnat' : G.degNat i + G.degNat j = (G.degNat i + G.degNat j - 2) + 2 := by omega
        rw [hnat', ofNat_add]; rfl
      rw [h, add_assoc, add_neg_cancel, add_zero]
    rw [hnat]; exact ofNat_pos (by omega)
  -- Check `1 + (d_i - 1)(d_j - 1) / (d_i + d_j - 2) = (d_i d_j - 1) / (d_i + d_j - 2)`
  have hfrac_eq : 1 + ((G.deg i - 1) * (G.deg j - 1)) / (G.deg i + G.deg j - 2) =
      (G.deg i * G.deg j - 1) / (G.deg i + G.deg j - 2) := by
    have h1 : (1 : R) = (G.deg i + G.deg j - 2) * (G.deg i + G.deg j - 2).inv :=
      (mul_inv_cancel hden_pos.2.symm).symm
    calc 1 + ((G.deg i - 1) * (G.deg j - 1)) / (G.deg i + G.deg j - 2)
        = (G.deg i + G.deg j - 2) * (G.deg i + G.deg j - 2).inv +
          ((G.deg i - 1) * (G.deg j - 1)) * (G.deg i + G.deg j - 2).inv := by rw [← h1]; rfl
      _ = ((G.deg i + G.deg j - 2) + (G.deg i - 1) * (G.deg j - 1)) * (G.deg i + G.deg j - 2).inv :=
          (right_distrib _ _ _).symm
      _ = (G.deg i * G.deg j - 1) / (G.deg i + G.deg j - 2) := by
          show ((G.deg i + G.deg j - 2) + (G.deg i - 1) * (G.deg j - 1)) * (G.deg i + G.deg j - 2).inv =
               (G.deg i * G.deg j - 1) * (G.deg i + G.deg j - 2).inv
          congr 1
          have h21 : (2 : R) = 1 + 1 := (ofNat_add 1 1).symm
          rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
            left_distrib, right_distrib, right_distrib, mul_neg, neg_mul, mul_neg, neg_mul, neg_neg,
            mul_one, one_mul, mul_one, h21, neg_add]
          let x := G.deg i
          let y := G.deg j
          change (x + y + (-1 + -1)) + (x * y + -y + (-x + 1)) = x * y + -1
          rw [← add_assoc (x + y) (-1) (-1), add_assoc (x + y + -1) (-1) (x * y + -y + (-x + 1))]
          rw [add_comm (-1 : R) (x * y + -y + (-x + 1)),
            add_assoc (x * y + -y) (-x + 1) (-1), add_assoc (-x) 1 (-1), add_neg_cancel, add_zero]
          rw [add_comm (x * y + -y) (-x), ← add_assoc (x + y + -1) (-x),
            add_assoc (x + y) (-1) (-x), add_comm (-1 : R) (-x), ← add_assoc (x + y) (-x) (-1),
            add_comm x y, add_assoc y x (-x), add_neg_cancel, add_zero]
          rw [add_comm (x * y) (-y), ← add_assoc (y + -1) (-y) (x * y),
            add_comm y (-1), add_assoc (-1 : R) y (-y), add_neg_cancel, add_zero, add_comm]
  have hGub : Gij ≤ (G.deg i * G.deg j - 1) / (G.deg i + G.deg j - 2) := by
    rw [← hfrac_eq]; exact hA.2.2
  have hnum_pos : 0 < G.deg i * G.deg j - 1 := by
    have h1 := lt_of_lt_of_le hGpos hGub
    have h2 := mul_lt_mul_of_pos_right h1 hden_pos
    rw [zero_mul, mul_div_cancel hden_pos.2.symm] at h2
    exact h2
  rw [hKirchhoff]
  refine ⟨?_, ?_, ?_⟩
  · have hinv := inv_le_inv hGpos hGub
    have hinv_eq : ((G.deg i * G.deg j - 1) / (G.deg i + G.deg j - 2)).inv =
        (G.deg i + G.deg j - 2) / (G.deg i * G.deg j - 1) := by
      have hprod : ((G.deg i * G.deg j - 1) / (G.deg i + G.deg j - 2)) *
          ((G.deg i + G.deg j - 2) / (G.deg i * G.deg j - 1)) = 1 := by
        show ((G.deg i * G.deg j - 1) * (G.deg i + G.deg j - 2).inv) *
             ((G.deg i + G.deg j - 2) * (G.deg i * G.deg j - 1).inv) = 1
        rw [mul_assoc, ← mul_assoc (G.deg i + G.deg j - 2).inv,
          inv_mul_cancel hden_pos.2.symm, one_mul, mul_inv_cancel hnum_pos.2.symm]
      have hpos_f : 0 < (G.deg i * G.deg j - 1) / (G.deg i + G.deg j - 2) :=
        div_pos hnum_pos hden_pos
      calc ((G.deg i * G.deg j - 1) / (G.deg i + G.deg j - 2)).inv
          = ((G.deg i * G.deg j - 1) / (G.deg i + G.deg j - 2)).inv *
            (((G.deg i * G.deg j - 1) / (G.deg i + G.deg j - 2)) *
             ((G.deg i + G.deg j - 2) / (G.deg i * G.deg j - 1))) := by rw [hprod, mul_one]
        _ = (G.deg i + G.deg j - 2) / (G.deg i * G.deg j - 1) := by
            rw [← mul_assoc, inv_mul_cancel hpos_f.2.symm, one_mul]
    rw [hinv_eq] at hinv
    show (G.deg i + G.deg j - 2) / (G.deg i * G.deg j - 1) ≤ 1 * Gij.inv
    rwa [one_mul]
  · have hpos_low : 0 < 1 + G.commonNeighbors i j / 2 :=
      lt_of_lt_of_le zero_lt_one (by
        have := add_le_add_left (div_nonneg (ofNat_nonneg (G.commonNeighborsNat i j)) h2pos.1) 1
        rwa [add_zero] at this)
    have hinv := inv_le_inv hpos_low hA.2.1
    have heq : (1 + G.commonNeighbors i j / 2).inv = 2 / (2 + G.commonNeighbors i j) := by
      have hden2 : 0 < 2 + G.commonNeighbors i j :=
        lt_of_lt_of_le h2pos (by have := add_le_add_left (ofNat_nonneg (G.commonNeighborsNat i j)) 2; rwa [add_zero] at this)
      have hprod : (1 + G.commonNeighbors i j / 2) * (2 / (2 + G.commonNeighbors i j)) = 1 := by
        have hnum : (1 + G.commonNeighbors i j / 2) * 2 = 2 + G.commonNeighbors i j := by
          rw [right_distrib, one_mul, mul_div_cancel h2pos.2.symm]
        show (1 + G.commonNeighbors i j / 2) * (2 * (2 + G.commonNeighbors i j).inv) = 1
        rw [← mul_assoc, hnum, mul_inv_cancel hden2.2.symm]
      calc (1 + G.commonNeighbors i j / 2).inv
          = (1 + G.commonNeighbors i j / 2).inv * ((1 + G.commonNeighbors i j / 2) * (2 / (2 + G.commonNeighbors i j))) := by
              rw [hprod, mul_one]
        _ = 2 / (2 + G.commonNeighbors i j) := by
              rw [← mul_assoc, inv_mul_cancel hpos_low.2.symm, one_mul]
    rw [heq] at hinv
    show 1 * Gij.inv ≤ 2 / (2 + G.commonNeighbors i j)
    rwa [one_mul]
  · have hpos_k : 0 < 2 + G.dMaxPair i j * rmax 0 κ :=
      lt_of_lt_of_le h2pos (by
        have := add_le_add_left (mul_nonneg (ofNat_nonneg (G.dMaxPairNat i j)) (le_rmax_left 0 κ)) 2
        rwa [add_zero] at this)
    have hmul2 := mul_le_mul_of_nonneg_right hA.1 h2pos.1
    rw [right_distrib, one_mul, right_distrib, one_mul] at hmul2
    have hl : (G.dMaxPair i j / 2) * rmax 0 κ * 2 = G.dMaxPair i j * rmax 0 κ := by
      rw [mul_assoc, mul_comm (rmax 0 κ) 2, ← mul_assoc, mul_div_cancel h2pos.2.symm]
    have hr : G.commonNeighbors i j / 2 * 2 = G.commonNeighbors i j := mul_div_cancel h2pos.2.symm
    rw [hl, hr] at hmul2
    exact mul_le_mul_of_nonneg_left (inv_le_inv hpos_k hmul2) h2pos.1

/-! ### Part 7: Theorem C — Curvature-Amplified `VisitBeforeReturn` MCMC Sample Complexity -/

/-- Clipping at any certified lower bound `L ≤ G_ij` never increases distance to `G_ij`:
    `|max(L, x) - G_ij| ≤ |x - G_ij|`. -/
theorem abs_rmax_le_sub_le {L x Gij : R} (hLG : L ≤ Gij) :
    abs (rmax L x - Gij) ≤ abs (x - Gij) := by
  unfold rmax
  by_cases hx : L ≤ x
  · simp only [hx, ↓reduceIte]; exact le_refl _
  · simp only [hx, ↓reduceIte]
    have hx_lt : x < L := not_le.mp hx
    have h1 : L - Gij ≤ 0 := by
      have := add_le_add_right hLG (-Gij); rwa [add_neg_cancel] at this
    have h2 : x - Gij ≤ L - Gij := add_le_add_right hx_lt.1 (-Gij)
    have h3 : x - Gij ≤ 0 := le_trans h2 h1
    have habs1 : abs (L - Gij) = -(L - Gij) := by
      unfold abs; by_cases h0 : 0 ≤ L - Gij
      · have heq : L - Gij = 0 := le_antisymm h1 h0
        rw [heq, if_pos (le_refl 0), neg_zero]
      · exact if_neg h0
    have habs2 : abs (x - Gij) = -(x - Gij) := by
      unfold abs; by_cases h0 : 0 ≤ x - Gij
      · have heq : x - Gij = 0 := le_antisymm h3 h0
        rw [heq, if_pos (le_refl 0), neg_zero]
      · exact if_neg h0
    rw [habs1, habs2]
    exact neg_le_neg h2

/-- Curvature-clipped Step 6 estimator: `G_hat_ij^(L) = max(L, (d_i/2) p_hat_ij + (d_j/2) p_hat_ji)`. -/
noncomputable def VBR.conductanceEstimateClipped {n : Nat} (G : FiniteGraph n) (st : VBRState n)
    (i j : Fin n) (L : R) : R :=
  rmax L ((G.deg i / 2) * st.pHat i j + (G.deg j / 2) * st.pHat j i)

/-- **Amplified Relative Resistance Error Bound:**
    If `0 < L`, `0 < G_ij`, and `L ≤ G_hat`, then
    `|1 / G_hat - 1 / G_ij| / (1 / G_ij) ≤ |G_hat - G_ij| / L`. -/
theorem resistance_rel_error_le_div_L {L Gij Ghat : R}
    (hLpos : 0 < L) (hGpos : 0 < Gij) (hGhatL : L ≤ Ghat) :
    abs (1 / Ghat - 1 / Gij) / (1 / Gij) ≤ abs (Ghat - Gij) / L := by
  have hGhat_pos : 0 < Ghat := lt_of_lt_of_le hLpos hGhatL
  have hR_pos : 0 < 1 / Gij := div_pos zero_lt_one hGpos
  have hratio : (1 / Ghat - 1 / Gij) / (1 / Gij) = (Gij - Ghat) / Ghat := by
    have hinv_R : (1 / Gij).inv = Gij := by
      show (1 * Gij.inv).inv = Gij; rw [one_mul]
      calc Gij.inv.inv = Gij.inv.inv * (Gij.inv * Gij) := by rw [inv_mul_cancel hGpos.2.symm, mul_one]
        _ = Gij := by rw [← mul_assoc, inv_mul_cancel (inv_pos hGpos).2.symm, one_mul]
    show (1 * Ghat.inv - 1 * Gij.inv) * (1 / Gij).inv = (Gij - Ghat) * Ghat.inv
    rw [one_mul, one_mul, hinv_R, sub_eq_add_neg, sub_eq_add_neg, right_distrib, right_distrib,
      neg_mul, neg_mul, inv_mul_cancel hGpos.2.symm, mul_inv_cancel hGhat_pos.2.symm, mul_comm Ghat.inv Gij]
  have habs_div : abs (1 / Ghat - 1 / Gij) / (1 / Gij) = abs ((1 / Ghat - 1 / Gij) / (1 / Gij)) := by
    show abs (1 / Ghat - 1 / Gij) * (1 / Gij).inv = abs ((1 / Ghat - 1 / Gij) * (1 / Gij).inv)
    rw [abs_mul, abs_of_nonneg (inv_pos hR_pos).1]
  rw [habs_div, hratio]
  show abs ((Gij - Ghat) * Ghat.inv) ≤ abs (Ghat - Gij) * L.inv
  rw [abs_mul, abs_of_nonneg (inv_pos hGhat_pos).1, abs_sub_comm Gij Ghat]
  exact mul_le_mul_of_nonneg_left (inv_le_inv hLpos hGhatL) (abs_nonneg (Ghat - Gij))

/-- **Quadratic Reduction in `T_2^i` (Exact `1 / L^2` Factor):**
    Replacing additive tolerance `ε` by `L * ε` reduces `T_2^i` by an exact factor of `L^2`. -/
theorem T2_thresh_curvature_scaling {n : Nat} (G : FiniteGraph n) (i : Fin n)
    {tMix ε δ L : R} (hε : 0 < ε) (hL : 0 < L) :
    T2_thresh G i tMix (L * ε) δ = T2_thresh G i tMix ε δ / (L * L) := by
  unfold T2_thresh
  have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
  have hL2pos : 0 < L * L := mul_pos hL hL
  have hε2pos : 0 < ε * ε := mul_pos hε hε
  have h2ε2 : 0 < 2 * (ε * ε) := mul_pos h2pos hε2pos
  have hinv_prod : (2 * ((L * ε) * (L * ε))).inv = (2 * (ε * ε)).inv * (L * L).inv := by
    have hrearr : 2 * ((L * ε) * (L * ε)) = (2 * (ε * ε)) * (L * L) := by
      have h1 : (L * ε) * (L * ε) = (ε * ε) * (L * L) := by
        rw [mul_assoc L ε (L * ε), mul_comm ε (L * ε), ← mul_assoc L (L * ε) ε,
          ← mul_assoc L L ε, mul_assoc (L * L) ε ε, mul_comm (L * L)]
      rw [h1, ← mul_assoc 2 (ε * ε) (L * L)]
    rw [hrearr]
    have hprod : ((2 * (ε * ε)) * (L * L)) * ((2 * (ε * ε)).inv * (L * L).inv) = 1 := by
      rw [mul_assoc, ← mul_assoc (L * L), mul_comm (L * L) (2 * (ε * ε)).inv,
        mul_assoc (2 * (ε * ε)).inv, mul_inv_cancel hL2pos.2.symm, mul_one,
        mul_inv_cancel h2ε2.2.symm]
    have hpos_tot : 0 < (2 * (ε * ε)) * (L * L) := mul_pos h2ε2 hL2pos
    calc ((2 * (ε * ε)) * (L * L)).inv
        = ((2 * (ε * ε)) * (L * L)).inv * (((2 * (ε * ε)) * (L * L)) * ((2 * (ε * ε)).inv * (L * L).inv)) := by
            rw [hprod, mul_one]
      _ = (2 * (ε * ε)).inv * (L * L).inv := by
            rw [← mul_assoc, inv_mul_cancel hpos_tot.2.symm, one_mul]
  show (9 * (G.deg i * G.deg i) * tMix) * (2 * ((L * ε) * (L * ε))).inv * log (8 / δ) =
       ((9 * (G.deg i * G.deg i) * tMix) * (2 * (ε * ε)).inv * log (8 / δ)) * (L * L).inv
  rw [hinv_prod, ← mul_assoc, mul_assoc ((9 * (G.deg i * G.deg i) * tMix) * (2 * (ε * ε)).inv),
    mul_comm (L * L).inv (log (8 / δ)), ← mul_assoc]

/-- **Super-Quadratic Reduction in `T_1^i` (At Least `1 / L^2` Factor):**
    For `1 ≤ L`, replacing `ε` by `L * ε` reduces `T_1^i` by at least a factor of `L^2`
    (since the logarithmic factor also shrinks). -/
theorem T1_thresh_curvature_scaling {n : Nat} (G : FiniteGraph n) (i : Fin n)
    (hm : 0 < G.numEdgesNat) {ε δ L : R} (hε : 0 < ε) (hδ : 0 < δ) (hL1 : 1 ≤ L) :
    T1_thresh G i (L * ε) δ ≤ T1_thresh G i ε δ / (L * L) := by
  unfold T1_thresh
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hL2pos : 0 < L * L := mul_pos hLpos hLpos
  have hε2pos : 0 < ε * ε := mul_pos hε hε
  have hmpos : (0 : R) < G.numEdges := ofNat_pos hm
  have h256pos : (0 : R) < 256 := ofNat_pos (show 0 < 256 by omega)
  have h16pos : (0 : R) < 16 := ofNat_pos (show 0 < 16 by omega)
  have hinv_prod : ((L * ε) * (L * ε)).inv = (ε * ε).inv * (L * L).inv := by
    have hrearr : (L * ε) * (L * ε) = (ε * ε) * (L * L) := by
      rw [mul_assoc L ε (L * ε), mul_comm ε (L * ε), ← mul_assoc L (L * ε) ε,
        ← mul_assoc L L ε, mul_assoc (L * L) ε ε, mul_comm (L * L)]
    rw [hrearr]
    have hprod : ((ε * ε) * (L * L)) * ((ε * ε).inv * (L * L).inv) = 1 := by
      rw [mul_assoc, ← mul_assoc (L * L), mul_comm (L * L) (ε * ε).inv,
        mul_assoc (ε * ε).inv, mul_inv_cancel hL2pos.2.symm, mul_one,
        mul_inv_cancel hε2pos.2.symm]
    have hpos_tot : 0 < (ε * ε) * (L * L) := mul_pos hε2pos hL2pos
    calc ((ε * ε) * (L * L)).inv
        = ((ε * ε) * (L * L)).inv * (((ε * ε) * (L * L)) * ((ε * ε).inv * (L * L).inv)) := by
            rw [hprod, mul_one]
      _ = (ε * ε).inv * (L * L).inv := by
            rw [← mul_assoc, inv_mul_cancel hpos_tot.2.symm, one_mul]
  have hlog_le : log (256 * G.numEdges / (L * ε * δ)) ≤ log (256 * G.numEdges / (ε * δ)) := by
    have hεδ_pos : 0 < ε * δ := mul_pos hε hδ
    have hLεδ_pos : 0 < L * ε * δ := mul_pos (mul_pos hLpos hε) hδ
    have hle_den : ε * δ ≤ L * ε * δ := by
      have h := mul_le_mul_of_nonneg_right hL1 hεδ_pos.1
      rwa [one_mul, ← mul_assoc] at h
    exact log_mono (div_pos (mul_pos h256pos hmpos) hLεδ_pos)
      (mul_le_mul_of_nonneg_left (inv_le_inv hεδ_pos hle_den) (mul_pos h256pos hmpos).1)
  have hcoef_nn : 0 ≤ (16 * G.numEdges * G.deg i) * ((ε * ε).inv * (L * L).inv) :=
    mul_nonneg (mul_nonneg (mul_nonneg h16pos.1 hmpos.1) (ofNat_nonneg _))
      (mul_nonneg (inv_pos hε2pos).1 (inv_pos hL2pos).1)
  show (16 * G.numEdges * G.deg i) * ((L * ε) * (L * ε)).inv * log (256 * G.numEdges / (L * ε * δ)) ≤
       ((16 * G.numEdges * G.deg i) * (ε * ε).inv * log (256 * G.numEdges / (ε * δ))) * (L * L).inv
  rw [hinv_prod]
  have hmul := mul_le_mul_of_nonneg_left hlog_le hcoef_nn
  have hr : (16 * G.numEdges * G.deg i) * ((ε * ε).inv * (L * L).inv) * log (256 * G.numEdges / (ε * δ)) =
      ((16 * G.numEdges * G.deg i) * (ε * ε).inv * log (256 * G.numEdges / (ε * δ))) * (L * L).inv := by
    rw [← mul_assoc (16 * G.numEdges * G.deg i),
      mul_assoc ((16 * G.numEdges * G.deg i) * (ε * ε).inv) (L * L).inv,
      mul_comm (L * L).inv (log (256 * G.numEdges / (ε * δ))), ← mul_assoc]
  rwa [hr] at hmul

/-- **Theorem C (Curvature-Amplified `VisitBeforeReturn` Relative Resistance Guarantee):**
    Let `L_ij := 1 + (D_ij / 2) * κ_+(i, j)` be the Ollivier–Ricci conductance lower bound
    from Theorem A, and let `G_hat^(L) := max(L_ij, (d_i/2) p_hat_ij + (d_j/2) p_hat_ji)`
    and `R_hat^(L) := 1 / G_hat^(L)`.
    Running `VisitBeforeReturn` for `T ≥ T_req_edge G i j tMix (L_ij * ε) δ` steps
    (whose dominant `T_1, T_2` terms are reduced by `L_ij^2 = (1 + (D_ij/2) κ_+)^2`)
    guarantees `P(|R_hat^(L) - R_ij| / R_ij ≥ ε) ≤ δ`! -/
theorem theoremC_curvature_amplified_vbr {n T Ω : Nat} (G : FiniteGraph n) (P : FinProb Ω)
    {dist : Fin n → Fin n → Nat} (hdist : ∀ u v : Fin n, u ≠ v → 1 ≤ dist u v)
    (tMix : R) (i j : Fin n) (hij : G.adj i j = true)
    (pij pji Gij κ : R)
    (hκ : G.IsOllivierRicci dist i j κ) (hG : G.IsEffectiveConductance i j Gij)
    (Ni Nj : Fin Ω → Nat) (pHat_ij pHat_ji : Fin Ω → R)
    (pTilde_ij pTilde_ji : Nat → Fin Ω → R)
    (hm : 0 < G.numEdgesNat) (hT : 0 < T)
    (hdi : 0 < G.degNat i) (hdj : 0 < G.degNat j) (htMix : 0 < tMix)
    (hpij0 : 0 ≤ pij) (hpij1 : pij ≤ 1)
    (hpji0 : 0 ≤ pji) (hpji1 : pji ≤ 1)
    (hGeq : Gij = (G.deg i / 2) * pij + (G.deg j / 2) * pji)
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
    (hε_ub : (1 + (G.dMaxPair i j / 2) * rmax 0 κ) * ε <
      (G.dMinPair i j * G.dMinPair i j) / (4 * G.numEdges))
    (hT_req : T_req_edge G i j tMix ((1 + (G.dMaxPair i j / 2) * rmax 0 κ) * ε) δ ≤ ofNat T) :
    let L : R := 1 + (G.dMaxPair i j / 2) * rmax 0 κ
    let GhatL : Fin Ω → R := fun ω => rmax L ((G.deg i / 2) * pHat_ij ω + (G.deg j / 2) * pHat_ji ω)
    P.prob (fun ω => ε ≤ abs (1 / GhatL ω - 1 / Gij) / (1 / Gij)) ≤ δ := by
  intro L GhatL
  have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
  -- `1 ≤ L ≤ Gij` by Theorem A (lower half, no `2 < d_i + d_j` needed!)
  have hL1 : 1 ≤ L := by
    dsimp [L]
    have hnn := mul_nonneg (div_nonneg (ofNat_nonneg (G.dMaxPairNat i j)) h2pos.1) (le_rmax_left 0 κ)
    have := add_le_add_left hnn 1; rwa [add_zero] at this
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hLG : L ≤ Gij := by
    have h1 := dMaxPair_mul_kplus_le_triangles G hdist hdi hdj hκ
    have h2 := div_le_div_of_nonneg_right h1 h2pos.1
    have hl : (G.dMaxPair i j * rmax 0 κ) / 2 = (G.dMaxPair i j / 2) * rmax 0 κ := by
      show (G.dMaxPair i j * rmax 0 κ) * (2 : R).inv = (G.dMaxPair i j * (2 : R).inv) * rmax 0 κ
      rw [mul_assoc, mul_comm (rmax 0 κ) (2 : R).inv, ← mul_assoc]
    rw [hl] at h2
    exact le_trans (add_le_add_left h2 1) (effectiveConductance_ge_one_add_half_triangles G hij hG)
  have hGpos : 0 < Gij := lt_of_lt_of_le hLpos hLG
  -- Step 1: Relative resistance error `≥ ε` implies `|GhatL - Gij| ≥ L * ε`
  have hstep1 : P.prob (fun ω => ε ≤ abs (1 / GhatL ω - 1 / Gij) / (1 / Gij)) ≤
      P.prob (fun ω => L * ε ≤ abs (GhatL ω - Gij)) := by
    apply P.prob_mono
    intro ω hω
    have hrel := resistance_rel_error_le_div_L hLpos hGpos
      (le_rmax_left L ((G.deg i / 2) * pHat_ij ω + (G.deg j / 2) * pHat_ji ω))
    have h1 := le_trans hω hrel
    have h2 := mul_le_mul_of_nonneg_left h1 hLpos.1
    have hr : L * (abs (GhatL ω - Gij) / L) = abs (GhatL ω - Gij) := by
      rw [mul_comm, mul_div_cancel hLpos.2.symm]
    rwa [hr] at h2
  -- Step 2: `|GhatL - Gij| ≤ |(d_i/2) pHat_ij + (d_j/2) pHat_ji - Gij|`, union bound at `L * ε`
  have hstep2 : P.prob (fun ω => L * ε ≤ abs (GhatL ω - Gij)) ≤
      P.prob (fun ω => (L * ε) / G.deg i ≤ abs (pHat_ij ω - pij)) +
      P.prob (fun ω => (L * ε) / G.deg j ≤ abs (pHat_ji ω - pji)) := by
    have hdipos : (0 : R) < G.deg i := ofNat_pos hdi
    have hdjpos : (0 : R) < G.deg j := ofNat_pos hdj
    have hsub : ∀ ω, L * ε ≤ abs (GhatL ω - Gij) →
        ((L * ε) / G.deg i ≤ abs (pHat_ij ω - pij)) ∨
        ((L * ε) / G.deg j ≤ abs (pHat_ji ω - pji)) := by
      intro ω hω
      have hclip := abs_rmax_le_sub_le (x := (G.deg i / 2) * pHat_ij ω + (G.deg j / 2) * pHat_ji ω) hLG
      have hdiff : ((G.deg i / 2) * pHat_ij ω + (G.deg j / 2) * pHat_ji ω) - Gij =
          (G.deg i / 2) * (pHat_ij ω - pij) + (G.deg j / 2) * (pHat_ji ω - pji) := by
        rw [hGeq, sub_eq_add_neg, neg_add, sub_eq_add_neg, sub_eq_add_neg,
          left_distrib, left_distrib, mul_neg, mul_neg]
        rw [add_assoc ((G.deg i / 2) * pHat_ij ω), ← add_assoc ((G.deg j / 2) * pHat_ji ω),
          add_comm ((G.deg j / 2) * pHat_ji ω) (-((G.deg i / 2) * pij)),
          add_assoc (-((G.deg i / 2) * pij)), ← add_assoc ((G.deg i / 2) * pHat_ij ω)]
      rw [hdiff] at hclip
      have htri := abs_add ((G.deg i / 2) * (pHat_ij ω - pij)) ((G.deg j / 2) * (pHat_ji ω - pji))
      rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hdipos.1 h2pos.1),
        abs_of_nonneg (div_nonneg hdjpos.1 h2pos.1)] at htri
      have herr := le_trans hω (le_trans hclip htri)
      exact Classical.byContradiction fun hnor => by
        have h1 : abs (pHat_ij ω - pij) < (L * ε) / G.deg i := not_le.mp (fun h => hnor (Or.inl h))
        have h2 : abs (pHat_ji ω - pji) < (L * ε) / G.deg j := not_le.mp (fun h => hnor (Or.inr h))
        have hm1 := mul_lt_mul_of_pos_left h1 (div_pos hdipos h2pos)
        have hm2 := mul_lt_mul_of_pos_left h2 (div_pos hdjpos h2pos)
        have hr1 : (G.deg i / 2) * ((L * ε) / G.deg i) = (L * ε) / 2 := by
          show (G.deg i * (2 : R).inv) * ((L * ε) * (G.deg i).inv) = (L * ε) * (2 : R).inv
          rw [mul_comm (G.deg i) (2 : R).inv, mul_assoc (2 : R).inv (G.deg i),
            mul_comm (L * ε) (G.deg i).inv, ← mul_assoc (G.deg i) (G.deg i).inv (L * ε),
            mul_inv_cancel hdipos.2.symm, one_mul, mul_comm]
        have hr2 : (G.deg j / 2) * ((L * ε) / G.deg j) = (L * ε) / 2 := by
          show (G.deg j * (2 : R).inv) * ((L * ε) * (G.deg j).inv) = (L * ε) * (2 : R).inv
          rw [mul_comm (G.deg j) (2 : R).inv, mul_assoc (2 : R).inv (G.deg j),
            mul_comm (L * ε) (G.deg j).inv, ← mul_assoc (G.deg j) (G.deg j).inv (L * ε),
            mul_inv_cancel hdjpos.2.symm, one_mul, mul_comm]
        rw [hr1] at hm1; rw [hr2] at hm2
        have hsum : (G.deg i / 2) * abs (pHat_ij ω - pij) + (G.deg j / 2) * abs (pHat_ji ω - pji) <
            (L * ε) / 2 + (L * ε) / 2 :=
          lt_trans (add_lt_add_right hm1 _) (add_lt_add_left hm2 _)
        rw [half_add_half] at hsum
        exact (lt_iff_le_not_le.mp hsum).2 herr
    exact le_trans (P.prob_mono hsub) (P.prob_union_le _ _)
  -- Step 3: Apply `phat_scaled_bound_half_delta` at tolerance `ε' = L * ε` to both endpoints!
  have hε'_pos : 0 < L * ε := mul_pos hLpos hε_pos
  have hT_di : G.deg i / (L * ε) ≤ ofNat T :=
    le_trans (le_trans (le_rmax_left _ _) (le_rmax_left _ _)) hT_req
  have hT_dj : G.deg j / (L * ε) ≤ ofNat T :=
    le_trans (le_trans (le_rmax_right _ _) (le_rmax_left _ _)) hT_req
  have hT1_i : T1_thresh G i (L * ε) δ ≤ ofNat T :=
    le_trans (le_trans (le_trans (le_rmax_left _ _) (le_rmax_left _ _)) (le_rmax_right _ _)) hT_req
  have hT2_i : T2_thresh G i tMix (L * ε) δ ≤ ofNat T :=
    le_trans (le_trans (le_trans (le_rmax_right _ _) (le_rmax_left _ _)) (le_rmax_right _ _)) hT_req
  have hT1_j : T1_thresh G j (L * ε) δ ≤ ofNat T :=
    le_trans (le_trans (le_trans (le_rmax_left _ _) (le_rmax_right _ _)) (le_rmax_right _ _)) hT_req
  have hT2_j : T2_thresh G j tMix (L * ε) δ ≤ ofNat T :=
    le_trans (le_trans (le_trans (le_rmax_right _ _) (le_rmax_right _ _)) (le_rmax_right _ _)) hT_req
  have hbi := phat_scaled_bound_half_delta G P tMix i j pij Ni pHat_ij pTilde_ij
    hm hT hdi htMix hpij0 hpij1 hNi_conc hpHat_ij_eq hpTilde_ij_bounds hpTilde_ij_mean hpTilde_ij_indep
    hε'_pos hδ_pos hε_ub hT_di hT1_i hT2_i
  have hε_ub_ji : L * ε < (G.dMinPair j i * G.dMinPair j i) / (4 * G.numEdges) := by
    rwa [G.dMinPair_comm j i]
  have hbj := phat_scaled_bound_half_delta G P tMix j i pji Nj pHat_ji pTilde_ji
    hm hT hdj htMix hpji0 hpji1 hNj_conc hpHat_ji_eq hpTilde_ji_bounds hpTilde_ji_mean hpTilde_ji_indep
    hε'_pos hδ_pos hε_ub_ji hT_dj hT1_j hT2_j
  have hsum := add_le_add hbi hbj
  rw [half_add_half] at hsum
  exact le_trans (le_trans hstep1 hstep2) hsum

/-! ### Part 8: Mandatory Non-Vacuity Witness `example`s on `K_3` and `K_4` -/

/-- Non-vacuity witness 1: Theorem A on `K_4` with exact equality `2 = 2 = 2 = 2`! -/
example :
    let G := completeGraph 4
    let i : Fin 4 := ⟨0, by omega⟩
    let j : Fin 4 := ⟨1, by omega⟩
    (1 + (G.dMaxPair i j / 2) * rmax 0 (ofNat 2 / ofNat 3) ≤ 1 + G.commonNeighbors i j / 2) ∧
    (1 + G.commonNeighbors i j / 2 ≤ ofNat 4 / 2) ∧
    (ofNat 4 / 2 ≤ 1 + ((G.deg i - 1) * (G.deg j - 1)) / (G.deg i + G.deg j - 2)) := by
  have hij : (⟨0, by omega⟩ : Fin 4) ≠ ⟨1, by omega⟩ := by decide
  have hij_adj : (completeGraph 4).adj ⟨0, by omega⟩ ⟨1, by omega⟩ = true := by decide
  have hd : 2 < (completeGraph 4).degNat ⟨0, by omega⟩ + (completeGraph 4).degNat ⟨1, by omega⟩ := by
    rw [completeGraph_degNat, completeGraph_degNat]; omega
  exact theoremA_curvature_conductance_sandwich (completeGraph 4)
    (fun u v huv => by simp [discreteDist, huv]) hij_adj hd
    (completeGraph_ollivierRicci (by omega) hij)
    (completeGraph_effectiveConductance (by omega) hij)

/-- Non-vacuity witness 2: Theorem B (Foster–Ollivier & Regular Ceiling) on `K_4`
    (`n = 4, M = 6, d = 3, G_e = 2, R_e = 1/2, ∑ R_e = 3 = n - 1, κ_0 = 2/3 = 4/3 - 2/3`)! -/
example :
    (ofNat 2 / ofNat 3 : R) ≤ ofNat 4 / ofNat 3 - 2 / ofNat 3 := by
  let edges : Fin 6 → Fin 4 × Fin 4 := fun k =>
    match k with
    | ⟨0, _⟩ => (⟨0, by omega⟩, ⟨1, by omega⟩)
    | ⟨1, _⟩ => (⟨0, by omega⟩, ⟨2, by omega⟩)
    | ⟨2, _⟩ => (⟨0, by omega⟩, ⟨3, by omega⟩)
    | ⟨3, _⟩ => (⟨1, by omega⟩, ⟨2, by omega⟩)
    | ⟨4, _⟩ => (⟨1, by omega⟩, ⟨3, by omega⟩)
    | ⟨5, _⟩ => (⟨2, by omega⟩, ⟨3, by omega⟩)
  have hne : ∀ k : Fin 6, (edges k).1 ≠ (edges k).2 := by
    intro ⟨k, hk⟩
    match k with
    | 0 => intro h; cases h
    | 1 => intro h; cases h
    | 2 => intro h; cases h
    | 3 => intro h; cases h
    | 4 => intro h; cases h
    | 5 => intro h; cases h
  have hedge : ∀ k : Fin 6, (completeGraph 4).adj (edges k).1 (edges k).2 = true := by
    intro k; simp [completeGraph, hne k]
  have hfoster : finSum (fun _ : Fin 6 => 1 / (ofNat 4 / 2 : R)) = ofNat 3 := by
    rw [finSum_const]
    have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
    have h42 : (ofNat 4 / 2 : R) = 2 := by
      have h4 : (4 : R) = 2 * 2 := (ofNat_mul 2 2).symm
      show (4 : R) * (2 : R).inv = 2
      rw [h4, mul_assoc, mul_inv_cancel h2pos.2.symm, mul_one]
    rw [h42]
    have h6 : (6 : R) = 3 * 2 := (ofNat_mul 3 2).symm
    show (6 : R) * (1 * (2 : R).inv) = 3
    rw [one_mul, h6, mul_assoc, mul_inv_cancel h2pos.2.symm, mul_one]
  have hκ0_nn : (0 : R) ≤ ofNat 2 / ofNat 3 :=
    div_nonneg (ofNat_nonneg 2) (ofNat_pos (show 0 < 3 by omega)).1
  exact theoremB_regular_curvature_ceiling (completeGraph 4) (by omega) (show 0 < 3 by omega)
    (by omega) (fun u v huv => by simp [discreteDist, huv])
    edges (fun _ => ofNat 4 / 2) (fun _ => ofNat 2 / ofNat 3)
    (fun k => by unfold FiniteGraph.dMaxPairNat; rw [completeGraph_degNat, completeGraph_degNat]; rfl)
    hedge
    (fun k => completeGraph_effectiveConductance (by omega) (hne k))
    (fun k => completeGraph_ollivierRicci (by omega) (hne k))
    hfoster hκ0_nn (fun _ => le_rmax_right 0 _)

/-- Non-vacuity witness 3: Theorem C regime is inhabited on `K_4` with `L = 2` (`4x` speedup in `T_1, T_2`)
    and `ε = 1 / 8`, `L * ε = 1 / 4 < 3^2 / (4 * 6) = 3 / 8`! -/
example :
    let G := completeGraph 4
    let i : Fin 4 := ⟨0, by omega⟩
    let j : Fin 4 := ⟨1, by omega⟩
    let L : R := 1 + (G.dMaxPair i j / 2) * rmax 0 (ofNat 2 / ofNat 3)
    L = 2 ∧ L * (1 / 8) < (G.dMinPair i j * G.dMinPair i j) / (4 * G.numEdges) := by
  have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
  have h3pos : (0 : R) < 3 := ofNat_pos (show 0 < 3 by omega)
  have hD : (completeGraph 4).dMaxPair ⟨0, by omega⟩ ⟨1, by omega⟩ = 3 := by
    unfold FiniteGraph.dMaxPair FiniteGraph.dMaxPairNat
    rw [completeGraph_degNat, completeGraph_degNat]; rfl
  have hdmin : (completeGraph 4).dMinPair ⟨0, by omega⟩ ⟨1, by omega⟩ = 3 := by
    unfold FiniteGraph.dMinPair FiniteGraph.dMinPairNat
    rw [completeGraph_degNat, completeGraph_degNat]; rfl
  have hm : (completeGraph 4).numEdges = 6 := by
    unfold FiniteGraph.numEdges
    have h : (completeGraph 4).numEdgesNat = 6 := by decide
    rw [h]; rfl
  have hkp : rmax 0 (ofNat 2 / ofNat 3 : R) = ofNat 2 / ofNat 3 := by
    unfold rmax
    have hnn : (0 : R) ≤ ofNat 2 / ofNat 3 := div_nonneg (ofNat_nonneg 2) (ofNat_pos (show 0 < 3 by omega)).1
    exact if_pos hnn
  have hL : (1 : R) + ((completeGraph 4).dMaxPair ⟨0, by omega⟩ ⟨1, by omega⟩ / 2) *
      rmax 0 (ofNat 2 / ofNat 3) = 2 := by
    rw [hD, hkp]
    have hprod : (3 / 2 : R) * (ofNat 2 / ofNat 3) = 1 := by
      show (3 * (2 : R).inv) * (2 * (3 : R).inv) = 1
      rw [mul_assoc 3, ← mul_assoc (2 : R).inv 2, inv_mul_cancel h2pos.2.symm, one_mul,
        mul_inv_cancel h3pos.2.symm]
    rw [hprod]; exact (ofNat_add 1 1).symm
  refine ⟨hL, ?_⟩
  rw [hL, hdmin, hm]
  have h8pos : (0 : R) < 8 := ofNat_pos (show 0 < 8 by omega)
  have h24pos : (0 : R) < 4 * 6 := mul_pos (ofNat_pos (show 0 < 4 by omega)) (ofNat_pos (show 0 < 6 by omega))
  -- `2 * (1 / 8) < 9 / 24 ↔ 48 < 72`
  have hlt : (2 : R) * (4 * 6) < (3 * 3) * 8 := by
    have h48 : (2 : R) * (4 * 6) = ofNat 48 := by
      have h1 : (4 : R) * 6 = ofNat 24 := (ofNat_mul 4 6).symm
      rw [h1]; exact (ofNat_mul 2 24).symm
    have h72 : (3 * 3 : R) * 8 = ofNat 72 := by
      have h1 : (3 : R) * 3 = ofNat 9 := (ofNat_mul 3 3).symm
      rw [h1]; exact (ofNat_mul 9 8).symm
    rw [h48, h72, lt_iff_le_not_le]
    refine ⟨ofNat_le.mpr (show 48 ≤ 72 by omega), fun h => ?_⟩
    have := ofNat_le.mp h; omega
  have hmul := mul_lt_mul_of_pos_right hlt (mul_pos (inv_pos h8pos) (inv_pos h24pos))
  have hl : (2 : R) * (4 * 6) * ((8 : R).inv * (4 * 6 : R).inv) = 2 * (1 / 8) := by
    show 2 * (4 * 6) * ((8 : R).inv * (4 * 6 : R).inv) = 2 * (1 * (8 : R).inv)
    rw [one_mul, mul_comm (8 : R).inv (4 * 6 : R).inv, ← mul_assoc,
      mul_assoc 2 (4 * 6), mul_inv_cancel h24pos.2.symm, mul_one]
  have hr : (3 * 3 : R) * 8 * ((8 : R).inv * (4 * 6 : R).inv) = (3 * 3) / (4 * 6) := by
    show (3 * 3) * 8 * ((8 : R).inv * (4 * 6 : R).inv) = (3 * 3) * (4 * 6 : R).inv
    rw [← mul_assoc ((3 * 3) * 8), mul_assoc (3 * 3) 8 (8 : R).inv,
      mul_inv_cancel h8pos.2.symm, mul_one]
  rwa [hl, hr] at hmul

end EdgeConductance
