import EdgeConductance.ExpLog

/-!
# EdgeConductance.Graph

Section I-A of the paper: finite undirected unweighted graphs `G = (V, E)`,
degrees `d_i, d_min, d_max, d_ij, D_ij`, handshaking lemma `∑ d_i = 2m`,
simple random walk transition matrix `P`, stationary distribution `π_i = d_i / (2m)`,
detailed balance, stationarity, average degree `d_avg`, total variation distance
`d_TV`, and effective conductance / resistance identities (Eq. 1).
-/

namespace EdgeConductance

open R

/-- A finite undirected, unweighted, loopless graph on `Fin n`. -/
structure FiniteGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ i j, adj i j = adj j i
  loopless : ∀ i, adj i i = false

namespace FiniteGraph

variable {n : Nat} (G : FiniteGraph n)

/-- Edge predicate `(i, j) ∈ E`. -/
def isEdge (i j : Fin n) : Prop := G.adj i j = true

/-- Degree `d_i = |∂_i|` as a `Nat`. -/
def degNat (i : Fin n) : Nat :=
  (List.finRange n).countP (fun j => G.adj i j)

/-- Degree `d_i` as a real number `R`. -/
def deg (i : Fin n) : R := ofNat (G.degNat i)

/-- Twice the number of edges: `2m = ∑_{i ∈ V} d_i`. -/
def twoMNat : Nat :=
  (List.finRange n).foldl (fun acc i => acc + G.degNat i) 0

/-- Number of undirected edges `m = |E| = (∑ d_i) / 2`. -/
def numEdgesNat : Nat := G.twoMNat / 2

def numEdges : R := ofNat G.numEdgesNat

/-- Minimum and maximum degree of an edge `(i, j)`: `d_ij` and `D_ij`. -/
def dMinPairNat (i j : Fin n) : Nat := min (G.degNat i) (G.degNat j)
def dMaxPairNat (i j : Fin n) : Nat := max (G.degNat i) (G.degNat j)
def dMinPair (i j : Fin n) : R := ofNat (G.dMinPairNat i j)
def dMaxPair (i j : Fin n) : R := ofNat (G.dMaxPairNat i j)

/-- Maximum degree `d_max` over `Fin n`. -/
def dMaxNat : Nat :=
  (List.finRange n).foldl (fun acc i => max acc (G.degNat i)) 0

def dMax : R := ofNat G.dMaxNat

/-- Minimum degree `d_min` over `Fin n` (for `n > 0`). -/
def dMinNat (hn : 0 < n) : Nat :=
  (List.finRange n).foldl (fun acc i => min acc (G.degNat i)) (G.degNat ⟨0, hn⟩)

def dMin (hn : 0 < n) : R := ofNat (G.dMinNat hn)

theorem dMinPair_le_left (i j : Fin n) : G.dMinPair i j ≤ G.deg i :=
  ofNat_le.mpr (Nat.min_le_left _ _)

theorem dMinPair_le_right (i j : Fin n) : G.dMinPair i j ≤ G.deg j :=
  ofNat_le.mpr (Nat.min_le_right _ _)

theorem le_dMaxPair_left (i j : Fin n) : G.deg i ≤ G.dMaxPair i j :=
  ofNat_le.mpr (Nat.le_max_left _ _)

theorem le_dMaxPair_right (i j : Fin n) : G.deg j ≤ G.dMaxPair i j :=
  ofNat_le.mpr (Nat.le_max_right _ _)

theorem dMinPair_comm (i j : Fin n) : G.dMinPair i j = G.dMinPair j i := by
  unfold dMinPair dMinPairNat; congr 1; exact Nat.min_comm _ _

theorem dMaxPair_comm (i j : Fin n) : G.dMaxPair i j = G.dMaxPair j i := by
  unfold dMaxPair dMaxPairNat; congr 1; exact Nat.max_comm _ _

private theorem foldl_max_ge : ∀ (l : List (Fin n)) (init : Nat),
    init ≤ l.foldl (fun acc i => max acc (G.degNat i)) init := by
  intro l
  induction l with
  | nil => intro init; exact Nat.le_refl init
  | cons x xs ih =>
    intro init
    exact Nat.le_trans (Nat.le_max_left init (G.degNat x)) (ih (max init (G.degNat x)))

private theorem foldl_max_mem : ∀ (l : List (Fin n)) (init : Nat) (x : Fin n),
    x ∈ l → G.degNat x ≤ l.foldl (fun acc i => max acc (G.degNat i)) init := by
  intro l
  induction l with
  | nil => intro _ _ h; cases h
  | cons y ys ih =>
    intro init x hx
    cases hx with
    | head =>
      exact Nat.le_trans (Nat.le_max_right init (G.degNat y)) (G.foldl_max_ge ys _)
    | tail _ hmem =>
      exact ih (max init (G.degNat y)) x hmem

private theorem mem_finRange' (i : Fin n) : i ∈ List.finRange n := by
  have hget : (List.finRange n)[i.val]'(by simp) = i := by simp
  rw [← hget]
  exact List.getElem_mem _

private theorem nodup_finRange' (m : Nat) : (List.finRange m).Nodup := by
  induction m with
  | zero => exact List.nodup_nil
  | succ m ih =>
    rw [List.finRange_succ, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      obtain ⟨j, _, hj⟩ := List.mem_map.mp hmem
      exact absurd (congrArg Fin.val hj) (by simp)
    · have hmap : ∀ (l : List (Fin m)), l.Nodup → (l.map Fin.succ).Nodup := by
        intro l; induction l with
        | nil => intro _; exact List.nodup_nil
        | cons x xs ihl =>
          intro hnd
          have hnd' := List.nodup_cons.mp hnd
          rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hmem => ?_, ihl hnd'.2⟩
          obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hmem
          have : y = x := Fin.ext (by have := congrArg Fin.val hxy; simp at this; exact this)
          exact hnd'.1 (this ▸ hy)
      exact hmap (List.finRange m) ih

theorem degNat_le_dMaxNat (i : Fin n) : G.degNat i ≤ G.dMaxNat :=
  G.foldl_max_mem (List.finRange n) 0 i (mem_finRange' i)

theorem deg_le_dMax (i : Fin n) : G.deg i ≤ G.dMax :=
  ofNat_le.mpr (G.degNat_le_dMaxNat i)

private theorem foldl_min_le : ∀ (l : List (Fin n)) (init : Nat),
    l.foldl (fun acc i => min acc (G.degNat i)) init ≤ init := by
  intro l
  induction l with
  | nil => intro init; exact Nat.le_refl init
  | cons x xs ih =>
    intro init
    exact Nat.le_trans (ih (min init (G.degNat x))) (Nat.min_le_left init (G.degNat x))

private theorem foldl_min_mem : ∀ (l : List (Fin n)) (init : Nat) (x : Fin n),
    x ∈ l → l.foldl (fun acc i => min acc (G.degNat i)) init ≤ G.degNat x := by
  intro l
  induction l with
  | nil => intro _ _ h; cases h
  | cons y ys ih =>
    intro init x hx
    cases hx with
    | head =>
      exact Nat.le_trans (G.foldl_min_le ys _) (Nat.min_le_right init (G.degNat y))
    | tail _ hmem =>
      exact ih (min init (G.degNat y)) x hmem

theorem dMinNat_le_degNat (hn : 0 < n) (i : Fin n) : G.dMinNat hn ≤ G.degNat i :=
  G.foldl_min_mem (List.finRange n) (G.degNat ⟨0, hn⟩) i (mem_finRange' i)

theorem dMin_le_deg (hn : 0 < n) (i : Fin n) : G.dMin hn ≤ G.deg i :=
  ofNat_le.mpr (G.dMinNat_le_degNat hn i)

theorem dMin_le_dMinPair (hn : 0 < n) (i j : Fin n) : G.dMin hn ≤ G.dMinPair i j := by
  unfold dMin dMinPair dMinPairNat
  apply ofNat_le.mpr
  exact Nat.le_min.mpr ⟨G.dMinNat_le_degNat hn i, G.dMinNat_le_degNat hn j⟩

theorem dMaxPair_le_dMax (i j : Fin n) : G.dMaxPair i j ≤ G.dMax := by
  unfold dMaxPair dMaxPairNat dMax
  apply ofNat_le.mpr
  exact Nat.max_le.mpr ⟨G.degNat_le_dMaxNat i, G.degNat_le_dMaxNat j⟩

/-- Helper: `foldl (· + f ·)` over `List.finRange n` equals `finSum (fun i => ofNat (f i))`. -/
private theorem foldl_add_init {α : Type} (f : α → Nat) :
    ∀ (l : List α) (init : Nat), l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  intro l
  induction l with
  | nil => intro init; simp
  | cons x xs ih =>
    intro init
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f x), ih (f x), Nat.add_assoc]

/-- Sum of `degNat` over `Fin n` is even (Handshaking Lemma on `Nat`). -/
theorem twoMNat_even : 2 ∣ G.twoMNat := by
  -- `twoMNat` counts ordered pairs `(i, j)` with `adj i j = true`.
  -- Pairs with `i < j` and `j < i` are in bijection by `G.symm`, and `i = j` is impossible by `G.loopless`.
  have hcount : ∀ (k : Nat) (hk : k ≤ n),
      ∃ c : Nat,
        (List.finRange n).foldl (fun acc i => acc + (if i.val < k then (List.finRange n).countP (fun j => j.val < k && G.adj i j) else 0)) 0 = 2 * c := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, ?_⟩
      have h0 : ∀ (l : List (Fin n)) (init : Nat),
          l.foldl (fun acc i => acc + (if i.val < 0 then (List.finRange n).countP (fun j => j.val < 0 && G.adj i j) else 0)) init = init := by
        intro l; induction l with
        | nil => intro init; rfl
        | cons x xs ih =>
          intro init
          simp only [List.foldl_cons, Nat.not_lt_zero, ↓reduceIte, Nat.add_zero]
          exact ih init
      exact h0 (List.finRange n) 0
    | succ k ih =>
      intro hk
      obtain ⟨c, hc⟩ := ih (by omega)
      -- Adding vertex `v = ⟨k, hk⟩` increases the sum by `2 * (neighbors of v with index < k)`!
      let v : Fin n := ⟨k, hk⟩
      let d_prev := (List.finRange n).countP (fun j => j.val < k && G.adj v j)
      refine ⟨c + d_prev, ?_⟩
      -- Split the inner countP for `i < k + 1` into `i < k` and `i = k`
      have hsplit_inner : ∀ (l : List (Fin n)) (f g : Fin n → Nat) (init : Nat),
          l.foldl (fun acc x => acc + (f x + g x)) init =
          l.foldl (fun acc x => acc + f x) init + l.foldl (fun acc x => acc + g x) 0 := by
        intro l f g
        induction l with
        | nil => intro init; simp
        | cons x xs ihs =>
          intro init
          simp only [List.foldl_cons, Nat.zero_add]
          rw [ihs (init + (f x + g x)), foldl_add_init f xs (init + f x),
            foldl_add_init g xs (g x), foldl_add_init f xs (init + (f x + g x))]
          omega
      have hstep : ∀ i : Fin n,
          (if i.val < k + 1 then (List.finRange n).countP (fun j => j.val < k + 1 && G.adj i j) else 0) =
          (if i.val < k then (List.finRange n).countP (fun j => j.val < k && G.adj i j) else 0) +
          ((if i.val < k && G.adj i v then 1 else 0) + (if i = v then d_prev else 0)) := by
        intro i
        by_cases hik : i.val < k
        · have hik1 : i.val < k + 1 := by omega
          have hne : i ≠ v := fun h => by have := congrArg Fin.val h; dsimp [v] at this; omega
          simp only [hik, hik1, hne, ↓reduceIte, Nat.add_zero]
          -- `countP (j < k+1 ∧ adj i j) = countP (j < k ∧ adj i j) + (if adj i v then 1 else 0)`
          have hcp : ∀ (l : List (Fin n)), l.Nodup →
              (v ∈ l → l.countP (fun j => j.val < k + 1 && G.adj i j) =
                l.countP (fun j => j.val < k && G.adj i j) + (if G.adj i v then 1 else 0)) ∧
              (v ∉ l → l.countP (fun j => j.val < k + 1 && G.adj i j) =
                l.countP (fun j => j.val < k && G.adj i j)) := by
            intro l hnd
            induction l with
            | nil => constructor <;> intro h <;> simp at h ⊢
            | cons x xs ihc =>
              have hnd' := List.nodup_cons.mp hnd
              obtain ⟨hmem_ih, hnmem_ih⟩ := ihc hnd'.2
              constructor
              · intro hv
                simp only [List.countP_cons]
                by_cases hxv : x = v
                · subst hxv
                  have hnot : v ∉ xs := hnd'.1
                  rw [hnmem_ih hnot]
                  have hvlt : ¬ (v.val < k) := by dsimp [v]; omega
                  have hvlt1 : v.val < k + 1 := by dsimp [v]; omega
                  cases hadj : G.adj i v <;> simp [hvlt, hvlt1]
                · have hvxs : v ∈ xs := by cases hv with | head => exact absurd rfl hxv | tail _ h => exact h
                  rw [hmem_ih hvxs]
                  have hlt_eq : (x.val < k + 1) = (x.val < k) := by
                    apply propext; constructor <;> intro h
                    · have : x.val ≠ k := fun heq => hxv (Fin.ext heq)
                      omega
                    · omega
                  simp only [hlt_eq]; omega
              · intro hnv
                simp only [List.countP_cons]
                have hxv : x ≠ v := fun h => hnv (h ▸ List.Mem.head xs)
                have hnvxs : v ∉ xs := fun h => hnv (List.Mem.tail x h)
                rw [hnmem_ih hnvxs]
                have hlt_eq : (x.val < k + 1) = (x.val < k) := by
                  apply propext; constructor <;> intro h
                  · have : x.val ≠ k := fun heq => hxv (Fin.ext heq)
                    omega
                  · omega
                simp only [hlt_eq]
          exact (hcp (List.finRange n) (nodup_finRange' n)).1 (mem_finRange' v)
        · by_cases hi_eq : i = v
          · subst hi_eq
            have hvlt : ¬ (v.val < k) := by dsimp [v]; omega
            have hvlt1 : v.val < k + 1 := by dsimp [v]; omega
            simp only [hvlt, hvlt1, ↓reduceIte, Nat.zero_add, decide_false, Bool.false_and, Bool.false_eq_true]
            -- `countP (j < k+1 ∧ adj v j) = countP (j < k ∧ adj v j)` since `adj v v = false`!
            have hcp_eq : ∀ (l : List (Fin n)),
                l.countP (fun j => j.val < k + 1 && G.adj v j) =
                l.countP (fun j => j.val < k && G.adj v j) := by
              intro l; induction l with
              | nil => rfl
              | cons x xs ihc =>
                simp only [List.countP_cons, ihc]
                by_cases hxv : x = v
                · subst hxv; simp [G.loopless v]
                · have hlt_eq : (x.val < k + 1) = (x.val < k) := by
                    apply propext; constructor <;> intro h
                    · have : x.val ≠ k := fun heq => hxv (Fin.ext heq)
                      omega
                    · omega
                  simp only [hlt_eq]
            exact hcp_eq (List.finRange n)
          · have hlt1 : ¬ (i.val < k + 1) := by
              intro h; apply hi_eq; apply Fin.ext; dsimp [v]; omega
            simp [hik, hlt1, hi_eq]
      have hrewrite : (List.finRange n).foldl (fun acc i => acc + (if i.val < k + 1 then (List.finRange n).countP (fun j => j.val < k + 1 && G.adj i j) else 0)) 0 =
          (List.finRange n).foldl (fun acc i => acc + ((if i.val < k then (List.finRange n).countP (fun j => j.val < k && G.adj i j) else 0) +
            ((if i.val < k && G.adj i v then 1 else 0) + (if i = v then d_prev else 0)))) 0 := by
        congr 1; funext acc i; rw [hstep i]
      rw [hrewrite, hsplit_inner, hc, hsplit_inner]
      -- Now show `∑_i (if i < k ∧ adj i v then 1 else 0) = d_prev` and `∑_i (if i = v then d_prev else 0) = d_prev`
      have hs1 : (List.finRange n).foldl (fun acc i => acc + if (i.val < k && G.adj i v) = true then 1 else 0) 0 = d_prev := by
        have hgen : ∀ (l : List (Fin n)) (init : Nat),
            l.foldl (fun acc i => acc + if (i.val < k && G.adj i v) = true then 1 else 0) init =
            init + l.countP (fun j => j.val < k && G.adj v j) := by
          intro l; induction l with
          | nil => intro init; simp
          | cons x xs ihg =>
            intro init
            simp only [List.foldl_cons, List.countP_cons, G.symm x v]
            rw [ihg]
            cases (x.val < k && G.adj v x) <;> simp <;> omega
        simpa [d_prev] using hgen (List.finRange n) 0
      have hs2 : (List.finRange n).foldl (fun acc i => acc + if i = v then d_prev else 0) 0 = d_prev := by
        have hgen : ∀ (l : List (Fin n)) (init : Nat), l.Nodup →
            (v ∈ l → l.foldl (fun acc i => acc + if i = v then d_prev else 0) init = init + d_prev) ∧
            (v ∉ l → l.foldl (fun acc i => acc + if i = v then d_prev else 0) init = init) := by
          intro l; induction l with
          | nil => intro init _; constructor <;> intro h <;> simp at h ⊢
          | cons x xs ihg =>
            intro init hnd
            have hnd' := List.nodup_cons.mp hnd
            constructor
            · intro hv
              simp only [List.foldl_cons]
              by_cases hxv : x = v
              · subst hxv; simp only [↓reduceIte]; exact (ihg (init + d_prev) hnd'.2).2 hnd'.1
              · have hvxs : v ∈ xs := by cases hv with | head => exact absurd rfl hxv | tail _ h => exact h
                simp only [hxv, ↓reduceIte, Nat.add_zero]
                exact (ihg init hnd'.2).1 hvxs
            · intro hnv
              simp only [List.foldl_cons]
              have hxv : x ≠ v := fun h => hnv (h ▸ List.Mem.head xs)
              have hnvxs : v ∉ xs := fun h => hnv (List.Mem.tail x h)
              simp only [hxv, ↓reduceIte, Nat.add_zero]
              exact (ihg init hnd'.2).2 hnvxs
        simpa using (hgen (List.finRange n) 0 (nodup_finRange' n)).1 (mem_finRange' v)
      rw [hs1, hs2]; omega
  obtain ⟨c, hc⟩ := hcount n (Nat.le_refl n)
  refine ⟨c, ?_⟩
  unfold twoMNat degNat
  have heq : (List.finRange n).foldl (fun acc i => acc + (List.finRange n).countP (fun j => G.adj i j)) 0 =
      (List.finRange n).foldl (fun acc i => acc + if i.val < n then (List.finRange n).countP (fun j => j.val < n && G.adj i j) else 0) 0 := by
    congr 1; funext acc i
    simp only [i.isLt, ↓reduceIte]
    congr 2; funext j; simp [j.isLt]
  rw [heq, hc]

/-- **Handshaking Lemma (Nat):** `twoMNat = 2 * numEdgesNat`. -/
theorem twoMNat_eq_two_mul_numEdgesNat : G.twoMNat = 2 * G.numEdgesNat := by
  obtain ⟨c, hc⟩ := G.twoMNat_even
  unfold numEdgesNat; rw [hc]; omega

/-- Link `List.finRange n` foldl to `finSum`. -/
theorem finSum_ofNat_eq_foldl (f : Fin n → Nat) :
    finSum (fun i => ofNat (f i)) = ofNat ((List.finRange n).foldl (fun acc i => acc + f i) 0) := by
  have hgen : ∀ (k : Nat) (hk : k ≤ n),
      natSum k (fun i => if h : i < n then ofNat (f ⟨i, h⟩) else 0) =
      ofNat (((List.finRange n).take k).foldl (fun acc i => acc + f i) 0) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [natSum_succ, ih (by omega)]
      simp only [show k < n by omega, ↓reduceDIte]
      have htake : (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [⟨k, hk⟩] := by
        have hlen : k < (List.finRange n).length := by simp; omega
        rw [List.take_succ_eq_append_getElem hlen]
        simp
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, ofNat_add]
  have h := hgen n (Nat.le_refl n)
  have htake_all : (List.finRange n).take n = List.finRange n := by
    rw [List.take_of_length_le]; simp
  rw [htake_all] at h
  exact h

/-- **Handshaking Lemma (Real):** `∑_{i ∈ V} d_i = 2 * m`. -/
theorem sum_deg_eq_two_mul_numEdges :
    finSum G.deg = 2 * G.numEdges := by
  unfold deg numEdges
  rw [finSum_ofNat_eq_foldl]
  show ofNat G.twoMNat = ofNat 2 * ofNat G.numEdgesNat
  rw [← ofNat_mul, G.twoMNat_eq_two_mul_numEdgesNat]

/-- Simple random walk transition matrix `P i j = 1 / d_i` if `(i, j) ∈ E` else `0`. -/
noncomputable def transProb (i j : Fin n) : R :=
  if G.adj i j then (1 : R) / G.deg i else 0

/-- Stationary distribution `π_i = d_i / (2 * m)`. -/
noncomputable def stationary (i : Fin n) : R :=
  G.deg i / (2 * G.numEdges)

theorem stationary_nonneg (i : Fin n) : 0 ≤ G.stationary i :=
  div_nonneg (ofNat_nonneg _) (mul_nonneg (ofNat_nonneg 2) (ofNat_nonneg _))

/-- `∑_{i ∈ V} π_i = 1` when `m > 0`. -/
theorem sum_stationary (hm : 0 < G.numEdgesNat) : finSum G.stationary = 1 := by
  unfold stationary
  have h2m_pos : (0 : R) < 2 * G.numEdges :=
    mul_pos (ofNat_pos (show 0 < 2 by omega)) (ofNat_pos hm)
  have hfact : finSum (fun i => G.deg i / (2 * G.numEdges)) = (2 * G.numEdges).inv * finSum G.deg := by
    rw [← finSum_mul_left]
    congr 1; funext i; exact mul_comm _ _
  rw [hfact, G.sum_deg_eq_two_mul_numEdges, inv_mul_cancel h2m_pos.2.symm]

/-- **Detailed Balance Equation:** `π_i * P_{ij} = π_j * P_{ji}` for all `i, j ∈ V`. -/
theorem detailed_balance (i j : Fin n) :
    G.stationary i * G.transProb i j = G.stationary j * G.transProb j i := by
  unfold stationary transProb
  by_cases hij : G.adj i j = true
  · have hji : G.adj j i = true := by rw [G.symm j i]; exact hij
    simp only [hij, hji, ↓reduceIte]
    -- Both sides equal `1 / (2 * m)` since `d_i > 0` and `d_j > 0`!
    have hdi_pos : 0 < G.degNat i := by
      unfold degNat
      have hmem : j ∈ List.finRange n := mem_finRange' j
      have hpos : ∀ (l : List (Fin n)), j ∈ l → 0 < l.countP (fun x => G.adj i x) := by
        intro l; induction l with
        | nil => intro h; cases h
        | cons x xs ih =>
          intro h; simp only [List.countP_cons]
          cases h with
          | head => simp [hij]
          | tail _ hm => have := ih hm; omega
      exact hpos (List.finRange n) hmem
    have hdj_pos : 0 < G.degNat j := by
      unfold degNat
      have hmem : i ∈ List.finRange n := mem_finRange' i
      have hpos : ∀ (l : List (Fin n)), i ∈ l → 0 < l.countP (fun x => G.adj j x) := by
        intro l; induction l with
        | nil => intro h; cases h
        | cons x xs ih =>
          intro h; simp only [List.countP_cons]
          cases h with
          | head => simp [hji]
          | tail _ hm => have := ih hm; omega
      exact hpos (List.finRange n) hmem
    have hdi_ne : G.deg i ≠ 0 := (ofNat_pos hdi_pos).2.symm
    have hdj_ne : G.deg j ≠ 0 := (ofNat_pos hdj_pos).2.symm
    have hl : G.deg i / (2 * G.numEdges) * (1 / G.deg i) = (2 * G.numEdges).inv := by
      show (G.deg i * (2 * G.numEdges).inv) * (1 * (G.deg i).inv) = (2 * G.numEdges).inv
      rw [one_mul, mul_comm (G.deg i), mul_assoc, mul_inv_cancel hdi_ne, mul_one]
    have hr : G.deg j / (2 * G.numEdges) * (1 / G.deg j) = (2 * G.numEdges).inv := by
      show (G.deg j * (2 * G.numEdges).inv) * (1 * (G.deg j).inv) = (2 * G.numEdges).inv
      rw [one_mul, mul_comm (G.deg j), mul_assoc, mul_inv_cancel hdj_ne, mul_one]
    rw [hl, hr]
  · have hji : G.adj j i = false := by rw [G.symm j i]; cases h : G.adj i j <;> simp_all
    have hij' : G.adj i j = false := by cases h : G.adj i j <;> simp_all
    simp only [hij', hji, Bool.false_eq_true, ↓reduceIte]
    rw [mul_zero, mul_zero]

/-- **Stationarity of `π`:** `∑_{i ∈ V} π_i * P_{ij} = π_j` for every node `j` with `d_j > 0`. -/
theorem stationary_invariant (j : Fin n) (hdj : 0 < G.degNat j) :
    finSum (fun i => G.stationary i * G.transProb i j) = G.stationary j := by
  have h1 : finSum (fun i => G.stationary i * G.transProb i j) =
      finSum (fun i => G.stationary j * G.transProb j i) := by
    congr 1; funext i; exact G.detailed_balance i j
  rw [h1, finSum_mul_left]
  -- Show `∑_i P_{ji} = 1`
  have hrow : finSum (fun i => G.transProb j i) = 1 := by
    unfold transProb
    have hpull : finSum (fun i => if G.adj j i = true then (1 : R) / G.deg j else 0) =
        (1 / G.deg j) * finSum (fun i => ofNat (if G.adj j i = true then 1 else 0)) := by
      rw [← finSum_mul_left]
      congr 1; funext i
      cases G.adj j i
      · show 0 = 1 / G.deg j * 0; rw [mul_zero]
      · show 1 / G.deg j = 1 / G.deg j * 1; rw [mul_one]
    rw [hpull, finSum_ofNat_eq_foldl]
    have hcnt : (List.finRange n).foldl (fun acc i => acc + if G.adj j i = true then 1 else 0) 0 = G.degNat j := by
      unfold degNat
      have hgen : ∀ (l : List (Fin n)) (init : Nat),
          l.foldl (fun acc i => acc + if G.adj j i = true then 1 else 0) init =
          init + l.countP (fun x => G.adj j x) := by
        intro l; induction l with
        | nil => intro init; simp
        | cons x xs ih =>
          intro init; simp only [List.foldl_cons, List.countP_cons]
          rw [ih]; cases G.adj j x <;> simp <;> omega
      simpa using hgen (List.finRange n) 0
    rw [hcnt]
    show (1 * (G.deg j).inv) * G.deg j = 1
    have hdj_ne : G.deg j ≠ 0 := (ofNat_pos hdj).2.symm
    rw [one_mul, inv_mul_cancel hdj_ne]
  rw [hrow, mul_one]

/-- Average degree w.r.t. stationary measure: `d_avg = ∑_{i ∈ V} d_i * π_i`. -/
noncomputable def dAvg : R :=
  finSum (fun i => G.deg i * G.stationary i)

/-- Paper Section I-A identity: `d_avg = (∑_{i ∈ V} d_i^2) / (2 * m)`. -/
theorem dAvg_eq_sum_sq_div_two_m :
    G.dAvg = finSum (fun i => G.deg i * G.deg i) / (2 * G.numEdges) := by
  unfold dAvg stationary
  show finSum (fun i => G.deg i * (G.deg i * (2 * G.numEdges).inv)) =
    finSum (fun i => G.deg i * G.deg i) * (2 * G.numEdges).inv
  rw [mul_comm (finSum _) (2 * G.numEdges).inv, ← finSum_mul_left]
  congr 1; funext i
  rw [← mul_assoc, mul_comm (2 * G.numEdges).inv]

theorem dMin_le_dAvg (hn : 0 < n) (hm : 0 < G.numEdgesNat) : G.dMin hn ≤ G.dAvg := by
  have h1 : G.dMin hn = finSum (fun i => G.dMin hn * G.stationary i) := by
    rw [finSum_mul_left, G.sum_stationary hm, mul_one]
  rw [h1]
  exact finSum_le fun i => mul_le_mul_of_nonneg_right (G.dMin_le_deg hn i) (G.stationary_nonneg i)

theorem dAvg_le_dMax (hm : 0 < G.numEdgesNat) : G.dAvg ≤ G.dMax := by
  have h1 : G.dMax = finSum (fun i => G.dMax * G.stationary i) := by
    rw [finSum_mul_left, G.sum_stationary hm, mul_one]
  rw [h1]
  exact finSum_le fun i => mul_le_mul_of_nonneg_right (G.deg_le_dMax i) (G.stationary_nonneg i)

/-- Total variation distance between two distributions on `Fin n`:
    `d_TV(P, Q) = (1/2) * ∑_i |P i - Q i|` (equivalent to `sup_{A ⊆ V} |P(A) - Q(A)|`). -/
noncomputable def dTV (P Q : Fin n → R) : R :=
  (finSum (fun i => abs (P i - Q i))) / 2

/-- For every subset `A ⊆ Fin n`, `|P(A) - Q(A)| ≤ d_TV(P, Q)` when `∑ P = ∑ Q = 1`. -/
theorem abs_subset_diff_le_dTV {P Q : Fin n → R} (hP : finSum P = 1) (hQ : finSum Q = 1)
    (A : Fin n → Bool) :
    abs (finSum (fun i => if A i then P i else 0) - finSum (fun i => if A i then Q i else 0)) ≤
    dTV P Q := by
  -- Let `S_A = ∑_{i ∈ A} (P i - Q i)` and `S_Ac = ∑_{i ∉ A} (P i - Q i)`.
  -- Since `S_A + S_Ac = ∑ P - ∑ Q = 0`, `|S_A| = |S_Ac|`, so `2 * |S_A| = |S_A| + |S_Ac| ≤ ∑ |P i - Q i|`.
  have hsub : ∀ f g : Fin n → R, finSum f - finSum g = finSum (fun i => f i - g i) := by
    intro f g
    have hneg : -finSum g = finSum (fun i => -g i) := by
      have h1 : (-1 : R) * finSum g = finSum (fun i => (-1 : R) * g i) := (finSum_mul_left (-1) g).symm
      rw [neg_mul, one_mul] at h1
      rw [h1]; congr 1; funext i; rw [neg_mul, one_mul]
    rw [sub_eq_add_neg, hneg, ← finSum_add]; rfl
  rw [hsub]
  let SA := finSum (fun i => (if A i then P i else 0) - (if A i then Q i else 0))
  let SAc := finSum (fun i => (if !A i then P i else 0) - (if !A i then Q i else 0))
  have hsum0 : SA + SAc = 0 := by
    show finSum _ + finSum _ = 0
    rw [← finSum_add]
    have hpt : (fun i => ((if A i then P i else 0) - (if A i then Q i else 0)) +
        ((if !A i then P i else 0) - (if !A i then Q i else 0))) = (fun i => P i - Q i) := by
      funext i; cases A i <;> simp [sub_self, zero_add, add_zero]
    rw [hpt, ← hsub, hP, hQ, sub_self]
  have hneg_eq : SAc = -SA := by
    calc SAc = -SA + (SA + SAc) := by rw [← add_assoc, neg_add_cancel, zero_add]
      _ = -SA := by rw [hsum0, add_zero]
  have habs_eq : abs SA = abs SAc := by rw [hneg_eq, abs_neg]
  have htri : ∀ f : Fin n → R, abs (finSum f) ≤ finSum (fun i => abs (f i)) := by
    intro f; unfold finSum
    refine le_trans (abs_natSum_le n _) (natSum_le n fun i hi => ?_)
    simp [hi, le_refl]
  have hbound : abs SA + abs SAc ≤ finSum (fun i => abs (P i - Q i)) := by
    refine le_trans (add_le_add (htri _) (htri _)) ?_
    rw [← finSum_add]
    apply finSum_le
    intro i; cases A i <;> simp [sub_self, abs_zero, add_zero, zero_add, le_refl]
  rw [← habs_eq] at hbound
  have h2pos : (0 : R) < 2 := ofNat_pos (show 0 < 2 by omega)
  unfold dTV
  rw [le_div_iff h2pos]
  have h2sa : abs SA * 2 = abs SA + abs SA := by
    have h2 : (2 : R) = 1 + 1 := ofNat_add 1 1; rw [h2, left_distrib, mul_one]
  rwa [h2sa]

/-- Effective conductance & escape probability relation (Eq. 1 of the paper):
    `G_ij = d_i * p_ij = d_j * p_ji`, hence `G_ij = (d_i / 2) * p_ij + (d_j / 2) * p_ji`. -/
theorem conductance_avg_identity {Gij pij pji di dj : R}
    (hi : Gij = di * pij) (hj : Gij = dj * pji) :
    Gij = (di / 2) * pij + (dj / 2) * pji := by
  have h1 : (di / 2) * pij = Gij / 2 := by
    rw [hi]; show (di * (2 : R).inv) * pij = (di * pij) * (2 : R).inv
    rw [mul_assoc, mul_comm (2 : R).inv pij, ← mul_assoc]
  have h2 : (dj / 2) * pji = Gij / 2 := by
    rw [hj]; show (dj * (2 : R).inv) * pji = (dj * pji) * (2 : R).inv
    rw [mul_assoc, mul_comm (2 : R).inv pji, ← mul_assoc]
  rw [h1, h2, half_add_half]

/-- For an edge `(i, j) ∈ E` in an unweighted graph, `p_ij ≥ 1 / d_i` (taking the direct edge on step 1)
    implies `G_ij = d_i * p_ij ≥ 1`. -/
theorem conductance_ge_one {Gij pij di : R} (hdi : 0 < di)
    (heq : Gij = di * pij) (hstep1 : 1 / di ≤ pij) : 1 ≤ Gij := by
  rw [heq]
  have h := mul_le_mul_of_nonneg_left hstep1 hdi.1
  have hl : di * (1 / di) = 1 := by
    show di * (1 * di.inv) = 1; rw [one_mul, mul_inv_cancel hdi.2.symm]
  rwa [hl] at h

end FiniteGraph

end EdgeConductance
