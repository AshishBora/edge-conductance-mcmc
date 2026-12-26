/-!
# EdgeConductance.Rat

Self-contained zero-dependency rational numbers `Q` constructed as a quotient of
`(num : Int, den : Nat, den > 0)` by cross-multiplication equivalence.
Provides ordered field operations, `abs`, `pow`, casts from `Nat` and `Int`,
and the Archimedean property.
-/

namespace EdgeConductance

/-- Raw fraction `num / den` with strictly positive denominator. -/
structure PreQ where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace PreQ

def equiv (a b : PreQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem equiv_refl (a : PreQ) : equiv a a := rfl

theorem equiv_symm {a b : PreQ} (h : equiv a b) : equiv b a := h.symm

theorem equiv_trans {a b c : PreQ} (hab : equiv a b) (hbc : equiv b c) : equiv a c := by
  unfold equiv at *
  have hb0 : 0 < b.den := b.den_pos
  have hb : (b.den : Int) ≠ 0 := by omega
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by grind
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by grind
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by grind
  exact Int.eq_of_mul_eq_mul_right hb h1

instance setoid : Setoid PreQ where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

def ofInt (z : Int) : PreQ := ⟨z, 1, by omega⟩

def add (a b : PreQ) : PreQ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : PreQ) : PreQ := ⟨-a.num, a.den, a.den_pos⟩

def mul (a b : PreQ) : PreQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def inv (a : PreQ) : PreQ :=
  if h : a.num = 0 then ofInt 0
  else if 0 < a.num then ⟨(a.den : Int), a.num.natAbs, by omega⟩
  else ⟨-(a.den : Int), a.num.natAbs, by omega⟩

def le (a b : PreQ) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

theorem add_resp {a₁ a₂ b₁ b₂ : PreQ} (ha : equiv a₁ a₂) (hb : equiv b₁ b₂) :
    equiv (add a₁ b₁) (add a₂ b₂) := by
  unfold equiv add at *
  simp only [Int.natCast_mul]
  calc (a₁.num * ↑b₁.den + b₁.num * ↑a₁.den) * (↑a₂.den * ↑b₂.den)
      = (a₁.num * ↑a₂.den) * (↑b₁.den * ↑b₂.den) + (b₁.num * ↑b₂.den) * (↑a₁.den * ↑a₂.den) := by grind
    _ = (a₂.num * ↑a₁.den) * (↑b₁.den * ↑b₂.den) + (b₂.num * ↑b₁.den) * (↑a₁.den * ↑a₂.den) := by rw [ha, hb]
    _ = (a₂.num * ↑b₂.den + b₂.num * ↑a₂.den) * (↑a₁.den * ↑b₁.den) := by grind

theorem neg_resp {a₁ a₂ : PreQ} (ha : equiv a₁ a₂) : equiv (neg a₁) (neg a₂) := by
  unfold equiv neg at *; grind

theorem mul_resp {a₁ a₂ b₁ b₂ : PreQ} (ha : equiv a₁ a₂) (hb : equiv b₁ b₂) :
    equiv (mul a₁ b₁) (mul a₂ b₂) := by
  unfold equiv mul at *
  simp only [Int.natCast_mul]
  calc a₁.num * b₁.num * (↑a₂.den * ↑b₂.den)
      = (a₁.num * ↑a₂.den) * (b₁.num * ↑b₂.den) := by grind
    _ = (a₂.num * ↑a₁.den) * (b₂.num * ↑b₁.den) := by rw [ha, hb]
    _ = a₂.num * b₂.num * (↑a₁.den * ↑b₁.den) := by grind

theorem inv_resp {a₁ a₂ : PreQ} (ha : equiv a₁ a₂) : equiv (inv a₁) (inv a₂) := by
  unfold equiv inv ofInt at *
  have hd1 : (0 : Int) < a₁.den := Int.natCast_pos.mpr a₁.den_pos
  have hd2 : (0 : Int) < a₂.den := Int.natCast_pos.mpr a₂.den_pos
  by_cases h1 : a₁.num = 0
  · have h2 : a₂.num = 0 := by
      have : a₂.num * ↑a₁.den = 0 := by rw [← ha, h1]; simp
      exact (Int.mul_eq_zero.mp this).resolve_right (by omega)
    simp [h1, h2]
  · have h2 : a₂.num ≠ 0 := by
      intro h2
      have : a₁.num * ↑a₂.den = 0 := by rw [ha, h2]; simp
      exact h1 ((Int.mul_eq_zero.mp this).resolve_right (by omega))
    by_cases hp1 : 0 < a₁.num
    · have hp2 : 0 < a₂.num := by
        have hpos : 0 < a₁.num * ↑a₂.den := Int.mul_pos hp1 hd2
        rw [ha] at hpos
        exact Classical.byContradiction fun hle => by
          have : a₂.num ≤ 0 := by omega
          have : a₂.num * ↑a₁.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg this (by omega)
          omega
      simp only [h1, h2, hp1, hp2, ↓reduceDIte, ↓reduceIte]
      have habs1 : (a₁.num.natAbs : Int) = a₁.num := by omega
      have habs2 : (a₂.num.natAbs : Int) = a₂.num := by omega
      rw [habs1, habs2]
      grind
    · have hn1 : a₁.num < 0 := by omega
      have hn2 : a₂.num < 0 := by
        have hneg : a₁.num * ↑a₂.den < 0 := Int.mul_neg_of_neg_of_pos hn1 hd2
        rw [ha] at hneg
        exact Classical.byContradiction fun hge => by
          have : 0 ≤ a₂.num := by omega
          have : 0 ≤ a₂.num * ↑a₁.den := Int.mul_nonneg this (by omega)
          omega
      have hp2 : ¬ (0 < a₂.num) := by omega
      simp only [h1, h2, hp1, hp2, ↓reduceDIte, ↓reduceIte]
      have habs1 : (a₁.num.natAbs : Int) = -a₁.num := by omega
      have habs2 : (a₂.num.natAbs : Int) = -a₂.num := by omega
      rw [habs1, habs2]
      grind

theorem le_resp {a₁ a₂ b₁ b₂ : PreQ} (ha : equiv a₁ a₂) (hb : equiv b₁ b₂) :
    le a₁ b₁ = le a₂ b₂ := by
  apply propext
  unfold equiv le at *
  have ha1 : (0 : Int) < a₁.den := Int.natCast_pos.mpr a₁.den_pos
  have ha2 : (0 : Int) < a₂.den := Int.natCast_pos.mpr a₂.den_pos
  have hb1 : (0 : Int) < b₁.den := Int.natCast_pos.mpr b₁.den_pos
  have hb2 : (0 : Int) < b₂.den := Int.natCast_pos.mpr b₂.den_pos
  constructor <;> intro h
  · have hmul : a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den) ≤ b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den) :=
      Int.mul_le_mul_of_nonneg_right h (Int.mul_nonneg (by omega) (by omega))
    have h1 : a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den) = a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) := by
      calc a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den)
          = (a₁.num * ↑a₂.den) * (↑b₁.den * ↑b₂.den) := by grind
        _ = (a₂.num * ↑a₁.den) * (↑b₁.den * ↑b₂.den) := by rw [ha]
        _ = a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) := by grind
    have h2 : b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den) = b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) := by
      calc b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den)
          = (b₁.num * ↑b₂.den) * (↑a₁.den * ↑a₂.den) := by grind
        _ = (b₂.num * ↑b₁.den) * (↑a₁.den * ↑a₂.den) := by rw [hb]
        _ = b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) := by grind
    rw [h1, h2] at hmul
    exact Int.le_of_mul_le_mul_right hmul (Int.mul_pos ha1 hb1)
  · have hmul : a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) ≤ b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) :=
      Int.mul_le_mul_of_nonneg_right h (Int.mul_nonneg (by omega) (by omega))
    have h1 : a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) = a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den) := by
      calc a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den)
          = (a₂.num * ↑a₁.den) * (↑b₁.den * ↑b₂.den) := by grind
        _ = (a₁.num * ↑a₂.den) * (↑b₁.den * ↑b₂.den) := by rw [← ha]
        _ = a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den) := by grind
    have h2 : b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) = b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den) := by
      calc b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den)
          = (b₂.num * ↑b₁.den) * (↑a₁.den * ↑a₂.den) := by grind
        _ = (b₁.num * ↑b₂.den) * (↑a₁.den * ↑a₂.den) := by rw [← hb]
        _ = b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den) := by grind
    rw [h1, h2] at hmul
    exact Int.le_of_mul_le_mul_right hmul (Int.mul_pos ha2 hb2)

end PreQ

/-- Rational numbers as a quotient of `PreQ`. -/
def Q : Type := Quotient PreQ.setoid

namespace Q

def mk (num : Int) (den : Nat) (h : 0 < den) : Q := Quotient.mk' ⟨num, den, h⟩
def ofInt (z : Int) : Q := Quotient.mk' (PreQ.ofInt z)
def ofNat (n : Nat) : Q := ofInt (n : Int)

instance : OfNat Q n := ⟨ofNat n⟩
instance : Coe Nat Q := ⟨ofNat⟩
instance : Coe Int Q := ⟨ofInt⟩

def add : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk' (PreQ.add a b))
  (fun _ _ _ _ ha hb => Quotient.sound (PreQ.add_resp ha hb))
def neg : Q → Q := Quotient.lift (fun a => Quotient.mk' (PreQ.neg a))
  (fun _ _ ha => Quotient.sound (PreQ.neg_resp ha))
def sub (a b : Q) : Q := add a (neg b)
def mul : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk' (PreQ.mul a b))
  (fun _ _ _ _ ha hb => Quotient.sound (PreQ.mul_resp ha hb))
def inv : Q → Q := Quotient.lift (fun a => Quotient.mk' (PreQ.inv a))
  (fun _ _ ha => Quotient.sound (PreQ.inv_resp ha))
def div (a b : Q) : Q := mul a (inv b)

def le : Q → Q → Prop := Quotient.lift₂ PreQ.le (fun _ _ _ _ ha hb => PreQ.le_resp ha hb)
def lt (a b : Q) : Prop := le a b ∧ a ≠ b

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩
instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩

noncomputable instance : DecidableEq Q := fun a b => Classical.propDecidable (a = b)
noncomputable instance : DecidableRel (· ≤ · : Q → Q → Prop) := fun a b => Classical.propDecidable (a ≤ b)
noncomputable instance : DecidableRel (· < · : Q → Q → Prop) := fun a b => Classical.propDecidable (a < b)

theorem add_comm (a b : Q) : a + b = b + a := by
  refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound ?_)
  show PreQ.equiv (PreQ.add x y) (PreQ.add y x)
  unfold PreQ.equiv PreQ.add; simp only [Int.natCast_mul]; grind

theorem add_assoc (a b c : Q) : (a + b) + c = a + (b + c) := by
  refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
  show PreQ.equiv (PreQ.add (PreQ.add x y) z) (PreQ.add x (PreQ.add y z))
  unfold PreQ.equiv PreQ.add; simp only [Int.natCast_mul]; grind

theorem zero_add (a : Q) : 0 + a = a := by
  refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
  show PreQ.equiv (PreQ.add (PreQ.ofInt 0) x) x
  unfold PreQ.equiv PreQ.add PreQ.ofInt; simp

theorem add_zero (a : Q) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : Q) : a + (-a) = 0 := by
  refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
  show PreQ.equiv (PreQ.add x (PreQ.neg x)) (PreQ.ofInt 0)
  unfold PreQ.equiv PreQ.add PreQ.neg PreQ.ofInt; simp; grind

theorem neg_add_cancel (a : Q) : (-a) + a = 0 := by rw [add_comm, add_neg_cancel]

theorem sub_eq_add_neg (a b : Q) : a - b = a + (-b) := rfl

theorem mul_comm (a b : Q) : a * b = b * a := by
  refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound ?_)
  show PreQ.equiv (PreQ.mul x y) (PreQ.mul y x)
  unfold PreQ.equiv PreQ.mul; simp only [Int.natCast_mul]; grind

theorem mul_assoc (a b c : Q) : (a * b) * c = a * (b * c) := by
  refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
  show PreQ.equiv (PreQ.mul (PreQ.mul x y) z) (PreQ.mul x (PreQ.mul y z))
  unfold PreQ.equiv PreQ.mul; simp only [Int.natCast_mul]; grind

theorem one_mul (a : Q) : 1 * a = a := by
  refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
  show PreQ.equiv (PreQ.mul (PreQ.ofInt 1) x) x
  unfold PreQ.equiv PreQ.mul PreQ.ofInt; simp

theorem mul_one (a : Q) : a * 1 = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : Q) : 0 * a = 0 := by
  refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
  show PreQ.equiv (PreQ.mul (PreQ.ofInt 0) x) (PreQ.ofInt 0)
  unfold PreQ.equiv PreQ.mul PreQ.ofInt; simp

theorem mul_zero (a : Q) : a * 0 = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (a b c : Q) : a * (b + c) = a * b + a * c := by
  refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
  show PreQ.equiv (PreQ.mul x (PreQ.add y z)) (PreQ.add (PreQ.mul x y) (PreQ.mul x z))
  unfold PreQ.equiv PreQ.mul PreQ.add; simp only [Int.natCast_mul]; grind

theorem right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_inv_cancel {a : Q} (ha : a ≠ 0) : a * a.inv = 1 := by
  refine Quotient.inductionOn a (fun x hx => Quotient.sound ?_) ha
  show PreQ.equiv (PreQ.mul x (PreQ.inv x)) (PreQ.ofInt 1)
  have hne : x.num ≠ 0 := by
    intro h0
    apply hx
    apply Quotient.sound
    show PreQ.equiv x (PreQ.ofInt 0)
    unfold PreQ.equiv PreQ.ofInt; simp [h0]
  unfold PreQ.equiv PreQ.mul PreQ.inv PreQ.ofInt
  by_cases hp : 0 < x.num
  · simp only [hne, hp, ↓reduceDIte, ↓reduceIte, Int.natCast_mul]
    have habs : (x.num.natAbs : Int) = x.num := by omega
    rw [habs]; grind
  · simp only [hne, hp, ↓reduceDIte, ↓reduceIte, Int.natCast_mul]
    have habs : (x.num.natAbs : Int) = -x.num := by omega
    rw [habs]; grind

theorem inv_mul_cancel {a : Q} (ha : a ≠ 0) : a.inv * a = 1 := by
  rw [mul_comm, mul_inv_cancel ha]

theorem zero_ne_one : (0 : Q) ≠ 1 := by
  intro h
  have h' : PreQ.equiv (PreQ.ofInt 0) (PreQ.ofInt 1) := Quotient.exact h
  unfold PreQ.equiv PreQ.ofInt at h'
  simp at h'

theorem neg_zero : -(0 : Q) = 0 := by
  have := add_neg_cancel (0 : Q); rwa [zero_add] at this

theorem neg_neg (a : Q) : -(-a) = a := by
  have h : (-(-a)) + (-a) = a + (-a) := by rw [neg_add_cancel, add_neg_cancel]
  calc -(-a) = -(-a) + 0 := (add_zero _).symm
    _ = -(-a) + ((-a) + a) := by rw [neg_add_cancel]
    _ = (-(-a) + (-a)) + a := (add_assoc _ _ _).symm
    _ = (a + (-a)) + a := by rw [h]
    _ = 0 + a := by rw [add_neg_cancel]
    _ = a := zero_add a

theorem neg_mul (a b : Q) : (-a) * b = -(a * b) := by
  have h : (-a) * b + a * b = 0 := by rw [← right_distrib, neg_add_cancel, zero_mul]
  calc (-a) * b = (-a) * b + 0 := (add_zero _).symm
    _ = (-a) * b + (a * b + -(a * b)) := by rw [add_neg_cancel]
    _ = ((-a) * b + a * b) + -(a * b) := (add_assoc _ _ _).symm
    _ = 0 + -(a * b) := by rw [h]
    _ = -(a * b) := zero_add _

theorem mul_neg (a b : Q) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_add (a b : Q) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    calc (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
          rw [add_assoc, ← add_assoc b, add_comm b (-a), add_assoc (-a), ← add_assoc]
      _ = 0 + 0 := by rw [add_neg_cancel, add_neg_cancel]
      _ = 0 := add_zero 0
  calc -(a + b) = -(a + b) + 0 := (add_zero _).symm
    _ = -(a + b) + ((a + b) + (-a + -b)) := by rw [h]
    _ = (-(a + b) + (a + b)) + (-a + -b) := (add_assoc _ _ _).symm
    _ = 0 + (-a + -b) := by rw [neg_add_cancel]
    _ = -a + -b := zero_add _

theorem le_refl (a : Q) : a ≤ a := by
  refine Quotient.inductionOn a (fun x => ?_)
  show PreQ.le x x; unfold PreQ.le; exact Int.le_refl _

theorem le_trans {a b c : Q} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  refine Quotient.inductionOn₃ a b c (fun x y z h1 h2 => ?_) hab hbc
  have h1' : PreQ.le x y := h1
  have h2' : PreQ.le y z := h2
  show PreQ.le x z
  unfold PreQ.le at *
  have hx : (0 : Int) < x.den := Int.natCast_pos.mpr x.den_pos
  have hy : (0 : Int) < y.den := Int.natCast_pos.mpr y.den_pos
  have hz : (0 : Int) < z.den := Int.natCast_pos.mpr z.den_pos
  have m1 : x.num * ↑y.den * ↑z.den ≤ y.num * ↑x.den * ↑z.den :=
    Int.mul_le_mul_of_nonneg_right h1' (by omega)
  have m2 : y.num * ↑z.den * ↑x.den ≤ z.num * ↑y.den * ↑x.den :=
    Int.mul_le_mul_of_nonneg_right h2' (by omega)
  have m3 : x.num * ↑z.den * ↑y.den ≤ z.num * ↑x.den * ↑y.den := by
    have e1 : x.num * ↑z.den * ↑y.den = x.num * ↑y.den * ↑z.den := by grind
    have e2 : y.num * ↑x.den * ↑z.den = y.num * ↑z.den * ↑x.den := by grind
    have e3 : z.num * ↑y.den * ↑x.den = z.num * ↑x.den * ↑y.den := by grind
    omega
  exact Int.le_of_mul_le_mul_right m3 hy

theorem le_antisymm {a b : Q} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  refine Quotient.inductionOn₂ a b (fun x y h1 h2 => Quotient.sound ?_) hab hba
  have h1' : PreQ.le x y := h1
  have h2' : PreQ.le y x := h2
  show PreQ.equiv x y
  unfold PreQ.equiv PreQ.le at *
  omega

theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  refine Quotient.inductionOn₂ a b (fun x y => ?_)
  show PreQ.le x y ∨ PreQ.le y x
  unfold PreQ.le; omega

theorem add_le_add_left {a b : Q} (h : a ≤ b) (c : Q) : c + a ≤ c + b := by
  refine Quotient.inductionOn₃ a b c (fun x y z hxy => ?_) h
  have hxy' : PreQ.le x y := hxy
  show PreQ.le (PreQ.add z x) (PreQ.add z y)
  unfold PreQ.le PreQ.add at *
  simp only [Int.natCast_mul]
  have hz : (0 : Int) ≤ ↑z.den * ↑z.den := Int.mul_nonneg (by omega) (by omega)
  have hm := Int.mul_le_mul_of_nonneg_right hxy' hz
  have e1 : (z.num * ↑x.den + x.num * ↑z.den) * (↑z.den * ↑y.den) =
      z.num * ↑x.den * ↑y.den * ↑z.den + x.num * ↑y.den * (↑z.den * ↑z.den) := by grind
  have e2 : (z.num * ↑y.den + y.num * ↑z.den) * (↑z.den * ↑x.den) =
      z.num * ↑x.den * ↑y.den * ↑z.den + y.num * ↑x.den * (↑z.den * ↑z.den) := by grind
  omega

theorem add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]; exact add_le_add_left h c

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  refine Quotient.inductionOn₂ a b (fun x y hx hy => ?_) ha hb
  have hx' : PreQ.le (PreQ.ofInt 0) x := hx
  have hy' : PreQ.le (PreQ.ofInt 0) y := hy
  show PreQ.le (PreQ.ofInt 0) (PreQ.mul x y)
  unfold PreQ.le PreQ.ofInt PreQ.mul at *
  simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at hx' hy' ⊢
  exact Int.mul_nonneg hx' hy'

theorem mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have hsub : 0 ≤ b - a := by
    have := add_le_add_right h (-a)
    rwa [add_neg_cancel] at this
  have hmul : 0 ≤ c * (b - a) := mul_nonneg hc hsub
  have heq : c * (b - a) = c * b - c * a := by
    rw [sub_eq_add_neg, left_distrib, mul_neg, sub_eq_add_neg]
  rw [heq] at hmul
  have := add_le_add_right hmul (c * a)
  rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at this
  exact this

theorem mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem lt_iff_le_not_le {a b : Q} : a < b ↔ a ≤ b ∧ ¬ b ≤ a := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h3 => h2 (le_antisymm h1 h3)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun heq => h2 (heq ▸ le_refl a)⟩

theorem not_le {a b : Q} : ¬ a ≤ b ↔ b < a := by
  rw [lt_iff_le_not_le]
  constructor
  · intro h; exact ⟨(le_total a b).resolve_left h, h⟩
  · exact fun ⟨_, h⟩ => h

theorem lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c := by
  rw [lt_iff_le_not_le] at *
  exact ⟨le_trans h1.1 h2.1, fun hca => h1.2 (le_trans h2.1 hca)⟩

theorem lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [lt_iff_le_not_le] at *
  exact ⟨le_trans h1 h2.1, fun hca => h2.2 (le_trans hca h1)⟩

theorem lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [lt_iff_le_not_le] at *
  exact ⟨le_trans h1.1 h2, fun hca => h1.2 (le_trans h2 hca)⟩

theorem add_lt_add_left {a b : Q} (h : a < b) (c : Q) : c + a < c + b := by
  refine ⟨add_le_add_left h.1 c, fun heq => h.2 ?_⟩
  have := congrArg ((-c) + ·) heq
  simp only at this
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at this
  exact this

theorem add_lt_add_right {a b : Q} (h : a < b) (c : Q) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]; exact add_lt_add_left h c

theorem mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨mul_nonneg ha.1 hb.1, fun heq => ?_⟩
  have h1 : a * b = 0 := heq.symm
  have h2 : a.inv * (a * b) = 0 := by rw [h1, mul_zero]
  rw [← mul_assoc, inv_mul_cancel ha.2.symm, one_mul] at h2
  exact hb.2 h2.symm

theorem zero_lt_one : (0 : Q) < 1 := by
  refine ⟨?_, zero_ne_one⟩
  show PreQ.le (PreQ.ofInt 0) (PreQ.ofInt 1)
  unfold PreQ.le PreQ.ofInt; simp

theorem inv_pos {a : Q} (ha : 0 < a) : 0 < a.inv := by
  rcases le_total 0 a.inv with h | h
  · refine ⟨h, fun h0 => ?_⟩
    have := mul_inv_cancel ha.2.symm
    rw [← h0, mul_zero] at this
    exact zero_ne_one this
  · have hmul : a * a.inv ≤ a * 0 := mul_le_mul_of_nonneg_left h ha.1
    rw [mul_inv_cancel ha.2.symm, mul_zero] at hmul
    exact absurd hmul (lt_iff_le_not_le.mp zero_lt_one).2

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  apply Quotient.sound
  show PreQ.equiv (PreQ.ofInt ↑(m + n)) (PreQ.add (PreQ.ofInt ↑m) (PreQ.ofInt ↑n))
  unfold PreQ.equiv PreQ.ofInt PreQ.add; simp

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  apply Quotient.sound
  show PreQ.equiv (PreQ.ofInt ↑(m * n)) (PreQ.mul (PreQ.ofInt ↑m) (PreQ.ofInt ↑n))
  unfold PreQ.equiv PreQ.ofInt PreQ.mul; simp

theorem ofNat_le {m n : Nat} : ofNat m ≤ ofNat n ↔ m ≤ n := by
  show PreQ.le (PreQ.ofInt ↑m) (PreQ.ofInt ↑n) ↔ m ≤ n
  unfold PreQ.le PreQ.ofInt; simp

theorem ofNat_pos {n : Nat} (h : 0 < n) : (0 : Q) < ofNat n := by
  refine ⟨ofNat_le.mpr (Nat.zero_le n), fun heq => ?_⟩
  have h' : PreQ.equiv (PreQ.ofInt 0) (PreQ.ofInt ↑n) := Quotient.exact heq
  unfold PreQ.equiv PreQ.ofInt at h'
  simp at h'
  omega

theorem neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_right (add_le_add_left h (-b)) (-a)
  rw [neg_add_cancel, zero_add] at h1
  have h2 : -b + a + -a = -b := by rw [add_assoc, add_neg_cancel, add_zero]
  rw [h2] at h1
  exact h1

noncomputable def abs (a : Q) : Q := if 0 ≤ a then a else -a

theorem abs_nonneg (a : Q) : 0 ≤ abs a := by
  unfold abs; split
  · assumption
  · rename_i h
    have hlt := not_le.mp h
    have := neg_le_neg hlt.1
    rwa [neg_zero] at this

theorem abs_neg (a : Q) : abs (-a) = abs a := by
  unfold abs
  by_cases h1 : 0 ≤ -a <;> by_cases h2 : 0 ≤ a
  · simp only [h1, h2, ↓reduceIte]
    have h3 : a ≤ 0 := by have := neg_le_neg h1; rwa [neg_neg, neg_zero] at this
    have ha : a = 0 := le_antisymm h3 h2
    rw [ha, neg_zero]
  · simp [h1, h2]
  · simp [h1, h2, neg_neg]
  · exfalso
    have h3 := not_le.mp h2
    have h4 : 0 ≤ -a := by have := neg_le_neg h3.1; rwa [neg_zero] at this
    exact h1 h4

theorem le_abs_self (a : Q) : a ≤ abs a := by
  unfold abs; split
  · exact le_refl a
  · rename_i h
    have hlt := not_le.mp h
    exact le_trans hlt.1 (by have := neg_le_neg hlt.1; rwa [neg_zero] at this)

theorem neg_le_abs_self (a : Q) : -a ≤ abs a := by
  rw [← abs_neg]; exact le_abs_self (-a)

theorem abs_le {a b : Q} : abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_abs_self a) h⟩
    have := neg_le_neg (le_trans (neg_le_abs_self a) h)
    rwa [neg_neg] at this
  · rintro ⟨h1, h2⟩
    unfold abs; split
    · exact h2
    · have := neg_le_neg h1; rwa [neg_neg] at this

theorem abs_add (a b : Q) : abs (a + b) ≤ abs a + abs b := by
  rw [abs_le]
  constructor
  · rw [neg_add]
    have h1 : -abs a ≤ a := by have := neg_le_neg (neg_le_abs_self a); rwa [neg_neg] at this
    have h2 : -abs b ≤ b := by have := neg_le_neg (neg_le_abs_self b); rwa [neg_neg] at this
    exact add_le_add h1 h2
  · exact add_le_add (le_abs_self a) (le_abs_self b)

theorem abs_sub_comm (a b : Q) : abs (a - b) = abs (b - a) := by
  have : a - b = -(b - a) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
  rw [this, abs_neg]

theorem abs_mul (a b : Q) : abs (a * b) = abs a * abs b := by
  unfold abs
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · simp [ha, hb, mul_nonneg ha hb]
  · have hbn : 0 ≤ -b := by have := neg_le_neg (not_le.mp hb).1; rwa [neg_zero] at this
    have hab : a * b ≤ 0 := by
      have := mul_nonneg ha hbn; rw [mul_neg] at this
      have := neg_le_neg this; rwa [neg_neg, neg_zero] at this
    simp only [ha, hb, ↓reduceIte]
    split
    · rename_i h
      have hz : a * b = 0 := le_antisymm hab h
      rw [hz, mul_neg, hz, neg_zero]
    · rw [mul_neg]
  · have han : 0 ≤ -a := by have := neg_le_neg (not_le.mp ha).1; rwa [neg_zero] at this
    have hab : a * b ≤ 0 := by
      have := mul_nonneg han hb; rw [neg_mul] at this
      have := neg_le_neg this; rwa [neg_neg, neg_zero] at this
    simp only [ha, hb, ↓reduceIte]
    split
    · rename_i h
      have hz : a * b = 0 := le_antisymm hab h
      rw [hz, neg_mul, hz, neg_zero]
    · rw [neg_mul]
  · have han : 0 ≤ -a := by have := neg_le_neg (not_le.mp ha).1; rwa [neg_zero] at this
    have hbn : 0 ≤ -b := by have := neg_le_neg (not_le.mp hb).1; rwa [neg_zero] at this
    have hab : 0 ≤ a * b := by
      have := mul_nonneg han hbn
      rwa [neg_mul, mul_neg, neg_neg] at this
    simp only [ha, hb, hab, ↓reduceIte]
    rw [neg_mul, mul_neg, neg_neg]

theorem abs_zero : abs 0 = 0 := by
  unfold abs; simp [le_refl]

theorem abs_eq_zero {a : Q} : abs a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h1 : abs a ≤ 0 := by rw [h]; exact le_refl 0
    have h2 := abs_le.mp h1
    rw [neg_zero] at h2
    exact le_antisymm h2.2 h2.1
  · intro h; rw [h, abs_zero]

theorem exists_nat_gt (a : Q) : ∃ n : Nat, a < ofNat n := by
  refine Quotient.inductionOn a (fun x => ?_)
  refine ⟨x.num.natAbs + 1, ?_⟩
  rw [lt_iff_le_not_le]
  show PreQ.le x (PreQ.ofInt ↑(x.num.natAbs + 1)) ∧ ¬ PreQ.le (PreQ.ofInt ↑(x.num.natAbs + 1)) x
  unfold PreQ.le PreQ.ofInt
  simp only [Int.mul_one, Int.natCast_add, Int.natCast_one]
  have hd0 : 0 < x.den := x.den_pos
  have hd : (1 : Int) ≤ (x.den : Int) := by omega
  have h1 : x.num ≤ (x.num.natAbs : Int) := by omega
  have h2 : (x.num.natAbs : Int) + 1 ≤ ((x.num.natAbs : Int) + 1) * ↑x.den := by
    have := Int.mul_le_mul_of_nonneg_left hd (show (0 : Int) ≤ (x.num.natAbs : Int) + 1 by omega)
    omega
  constructor <;> omega

theorem exists_inv_nat_lt {ε : Q} (hε : 0 < ε) : ∃ N : Nat, 0 < N ∧ (ofNat N).inv < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt ε.inv
  have hpos : 0 < N := Classical.byContradiction fun h0 => by
    have hN0 : N = 0 := by omega
    rw [hN0] at hN
    exact (lt_iff_le_not_le.mp (lt_trans (inv_pos hε) hN)).2 (le_refl 0)
  refine ⟨N, hpos, ?_⟩
  have hNpos : (0 : Q) < ofNat N := ofNat_pos hpos
  have h1 : ε.inv * (ε * (ofNat N).inv) < ofNat N * (ε * (ofNat N).inv) := by
    have hdiff : 0 < ofNat N - ε.inv := by
      have := add_lt_add_right hN (-ε.inv)
      rwa [add_neg_cancel] at this
    have hprod := mul_pos hdiff (mul_pos hε (inv_pos hNpos))
    have hsub : (ofNat N - ε.inv) * (ε * (ofNat N).inv) =
        ofNat N * (ε * (ofNat N).inv) - ε.inv * (ε * (ofNat N).inv) := by
      rw [sub_eq_add_neg, right_distrib, neg_mul, sub_eq_add_neg]
    rw [hsub] at hprod
    have := add_lt_add_right hprod (ε.inv * (ε * (ofNat N).inv))
    rwa [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at this
  have hl : ε.inv * (ε * (ofNat N).inv) = (ofNat N).inv := by
    rw [← mul_assoc, inv_mul_cancel hε.2.symm, one_mul]
  have hr : ofNat N * (ε * (ofNat N).inv) = ε := by
    rw [mul_comm ε, ← mul_assoc, mul_inv_cancel hNpos.2.symm, one_mul]
  rwa [hl, hr] at h1

def pow (a : Q) : Nat → Q
  | 0 => 1
  | n + 1 => pow a n * a

instance : HPow Q Nat Q := ⟨pow⟩

theorem pow_zero (a : Q) : a ^ (0 : Nat) = 1 := rfl
theorem pow_succ (a : Q) (n : Nat) : a ^ (n + 1) = a ^ n * a := rfl

theorem pow_nonneg {a : Q} (ha : 0 ≤ a) (n : Nat) : 0 ≤ a ^ n := by
  induction n with
  | zero => exact zero_lt_one.1
  | succ n ih => exact mul_nonneg ih ha

theorem abs_pow (a : Q) (n : Nat) : abs (a ^ n) = (abs a) ^ n := by
  induction n with
  | zero =>
    show abs 1 = 1
    unfold abs
    exact if_pos zero_lt_one.1
  | succ n ih => rw [pow_succ, pow_succ, abs_mul, ih]

end Q

end EdgeConductance
