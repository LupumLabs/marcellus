import Max.Hypotheses.Electrostatics.BalancedBoxes

/-! # Rational ellipsoids in balanced coordinates

The upper triangular change of variables has unit diagonal. Positive
weights give the diagonal factor in an LDL decomposition. Interval
arithmetic bounds each square after the change of variables.
-/

namespace Max.Hypotheses.Electrostatics.Balanced.Ellipsoid

set_option autoImplicit false

structure Form where
  a : ℚ
  b : ℚ
  c : ℚ
  u : ℚ
  v : ℚ
  w : ℚ
  x : ℚ
  y : ℚ
  z : ℚ
  deriving Repr

def Form.positive (f : Form) : Bool := decide (0 < f.x ∧ 0 < f.y ∧ 0 < f.z)

noncomputable def Form.Q (f : Form) (p : (ℝ × ℝ) × ℝ) : ℝ :=
  let da := p.1.1 - f.a
  let db := p.1.2 - f.b
  let dc := p.2 - f.c
  f.x * (da + f.u * db + f.v * dc) ^ 2 +
    f.y * (db + f.w * dc) ^ 2 + f.z * dc ^ 2

theorem Form.continuous (f : Form) : Continuous f.Q := by
  unfold Q
  fun_prop

structure Span where
  lo : ℚ
  hi : ℚ
  deriving Repr

structure Rect where
  a : Span
  b : Span
  wa : ℚ
  wb : ℚ
  deriving Repr

namespace Span

def Covers (s : Span) (x : ℝ) : Prop := (s.lo : ℝ) ≤ x ∧ x ≤ s.hi

def point (x : ℚ) : Span := ⟨x, x⟩
def mid (s : Span) : ℚ := (s.lo + s.hi) / 2
def radius (s : Span) : ℚ := (s.hi - s.lo) / 2
def magnitude (s : Span) : ℚ := max (-s.lo) s.hi
def add (s t : Span) : Span := ⟨s.lo + t.lo, s.hi + t.hi⟩
def offset (s : Span) (d : ℚ) : Span := ⟨s.lo - d, s.hi - d⟩

def scale (s : Span) (d : ℚ) : Span :=
  ⟨min (d * s.lo) (d * s.hi), max (d * s.lo) (d * s.hi)⟩

def square (s : Span) : Span :=
  ⟨(max 0 (max s.lo (-s.hi))) ^ 2, s.magnitude ^ 2⟩

variable {s t : Span} {x y : ℝ}

theorem covers_point (x : ℚ) : (point x).Covers x := ⟨le_rfl, le_rfl⟩

theorem Covers.mid (h : s.Covers x) : s.Covers s.mid := by
  simp only [Covers, Span.mid, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
  constructor <;> linarith [h.1, h.2]

theorem Covers.radius (h : s.Covers x) : dist x (s.mid : ℝ) ≤ s.radius := by
  simp only [Real.dist_eq, abs_le, Span.mid, Span.radius, Rat.cast_div, Rat.cast_add,
    Rat.cast_sub, Rat.cast_ofNat]
  constructor <;> linarith [h.1, h.2]

theorem Covers.abs (h : s.Covers x) : |x| ≤ s.magnitude := by
  rw [magnitude, Rat.cast_max, Rat.cast_neg]
  exact abs_le.mpr ⟨neg_le.mp (le_max_of_le_left (neg_le_neg h.1)), le_max_of_le_right h.2⟩

theorem Covers.add (h : s.Covers x) (k : t.Covers y) : (s.add t).Covers (x + y) := by
  simp only [Covers, Span.add, Rat.cast_add]
  exact ⟨add_le_add h.1 k.1, add_le_add h.2 k.2⟩

theorem Covers.offset (h : s.Covers x) (d : ℚ) : (s.offset d).Covers (x - d) := by
  simp only [Covers, Span.offset, Rat.cast_sub]
  exact ⟨sub_le_sub h.1 le_rfl, sub_le_sub h.2 le_rfl⟩

theorem Covers.scale (h : s.Covers x) (d : ℚ) : (s.scale d).Covers (d * x) := by
  simp only [Covers, Span.scale, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  rcases le_total 0 (d : ℝ) with hd | hd
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left h.1 hd),
      le_max_of_le_right (mul_le_mul_of_nonneg_left h.2 hd)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left h.2 hd),
      le_max_of_le_left (mul_le_mul_of_nonpos_left h.1 hd)⟩

theorem Covers.square (h : s.Covers x) : s.square.Covers (x ^ 2) := by
  simp only [Covers, Span.square, Rat.cast_pow, Rat.cast_max, Rat.cast_zero, Rat.cast_neg]
  rw [← sq_abs x]
  exact ⟨pow_le_pow_left₀ (le_max_left _ _)
    (max_le (abs_nonneg x) (max_le (h.1.trans (le_abs_self x))
      ((neg_le_neg h.2).trans (neg_le_abs x)))) 2,
    pow_le_pow_left₀ (abs_nonneg x) h.abs 2⟩

end Span

def Form.range (f : Form) (a b c : Span) : Span :=
  let da := a.offset f.a
  let db := b.offset f.b
  let dc := c.offset f.c
  let r := ((da.add (db.scale f.u)).add (dc.scale f.v)).square.scale f.x
  let s := (db.add (dc.scale f.w)).square.scale f.y
  (r.add s).add (dc.square.scale f.z)

theorem Form.range_covers (f : Form) {a b c : Span} {x y z : ℝ}
    (ha : a.Covers x) (hb : b.Covers y) (hc : c.Covers z) :
    (f.range a b c).Covers (f.Q ((x, y), z)) := by
  have da := ha.offset f.a
  have db := hb.offset f.b
  have dc := hc.offset f.c
  exact ((((da.add (db.scale f.u)).add (dc.scale f.v)).square.scale f.x).add
    ((db.add (dc.scale f.w)).square.scale f.y)).add (dc.square.scale f.z)

end Max.Hypotheses.Electrostatics.Balanced.Ellipsoid
