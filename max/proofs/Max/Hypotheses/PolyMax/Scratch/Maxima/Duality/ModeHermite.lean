import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeContact

/-! # Two scalar equations for the values of the first block

For a quadratic polynomial the average of its endpoint derivatives
is its secant slope. Applying this identity to both univariate blocks
at the two prescribed contacts gives a two-by-two system. Its entries
depend on the four slopes alone. Both right sides are linear in the
two gradient coefficients. The system still holds at a singular pair.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeHermite

open Angular ModeChord ModeContact

set_option autoImplicit false
noncomputable section

def entry (p r : ℝ) := 2 * scale p + (r - p) * drift p

def rhs (m n p q r s : ℝ) :=
  (p - r) * (scale p * load m n p q + scale r * load m n r s)

def rhs₂ (m n p q r s : ℝ) :=
  -rhs m n q p s r - entry q s * cost m n p q + entry s q * cost m n r s

def det (p q r s : ℝ) := entry r p * entry q s - entry p r * entry s q

def first (m n p q r s : ℝ) :=
  (entry r p * rhs₂ m n p q r s - entry s q * rhs m n p q r s) / det p q r s

def last (m n p q r s : ℝ) :=
  (entry p r * rhs₂ m n p q r s - entry q s * rhs m n p q r s) / det p q r s

variable {m n p q r s a b c x y : ℝ} {W : Weights}

theorem factor (p r : ℝ) :
    entry p r = R p ^ 3 * (2 - 3 * p ^ 2 + 5 * p * r) := by
  unfold entry scale drift
  linear_combination 2 * R p ^ 3 * square p

theorem trapezoid (a b c p r : ℝ) :
    (r - p) * (dquad a b p + dquad a b r) = 2 * (quad a b c r - quad a b c p) := by
  unfold quad dquad
  ring

theorem single (ha : dquad a b p =
      drift p * blockValue a b c p + scale p * load m n p q)
    (hb : dquad a b r = drift r * blockValue a b c r + scale r * load m n r s) :
    entry p r * blockValue a b c p - entry r p * blockValue a b c r = rhs m n p q r s := by
  have h := trapezoid a b c p r
  rw [ha, hb, ← scaled, ← scaled] at h
  unfold entry rhs
  linear_combination h

/-- A scalar system valid with or without a nonzero determinant. -/
structure Values (m n p q r s x y : ℝ) : Prop where
  first : entry p r * x - entry r p * y = rhs m n p q r s
  second : entry q s * x - entry s q * y = rhs₂ m n p q r s

theorem values (h : Touch W p q) (g : Touch W r s) :
    Values W.m W.n p q r s (left W p) (left W r) := by
  refine ⟨single h.first g.first,?_⟩
  have k : entry q s * right W q - entry s q * right W s = rhs W.m W.n q p s r :=
    single h.second g.second
  unfold rhs₂
  linear_combination entry q s * h.value - entry s q * g.value - k

theorem solve (h : Values m n p q r s x y) (nz : det p q r s ≠ 0) :
    x = first m n p q r s ∧ y = last m n p q r s := by
  rw [first,last,eq_div_iff nz,eq_div_iff nz,det]
  constructor
  · linear_combination entry r p * h.second - entry s q * h.first
  linear_combination entry p r * h.second - entry q s * h.first

/-- At zero determinant both Cramer numerators have to vanish independently. -/
theorem compatibility (h : Values m n p q r s x y) (hz : det p q r s = 0) :
    entry r p * rhs₂ m n p q r s = entry s q * rhs m n p q r s ∧
    entry p r * rhs₂ m n p q r s = entry q s * rhs m n p q r s := by
  unfold det at hz
  constructor
  · linear_combination x * hz - entry r p * h.second + entry s q * h.first
  linear_combination y * hz - entry p r * h.second + entry q s * h.first

/-- Holding the final three slopes fixed, the singularity is detected
by a polynomial in the first slope after squaring. -/
theorem necessary (h : det p q r s = 0) :
    (R r ^ 3 * (2 - 3 * r ^ 2 + 5 * r * p) * entry q s) ^ 2 =
    (p ^ 2 + 1) ^ 3 * ((2 - 3 * p ^ 2 + 5 * p * r) * entry s q) ^ 2 := by
  rw [det, sub_eq_zero, factor r p, factor p r] at h
  rw [h, mul_assoc, mul_pow, ← square p, ← pow_mul, ← pow_mul]

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeHermite
