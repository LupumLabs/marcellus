import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModeChord

/-! # Rationalizing the entire slope line

The map x ↦ (x² - 1)/(2x) identifies the strictly positive reals, in
order, with all real slopes. The inverse radius factors in the supporting
functions therefore have denominators made out of 1+x². This chart works
independently at both slopes and at both contacts.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModePositiveLine

open Angular ModeChord

set_option autoImplicit false
noncomputable section

def D (x : ℝ) := 1 + x ^ 2
def t (x : ℝ) := (x ^ 2 - 1) / (2 * x)

variable {x y : ℝ}

theorem pos (x : ℝ) : 0 < D x := by unfold D; positivity

theorem radius (hx : 0 < x) : R (t x) = D x / (2 * x) := by
  apply (sq_eq_sq₀ (radius_pos' _).le (div_pos (pos x) (by positivity)).le).mp
  rw [square]
  unfold D t
  field_simp
  ring

theorem difference (hx : 0 < x) (hy : 0 < y) :
    t x - t y = (x - y) * (1 + x * y) / (2 * x * y) := by
  unfold t
  field_simp
  ring

theorem less (hx : 0 < x) (hy : 0 < y) : t x < t y ↔ x < y := by
  rw [← sub_pos, difference hy hx, div_pos_iff_of_pos_right (by positivity),
    mul_pos_iff_of_pos_right (by positivity), sub_pos]

theorem ne (hx : 0 < x) (hy : 0 < y) : t x ≠ t y ↔ x ≠ y := by
  rw [ne_iff_lt_or_gt, ne_iff_lt_or_gt, less hx hy, less hy hx]

theorem onto (p : ℝ) : ∃ x : ℝ, 0 < x ∧ t x = p := by
  have a := square p
  have b := radius_pos' p
  have c : 0 < R p + p := by nlinarith
  refine ⟨_,c,?_⟩
  rw [t, div_eq_iff (by positivity)]
  nlinarith

def numerator (a b c x : ℝ) :=
  x ^ 3 * (a * (x ^ 2 - 1) ^ 2 + 4 * b * x * (x ^ 2 - 1) + 4 * c * x ^ 2)

def gradient (W : Weights) (x : ℝ) :=
  x ^ 2 * (W.m * (x ^ 2 - 1) + 2 * W.n * x)

theorem block (hx : 0 < x) (a b c : ℝ) :
    blockValue a b c (t x) = 8 * numerator a b c x / D x ^ 5 := by
  rw [blockValue,radius hx]
  have := pos x
  unfold numerator t
  field_simp
  ring

theorem force_eq (hx : 0 < x) (W : Weights) :
    force W (t x) = 8 * gradient W x / D x ^ 3 := by
  rw [force,radius hx]
  have := pos x
  unfold gradient t
  field_simp
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.ModePositiveLine
