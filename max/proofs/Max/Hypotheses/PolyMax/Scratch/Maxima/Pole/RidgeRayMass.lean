import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayDualAtom

/-! # A comparison using only vertical curvatures and masses

When the gradient coefficient in the first comparison is nonpositive,
remove the gradients and increase the lower mass and Hessian coefficients
together. On the marked boundary the new support differs by a positive
scale and a constant. The new comparison covers every source whose lower
absolute vertical displacement is at least r times its upper absolute
vertical displacement, where r is the height ratio. Every source on the
bisector contributes positively regardless of its height.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayMass

open RidgeRayDualAtom RidgeRayDualPoly RidgeRayDualMark

set_option autoImplicit false
noncomputable section

variable {r T t x y R S : ℝ}

/-- The coefficient of the lower Hessian. -/
def c (r T : ℝ) := (1 - r ^ 2) * D T / (15 * r ^ 2 * T ^ 4)

/-- The marked boundary support function. -/
def wall (r T t : ℝ) := (1 - r ^ 2) * (t ^ 2 * f t) - 3 * c r T * r ^ 2 * t ^ 5

/-- A physical comparison of the two vertical Hessians and two masses. -/
def jet (r T x y R S : ℝ) :=
  c r T * curvature x R + (c r T - 1) * (1 / R ^ 3) +
  wall r T T / 3 * curvature y S + (1 + wall r T T / 3) * (1 / S ^ 3)

private theorem dp (hT : 0 < T) : 0 < D T := by
  apply add_pos_of_pos_of_nonneg (by positivity : 0 < 3 * T ^ 2)
  rw [df, sub_nonneg, div_le_one (by positivity)]
  nlinarith

theorem one (hr : 0 < r) (hT : 0 < T) (sg : scale r T ≤ 0) : 1 ≤ c r T := by
  have hd := dp hT
  rw [scale, div_nonpos_iff] at sg
  obtain h | h := sg
  · exact (not_le.mpr (by positivity : 0 < r + r ^ 2) h.2).elim
  rw [c, le_div_iff₀ (by positivity),one_mul]
  exact (div_le_iff₀ hd).mp (sub_nonpos.mp h.1)

private theorem linked (hr : 0 < r) (hT : 0 < T) (t : ℝ) :
    wall r T t = c r T * (value (scale r T) t (r * t) - 3 + 3 * scale r T) := by
  have hd := dp hT
  unfold wall value c scale
  field_simp
  ring

theorem support (hr : 0 < r) (hT : 0 < T) (sg : scale r T ≤ 0) (ht : 0 ≤ t) :
    wall r T t ≤ wall r T T := by
  have hc : 0 ≤ c r T := zero_le_one.trans (one hr hT sg)
  rw [linked hr hT t,linked hr hT T]
  apply mul_le_mul_of_nonneg_left _ hc
  exact add_le_add_left (sub_le_sub (marked hr hT ht) le_rfl) _

theorem signs (hr : 0 < r) (hT : 0 < T) (sg : scale r T ≤ 0) :
    1 ≤ c r T ∧ 0 ≤ wall r T T := by
  have h0 := support hr hT sg le_rfl
  rw [show wall r T 0 = 0 by simp [wall]] at h0
  exact ⟨one hr hT sg,h0⟩

private theorem expand {A B : ℝ} (x y : ℝ) (hR : 0 < R) (hS : 0 < S) :
    (A * curvature x R + (A - 1) * (1 / R ^ 3) + B / 3 * curvature y S +
      (1 + B / 3) * (1 / S ^ 3)) * S ^ 5 =
    3 * A * x ^ 2 * (S / R) ^ 5 + B * y ^ 2 - S ^ 2 * ((S / R) ^ 3 - 1) := by
  unfold curvature
  field_simp
  ring

private theorem diff_eq (hR : 0 < R) (hS : 0 < S)
    (diff : S ^ 2 - R ^ 2 = y ^ 2 - x ^ 2) :
    S ^ 2 * ((S / R) ^ 3 - 1) = (y ^ 2 - x ^ 2) * (S / R) ^ 2 * f (S / R) := by
  rw [← diff,f]
  field_simp
  ring

theorem identity (r T : ℝ) (hR : 0 < R) (hS : 0 < S)
    (diff : S ^ 2 - R ^ 2 = y ^ 2 - x ^ 2) :
    jet r T x y R S * S ^ 5 =
      (wall r T T - wall r T (S / R)) * y ^ 2 +
      (3 * c r T * (S / R) ^ 5 + (S / R) ^ 2 * f (S / R)) *
        (x ^ 2 - (r * y) ^ 2) := by
  rw [jet,expand x y hR hS,diff_eq hR hS diff]
  unfold wall
  ring

theorem zero (hR : 0 < R) (hS : 0 < S) (eq : x = r * y)
    (diff : S ^ 2 - R ^ 2 = y ^ 2 - x ^ 2) : jet r (S / R) x y R S = 0 := by
  apply (mul_eq_zero.mp (show jet r (S / R) x y R S * S ^ 5 = 0 by
    rw [identity r _ hR hS diff,eq,sub_self,sub_self,mul_zero,zero_mul,add_zero])).resolve_right
  exact pow_ne_zero _ hS.ne'

/-- Uniform positivity outside the interval cut out by the displacement ratio. -/
theorem far (hr : 0 < r) (hT : 0 < T) (sg : scale r T ≤ 0) (hR : 0 < R)
    (hS : 0 < S) (le : (r * y) ^ 2 ≤ x ^ 2)
    (diff : S ^ 2 - R ^ 2 = y ^ 2 - x ^ 2) : 0 ≤ jet r T x y R S := by
  have hc : 0 < c r T := zero_lt_one.trans_le (one hr hT sg)
  have hf : 0 < f (S / R) := by unfold f; positivity
  apply nonneg_of_mul_nonneg_left _ (pow_pos hS 5)
  rw [identity r T hR hS diff]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr (support hr hT sg (by positivity))) (sq_nonneg _))
    (mul_nonneg (by positivity) (sub_nonneg.mpr le))

/-- Any site close enough to the bisector passes both vertical Hessian tests. -/
theorem central (hr : 0 < r) (hT : 0 < T) (sg : scale r T ≤ 0)
    (hR : 0 < R) (hS : 0 < S) (lo : R ^ 2 ≤ 3 * x ^ 2) (hi : S ^ 2 ≤ 3 * y ^ 2) :
    0 ≤ jet r T x y R S := by
  have test {u d : ℝ} (hd : 0 < d) (le : d ^ 2 ≤ 3 * u ^ 2) : 0 ≤ curvature u d := by
    rw [curvature,sub_nonneg]
    field_simp
    exact le
  obtain ⟨hc,hw⟩ := signs hr hT sg
  have hc' := sub_nonneg.mpr hc
  have lo' := test hR lo
  have hi' := test hS hi
  unfold jet
  positivity

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeRayMass
