import Navier.FreeSurfaceResponseCurl.Projection.Signs

/-! Exact rational coordinates in the phase normalization of the wind continuation. -/

namespace Navier.FreeSurfaceResponseCurl.Continuation

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- The coefficient of a single normalized triad. -/
def inverseRootTwo : ℝ := (Real.sqrt 2)⁻¹

theorem inverseRootTwo_sq : inverseRootTwo ^ 2 = (1 / 2 : ℝ) := by
  rw [inverseRootTwo, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

/-- An exact native value with one rational and one inverse-root-two coefficient. -/
structure Quadratic where
  rational : ℚ
  inverseRootTwoCoefficient : ℚ

namespace Quadratic

def denote (q : Quadratic) : ℝ :=
  (q.rational : ℝ) + inverseRootTwo * (q.inverseRootTwoCoefficient : ℝ)

theorem denote_eq_add_div (q : Quadratic) :
    q.denote = (q.rational : ℝ) + (q.inverseRootTwoCoefficient : ℝ) / Real.sqrt 2 := by
  rw [denote, inverseRootTwo, div_eq_inv_mul]

def sub (a b : Quadratic) : Quadratic :=
  ⟨a.rational - b.rational, a.inverseRootTwoCoefficient - b.inverseRootTwoCoefficient⟩

theorem denote_sub (a b : Quadratic) : (a.sub b).denote = a.denote - b.denote := by
  simp only [denote, sub, Rat.cast_sub]
  ring

/-- Use the same exact sign rule as for the first kick. Both coefficients of a
difference of measurements may have either sign. -/
def sign (a : Quadratic) : Ordering :=
  Projection.enstrophySign a.rational a.inverseRootTwoCoefficient

private theorem compare_neg_zero {α : Type*} [LinearOrder α] [AddCommGroup α] [IsOrderedAddMonoid α]
    (a : α) : compare (-a) 0 = (compare a 0).swap := by
  cases h : compare a 0 <;>
    simp_all [Ordering.swap, compare_lt_iff_lt, compare_gt_iff_gt]

private theorem enstrophySign_neg (a b : ℚ) :
    Projection.enstrophySign (-a) (-b) = (Projection.enstrophySign a b).swap := by
  simp only [Projection.enstrophySign, compare_neg_zero, neg_sq]
  cases compare a 0 <;> cases compare b 0 <;> cases compare (2 * a ^ 2) (b ^ 2) <;> rfl

theorem sign_eq_compare (a : Quadratic) : a.sign = compare a.denote 0 := by
  rw [sign, denote_eq_add_div]
  by_cases nonnegative : 0 ≤ a.rational
  · exact Projection.enstrophySign_eq_compare _ _ nonnegative
  have renormalize : (-a.rational : ℚ) ≥ 0 := neg_nonneg.mpr (le_of_not_ge nonnegative)
  have h := Projection.enstrophySign_eq_compare (-a.rational) (-a.inverseRootTwoCoefficient) renormalize
  rw [enstrophySign_neg] at h
  push_cast at h
  rw [neg_div, ← neg_add, compare_neg_zero] at h
  exact Ordering.swap_inj.mp h

end Quadratic
end
end Navier.FreeSurfaceResponseCurl.Continuation
