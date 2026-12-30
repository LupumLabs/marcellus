import Max.Hypotheses.PolyMax.Annulus.Dominant.Basic
import Max.Hypotheses.PolyMax.Annulus.Duo.Basic

/-! # No dominant label inside the gap

Only the stronger of the two strong labels can dominate, and only at a
bound whose gap the second charge clears. At the bound of the class itself
this happens only when the lower bound on the second charge is attained.
-/

namespace Max.Hypotheses.PolyMax.Annulus.Duo

set_option autoImplicit false

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a b : Fin n} {M : ℝ}
  (h : Duo p q a b M)

include h

/-- A second charge inside the gap of a bound excludes dominance at that
bound, for every choice of the leading label. -/
theorem not_dominant {N : ℝ} (gap : |q a| < N^24 * |q b|) (o : Fin n) :
    ¬ Dominant p q o N := by
  intro d
  by_cases oa : o = a
  · subst oa
    exact (d.weak b h.distinct.symm).not_gt gap
  have big : (4:ℝ)^24 ≤ N^24 := pow_le_pow_left₀ (by norm_num) d.large 24
  have qa := abs_pos.mpr h.leading
  have grow := mul_le_mul_of_nonneg_right big qa.le
  linarith only [d.weak a (Ne.symm oa), h.top o, grow, qa]

/-- Inside the gap of the smallest bound no label dominates at any bound. -/
theorem free (gap : |q a| < 4^24 * |q b|) (o : Fin n) (N : ℝ) : ¬ Dominant p q o N := by
  intro d
  have big : (4:ℝ)^24 ≤ N^24 := pow_le_pow_left₀ (by norm_num) d.large 24
  exact h.not_dominant (gap.trans_le (mul_le_mul_of_nonneg_right big (abs_nonneg _))) o d

end Max.Hypotheses.PolyMax.Annulus.Duo
