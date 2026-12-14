import Navier.GroundedCancellation.Certificate

/-! Sharpness of the marginal from two-column Gram order. A positive form
and its positive complement attain the two endpoints without choosing
an original graph or assuming the Gram is invertible. -/

namespace Navier.GroundedCancellation

def gramForm (h00 h01 h11 a b : ℝ) : ℝ :=
  a ^ 2 * h00 + 2 * a * b * h01 + b ^ 2 * h11

private theorem upper_cross_endpoint {h00 h01 h11 : ℝ}
    (left : 0 ≤ h00) (right : 0 ≤ h11) (cross : |h01| ≤ Real.sqrt (h00 * h11)) :
    ∃ k00 k11, ∀ a b,
      0 ≤ gramForm k00 ((h01 + Real.sqrt (h00 * h11)) / 2) k11 a b ∧
      gramForm k00 ((h01 + Real.sqrt (h00 * h11)) / 2) k11 a b ≤ gramForm h00 h01 h11 a b := by
  let d := Real.sqrt (h00 * h11)
  change |h01| ≤ d at cross
  have ⟨lower, upper⟩ := abs_le.mp cross
  by_cases zero : d = 0
  · have crossZero : h01 = 0 := by linarith
    change ∃ k00 k11, ∀ a b, 0 ≤ gramForm k00 ((h01 + d) / 2) k11 a b ∧
      gramForm k00 ((h01 + d) / 2) k11 a b ≤ gramForm h00 h01 h11 a b
    refine ⟨0, 0, fun a b => ?_⟩
    simp only [zero, crossZero, add_zero, zero_div, gramForm, mul_zero, le_refl,
      true_and]
    exact add_nonneg (mul_nonneg (sq_nonneg _) left) (mul_nonneg (sq_nonneg _) right)
  · have hd : 0 < d := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm zero)
    let t := (h01 + d) / (2 * d)
    have t0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
    have t1 : t ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2 * d)).mpr (by linarith)
    have td : t * d = (h01 + d) / 2 := by
      dsimp only [t]
      field_simp [zero]
    have crossEq : (2 * t - 1) * d = h01 := by linarith [td, sub_mul (2 * t) 1 d]
    have sqrtProduct : Real.sqrt h00 * Real.sqrt h11 = d := (Real.sqrt_mul left h11).symm
    change ∃ k00 k11, ∀ a b, 0 ≤ gramForm k00 ((h01 + d) / 2) k11 a b ∧
      gramForm k00 ((h01 + d) / 2) k11 a b ≤ gramForm h00 h01 h11 a b
    refine ⟨t * h00, t * h11, fun a b => ?_⟩
    have upperForm : gramForm (t * h00) ((h01 + d) / 2) (t * h11) a b =
        t * (a * Real.sqrt h00 + b * Real.sqrt h11) ^ 2 := by
      calc
        _ = a ^ 2 * (t * (Real.sqrt h00) ^ 2) +
            2 * a * b * (t * (Real.sqrt h00 * Real.sqrt h11)) +
            b ^ 2 * (t * (Real.sqrt h11) ^ 2) := by
            rw [Real.sq_sqrt left, Real.sq_sqrt right, sqrtProduct, td]
            rfl
        _ = _ := by ring
    have total : gramForm h00 h01 h11 a b =
        t * (a * Real.sqrt h00 + b * Real.sqrt h11) ^ 2 +
        (1 - t) * (a * Real.sqrt h00 - b * Real.sqrt h11) ^ 2 := by
      calc
        _ = a ^ 2 * (Real.sqrt h00) ^ 2 +
            2 * a * b * ((2 * t - 1) * (Real.sqrt h00 * Real.sqrt h11)) +
            b ^ 2 * (Real.sqrt h11) ^ 2 := by
            rw [Real.sq_sqrt left, Real.sq_sqrt right, sqrtProduct, crossEq]
            rfl
        _ = _ := by ring
    rw [upperForm, total]
    exact ⟨mul_nonneg t0 (sq_nonneg _),
      le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr t1) (sq_nonneg _))⟩

/-- Each endpoint is realized by a positive two-column quadratic form below
the supplied Gram form in every signed direction. This is sharpness for the
abstract Gram data, and includes a zero diagonal or a rank-one Gram. -/
theorem abstract_endpoints_attained {h00 h01 h11 : ℝ}
    (left : 0 ≤ h00) (right : 0 ≤ h11) (cross : |h01| ≤ Real.sqrt (h00 * h11)) :
    (∃ k00 k11, ∀ a b,
      0 ≤ gramForm k00 ((h01 - Real.sqrt (h00 * h11)) / 2) k11 a b ∧
      gramForm k00 ((h01 - Real.sqrt (h00 * h11)) / 2) k11 a b ≤ gramForm h00 h01 h11 a b) ∧
    (∃ k00 k11, ∀ a b,
      0 ≤ gramForm k00 ((h01 + Real.sqrt (h00 * h11)) / 2) k11 a b ∧
      gramForm k00 ((h01 + Real.sqrt (h00 * h11)) / 2) k11 a b ≤ gramForm h00 h01 h11 a b) := by
  have upper := upper_cross_endpoint left right cross
  refine ⟨?_, upper⟩
  obtain ⟨k00, k11, good⟩ := upper
  refine ⟨h00 - k00, h11 - k11, fun a b => ?_⟩
  have complement : gramForm (h00 - k00) ((h01 - Real.sqrt (h00 * h11)) / 2) (h11 - k11) a b =
      gramForm h00 h01 h11 a b -
        gramForm k00 ((h01 + Real.sqrt (h00 * h11)) / 2) k11 a b := by
    unfold gramForm
    ring
  rw [complement]
  exact ⟨sub_nonneg.mpr (good a b).2, sub_le_self _ (good a b).1⟩

end Navier.GroundedCancellation
