import Navier.Semantics.TractionCapWitness

/-! Scalar and observation regressions, including arrival from zero radius. -/

namespace Navier.Semantics.TractionCapRegressions

open Set TractionCap

set_option autoImplicit false

noncomputable section

theorem zero_initial_positive_forcing {e e' : ℝ → ℝ} {T c : ℝ}
    (hT : 0 ≤ T) (hc : 0 < c)
    (continuous : ContinuousOn e (Icc 0 T))
    (nonnegative : ∀ t ∈ Icc 0 T, 0 ≤ e t)
    (derivative : ∀ t ∈ Ioo 0 T, HasDerivAt e (e' t) t)
    (forcing : ∀ t ∈ Ioo 0 T,
      e' t ≤ (3 / 2 : ℝ) * c * (e t) ^ (1 / 3 : ℝ))
    (initial : e 0 = 0) :
    (e T) ^ 2 ≤ (T * c) ^ 3 := by
  simpa only [zero_add, sub_zero] using stationary_square_bound hT hc.le
    (show (0 : ℝ) ≤ 0 by rfl) continuous nonnegative derivative forcing
    (by simp [initial] : (e 0) ^ 2 ≤ (0 : ℝ) ^ 3)

theorem zero_forcing_preserves_initial_bound {e e' : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T)
    (continuous : ContinuousOn e (Icc 0 T))
    (nonnegative : ∀ t ∈ Icc 0 T, 0 ≤ e t)
    (derivative : ∀ t ∈ Ioo 0 T, HasDerivAt e (e' t) t)
    (forcing : ∀ t ∈ Ioo 0 T, e' t ≤ 0) :
    e T ≤ e 0 := by
  have bound := stationary_power_bound hT (show (0 : ℝ) ≤ 0 by rfl)
    continuous nonnegative derivative (by simpa using forcing)
  simp only [mul_zero, add_zero] at bound
  exact (Real.rpow_le_rpow_iff
    (nonnegative T (right_mem_Icc.mpr hT))
    (nonnegative 0 (left_mem_Icc.mpr hT)) (by norm_num : (0 : ℝ) < 2 / 3)).mp bound

/-- A concrete nonzero trajectory satisfies the scalar law despite starting at
zero. The forcing comparison must not infer that zero initial error persists. -/
theorem cubic_growth_from_zero :
    (fun t : ℝ => t ^ 3) 0 = 0 ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t ∧
          3 * t ^ 2 ≤ (3 / 2 : ℝ) * 2 * (t ^ 3) ^ (1 / 3 : ℝ)) ∧
      (fun t : ℝ => t ^ 3) 1 = 1 := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  intro t ht
  constructor
  · simpa using hasDerivAt_pow 3 t
  · have root : (t ^ 3) ^ (1 / 3 : ℝ) = t := by
      rw [← Real.rpow_natCast_mul ht.1.le]
      norm_num
    rw [root]
    nlinarith [mul_nonneg ht.1.le (show 0 ≤ 1 - t by linarith [ht.2])]

def constantRadiusWitness : PolynomialWitness
    1 1 1 1 0 1 1 1 0 1 4 2 := by
  constructor <;> norm_num

/-- Nonzero initial error, zero cap forcing and a nonunit observation norm
produce the two-sided physical interval [-2,2]. -/
theorem nonzero_initial_signed_observation :
    |(-2 : ℝ)| ≤ (2 : ℝ) := by
  apply constantRadiusWitness.height_bound
    (e := fun _ : ℝ => (1 : ℝ)) (e' := fun _ : ℝ => (0 : ℝ))
  · exact continuousOn_const
  · intro t ht
    norm_num
  · intro t ht
    exact hasDerivAt_const _ _
  · intro t ht
    norm_num [capRate]
  · norm_num
  · norm_num

/-- A positive forcing budget cannot certify a zero terminal radius on a
positive horizon when its initial-power witness is zero. -/
theorem rejects_zero_radius_for_positive_forcing :
    ¬PolynomialWitness (1 : ℝ) 1 1 1 1 1 0 0 1 0 1 0 := by
  intro witness
  have impossible := witness.radius
  norm_num at impossible

/-- The scalar Korn margin reproduces the proved flat-slab constant. -/
theorem flat_chart_korn_two : 2 * Real.sqrt ((1 : ℝ) / 1) / (1 - 3 * 0) ≤ 2 := by
  exact korn_bound_of_polynomial_margin (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end

end Navier.Semantics.TractionCapRegressions

/-- info: 'Navier.Semantics.TractionCapRegressions.zero_initial_positive_forcing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapRegressions.zero_initial_positive_forcing

/-- info: 'Navier.Semantics.TractionCapRegressions.zero_forcing_preserves_initial_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapRegressions.zero_forcing_preserves_initial_bound

/-- info: 'Navier.Semantics.TractionCapRegressions.cubic_growth_from_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapRegressions.cubic_growth_from_zero

/-- info: 'Navier.Semantics.TractionCapRegressions.nonzero_initial_signed_observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapRegressions.nonzero_initial_signed_observation

/-- info: 'Navier.Semantics.TractionCapRegressions.rejects_zero_radius_for_positive_forcing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapRegressions.rejects_zero_radius_for_positive_forcing

/-- info: 'Navier.Semantics.TractionCapRegressions.flat_chart_korn_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCapRegressions.flat_chart_korn_two
