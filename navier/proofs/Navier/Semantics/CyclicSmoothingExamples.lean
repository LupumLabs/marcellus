import Navier.Semantics.VolterraSmoothing

/-! Mesh-independent bounds, endpoint exclusions and a concrete uniqueness window. -/

namespace Navier.Semantics.CyclicSmoothingExamples

open Set CoupledAmount CyclicSpectrum DissolutionKinetics VolterraDiffusion
open scoped NNReal

noncomputable section

private def nodal (cells : ℕ) [NeZero cells] (drift : ℝ≥0) : Model cells Unit where
  transport := ⟨(cells : ℝ≥0) ^ 2 + drift * cells, (cells : ℝ≥0) ^ 2, drift⟩
  weight j _ := if j = 0 then 1 else 0
  weight_nonneg _ _ := by split_ifs <;> norm_num
  weight_sum _ := by simp
  inverseVolume := ⟨cells, Nat.cast_pos.mpr (NeZero.pos cells)⟩
  saturation := 1
  conductance _ s := s ^ (1 / 3 : ℝ)

theorem nodal_scaling (cells : ℕ) [NeZero cells] (drift : ℝ≥0) :
    (nodal cells drift).DiffusiveScaling 2 1 := by
  constructor
  · norm_num
  · change 2 * (cells : ℝ) ^ 2 ≤ (cells : ℝ) ^ 2 + (drift : ℝ) * cells + (cells : ℝ) ^ 2
    have nonnegative : 0 ≤ (drift : ℝ) * (cells : ℝ) := mul_nonneg drift.property (Nat.cast_nonneg _)
    nlinarith
  · simp [nodal]

theorem positive_lag_uniform_in_mesh_and_drift (cells : ℕ) [NeZero cells] (drift : ℝ≥0)
    {t : ℝ} (time : 0 < t) :
    |(nodal cells drift).responseKernel () () t| ≤ smoothingEnvelope 2 1 t :=
  (nodal cells drift).responseKernel_smoothing (nodal_scaling cells drift) () () time

theorem integrated_response_uniform_in_mesh_and_drift (cells : ℕ) [NeZero cells] (drift : ℝ≥0)
    {T : ℝ} (time : 0 ≤ T) :
    (∫ u in 0..T, |(nodal cells drift).responseKernel () () (T - u)|) ≤ smoothingMass 2 1 T :=
  (nodal cells drift).responseKernel_smoothing_integral (nodal_scaling cells drift) () () time

theorem zero_lag_excluded : smoothingEnvelope 2 1 0 < (nodal 2 0).responseKernel () () 0 := by
  rw [Model.responseKernel_zero]
  norm_num [nodal, smoothingEnvelope, Fin.sum_univ_two]

theorem zero_duration (cells : ℕ) [NeZero cells] (drift : ℝ≥0) :
    (∫ u in (0 : ℝ)..0, |(nodal cells drift).responseKernel () () (0 - u)|) =
      smoothingMass 2 1 0 := by simp [smoothingMass_zero]

theorem reflected_high_frequency :
    distance (7 : Fin 8) = 1 ∧ distance (1 : Fin 8) = 1 ∧ distance (4 : Fin 8) = 4 := by
  norm_num [distance]

theorem stationary_transport_not_admitted {d : ℝ} {C : ℝ≥0} :
    ¬ ({ nodal 2 0 with transport := ⟨0, 0, 0⟩ } : Model 2 Unit).DiffusiveScaling d C := by
  intro scaling
  have lower := scaling.transport_lower
  have positive := scaling.diffusion_positive
  norm_num at lower
  linarith

private def law : Law := ⟨1, 1⟩

private def stocks : StockRange := ⟨⟨1, by norm_num⟩, 8, by norm_num⟩

private theorem constants : (law.stockLip stocks : ℝ) = 1 / 3 ∧ (law.sampleLip stocks : ℝ) = 2 := by
  constructor
  · change (1 : ℝ) * 1 * (1 / 3) * 1 ^ (-(2 / 3) : ℝ) = 1 / 3
    norm_num
  · have root : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
      convert Real.pow_rpow_inv_natCast (x := (2 : ℝ)) (n := 3) (by norm_num) (by norm_num) using 1
      norm_num
    change (1 : ℝ) * 8 ^ (1 / 3 : ℝ) = 2
    rw [one_mul, root]

theorem mesh_independent_gain :
    (law.stockLip stocks : ℝ) * (1 / 16) + law.sampleLip stocks * smoothingMass 2 1 (1 / 16) < 1 := by
  have pi_bound : Real.sqrt (Real.pi / 16) ≤ 1 / 2 := by
    apply (Real.sqrt_le_left (by norm_num)).mpr
    nlinarith [Real.pi_le_four]
  have mass : smoothingMass 2 1 (1 / 16) ≤ 5 / 16 := by
    have square_root : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
      apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
      norm_num
    unfold smoothingMass
    rw [square_root]
    norm_num only [NNReal.coe_one, one_mul, mul_one, show (8 : ℝ) * 2 = 16 by norm_num]
    nlinarith
  rw [constants.1, constants.2]
  linarith

theorem nodal_solutions_unique (cells : ℕ) [NeZero cells] (drift : ℝ≥0)
    (x y : ℝ → State cells Unit)
    (hx : ∀ t ∈ Icc 0 (1 / 16 : ℝ),
      HasDerivWithinAt x ((nodal cells drift).rhs (x t)) (Icc 0 (1 / 16 : ℝ)) t)
    (hy : ∀ t ∈ Icc 0 (1 / 16 : ℝ),
      HasDerivWithinAt y ((nodal cells drift).rhs (y t)) (Icc 0 (1 / 16 : ℝ)) t)
    (initial : x 0 = y 0) (field_nonnegative : ∀ j, 0 ≤ x 0 (.inl j))
    (stocks_x : ∀ t ∈ Icc 0 (1 / 16 : ℝ), stocks.Contains (x t (.inr ())))
    (stocks_y : ∀ t ∈ Icc 0 (1 / 16 : ℝ), stocks.Contains (y t (.inr ()))) :
    ∀ t ∈ Icc 0 (1 / 16 : ℝ), x t = y t := by
  exact solutions_equal_of_diffusive_scaling (nodal cells drift) law stocks (nodal_scaling cells drift)
    ⟨1 / 16, by norm_num⟩ x y hx hy initial field_nonnegative rfl
    (by intro s; simp [nodal, law]) stocks_x stocks_y mesh_independent_gain

end
end Navier.Semantics.CyclicSmoothingExamples

/-- info: 'Navier.Semantics.CyclicSmoothingExamples.nodal_scaling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSmoothingExamples.nodal_scaling

/-- info: 'Navier.Semantics.CyclicSmoothingExamples.positive_lag_uniform_in_mesh_and_drift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSmoothingExamples.positive_lag_uniform_in_mesh_and_drift

/-- info: 'Navier.Semantics.CyclicSmoothingExamples.integrated_response_uniform_in_mesh_and_drift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSmoothingExamples.integrated_response_uniform_in_mesh_and_drift

/-- info: 'Navier.Semantics.CyclicSmoothingExamples.zero_lag_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSmoothingExamples.zero_lag_excluded

/-- info: 'Navier.Semantics.CyclicSmoothingExamples.zero_duration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSmoothingExamples.zero_duration

/-- info: 'Navier.Semantics.CyclicSmoothingExamples.reflected_high_frequency' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSmoothingExamples.reflected_high_frequency

/-- info: 'Navier.Semantics.CyclicSmoothingExamples.stationary_transport_not_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSmoothingExamples.stationary_transport_not_admitted

/-- info: 'Navier.Semantics.CyclicSmoothingExamples.mesh_independent_gain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSmoothingExamples.mesh_independent_gain

/-- info: 'Navier.Semantics.CyclicSmoothingExamples.nodal_solutions_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.Semantics.CyclicSmoothingExamples.nodal_solutions_unique
