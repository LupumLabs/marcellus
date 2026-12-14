import Max.Remeshing.RemeshingObservableLocalization

/-! The complete coupling graph is necessary even for a two-row mass solve. -/

namespace Max.RemeshingObservableLocalization.Controls

open Matrix RemeshingMassChebyshevTail RemeshingMassProjectionTail

set_option autoImplicit false

private def mass : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
private def coefficients : Fin 2 → ℝ := ![-1, 2]
private def retained (t : ℝ) : Fin 2 → ℝ := ![0, t]

private def energy (x : Fin 2 → ℝ) : ℝ := x ⬝ᵥ mass.mulVec x

private theorem energy_eq (x : Fin 2 → ℝ) :
    energy x = 2 * x 0 ^ 2 + 2 * x 0 * x 1 + 2 * x 1 ^ 2 := by
  simp [energy, dotProduct, mulVec, mass, Fin.sum_univ_two]
  ring

theorem original_mass_interval (x : Fin 2 → ℝ) :
    (∑ i, (x i) ^ 2) ≤ energy x ∧ energy x ≤ 3 * ∑ i, (x i) ^ 2 := by
  rw [energy_eq, Fin.sum_univ_two]
  exact ⟨by nlinarith only [sq_nonneg (x 0 + x 1)],
    by nlinarith only [sq_nonneg (x 0 - x 1)]⟩

private theorem solved_load : mass.mulVec coefficients = ![0, 3] := by
  ext i
  fin_cases i <;> norm_num [mulVec, dotProduct, mass, coefficients, Fin.sum_univ_two]

private theorem energy_coefficients : energy coefficients = 6 := by
  norm_num [energy_eq, coefficients]

private theorem retained_error (t : ℝ) :
    energy (coefficients - retained t) = 3 / 2 + 2 * (t - 3 / 2) ^ 2 := by
  simp [energy_eq, coefficients, retained]
  ring

private theorem residualAtZero : chebyshevResidual 1 3 0 = 1 / 2 := by
  have computed : chebyshevResidualRat 1 3 0 = 1 / 2 := by decide +kernel
  simpa only [Rat.cast_one, Rat.cast_ofNat, Rat.cast_div] using
    (cast_chebyshevResidualRat 1 3 0).symm.trans (congrArg (fun x : ℚ => (x : ℝ)) computed)

private theorem residualAtOne : chebyshevResidual 1 3 1 = 1 / 7 := by
  have computed : chebyshevResidualRat 1 3 1 = 1 / 7 := by decide +kernel
  simpa only [Rat.cast_one, Rat.cast_ofNat, Rat.cast_div] using
    (cast_chebyshevResidualRat 1 3 1).symm.trans (congrArg (fun x : ℚ => (x : ℝ)) computed)

/-- The degree-zero bound is attained by a retained field in the original mass. -/
theorem equality_in_original_mass_bound :
    energy (coefficients - retained (3 / 2)) =
      (chebyshevResidual 1 3 0) ^ 2 * energy coefficients := by
  rw [retained_error, residualAtZero, energy_coefficients]
  norm_num

/-- Deleting the off-diagonal coupling leaves a false degree-one certificate. -/
theorem omitted_coupling_counterexample :
    (∀ i ∈ reach (fun _ _ => False) ({0} : Set (Fin 2)) 1, mass.mulVec coefficients i = 0) ∧
      ∀ t : ℝ, (chebyshevResidual 1 3 1) ^ 2 * energy coefficients <
        energy (coefficients - retained t) := by
  constructor
  · intro i belongs
    have eq : i = 0 := by simpa [reach] using belongs
    rw [eq, solved_load]
    rfl
  · intro t
    rw [residualAtOne, energy_coefficients, retained_error]
    nlinarith only [sq_nonneg (t - 3 / 2)]

end Max.RemeshingObservableLocalization.Controls
