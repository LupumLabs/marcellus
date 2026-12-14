import Navier.FreeSurfaceResponse.CatalogueObservation.Spectral

/-! Outward scalar envelopes from denominator-cleared integer comparisons.
The source lane proves these comparisons for the actual returned integers;
this consumer converts them to bounds on the full-torus catalogue functional. -/

namespace Navier.FreeSurfaceResponse.CatalogueObservation

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def q64Unit : ℝ := 2 ^ 64

theorem q64Unit_positive : 0 < q64Unit := by unfold q64Unit; positivity

theorem lower_from_comparison (q unit numerator denominator : ℝ)
    (unitPositive : 0 < unit)
    (numeratorNonnegative : 0 ≤ numerator) (denominatorPositive : 0 < denominator)
    (comparison : q ^ 2 * (denominator + numerator) ≤ unit ^ 2 * denominator) :
    q / unit ≤ invRoot (numerator / denominator) := by
  have energyNonnegative : 0 ≤ numerator / denominator :=
    div_nonneg numeratorNonnegative denominatorPositive.le
  have rootPositive : 0 < Real.sqrt (1 + numerator / denominator) :=
    Real.sqrt_pos.2 (by linarith)
  have identity : (q * Real.sqrt (1 + numerator / denominator)) ^ 2 * denominator =
      q ^ 2 * (denominator + numerator) := by
    rw [mul_pow, Real.sq_sqrt (show 0 ≤ 1 + numerator / denominator by linarith)]
    field_simp
  have squareBound : (q * Real.sqrt (1 + numerator / denominator)) ^ 2 ≤ unit ^ 2 := by
    apply (mul_le_mul_iff_left₀ denominatorPositive).mp
    rwa [identity]
  have productBound : q * Real.sqrt (1 + numerator / denominator) ≤ unit :=
    (le_abs_self _).trans (abs_le_of_sq_le_sq squareBound unitPositive.le)
  unfold invRoot
  rw [← one_div]
  exact (div_le_div_iff₀ unitPositive rootPositive).2 (by simpa using productBound)

theorem radius_from_comparison (radius unit numerator denominator : ℝ)
    (radiusNonnegative : 0 ≤ radius) (unitPositive : 0 < unit)
    (numeratorNonnegative : 0 ≤ numerator) (denominatorPositive : 0 < denominator)
    (comparison : min numerator denominator * unit ^ 2 ≤ radius ^ 2 * denominator) :
    min 1 (Real.sqrt (numerator / denominator)) ≤ radius / unit := by
  by_cases below : numerator ≤ denominator
  · rw [min_eq_left below] at comparison
    have energyNonnegative : 0 ≤ numerator / denominator :=
      div_nonneg numeratorNonnegative denominatorPositive.le
    have identity : (unit * Real.sqrt (numerator / denominator)) ^ 2 * denominator =
        numerator * unit ^ 2 := by
      rw [mul_pow, Real.sq_sqrt energyNonnegative]
      field_simp
    have squareBound : (unit * Real.sqrt (numerator / denominator)) ^ 2 ≤ radius ^ 2 := by
      apply (mul_le_mul_iff_left₀ denominatorPositive).mp
      rwa [identity]
    have productBound : unit * Real.sqrt (numerator / denominator) ≤ radius :=
      (le_abs_self _).trans (abs_le_of_sq_le_sq squareBound radiusNonnegative)
    apply (min_le_right _ _).trans
    exact (le_div_iff₀ unitPositive).2 (by simpa only [mul_comm] using productBound)
  · rw [min_eq_right (le_of_not_ge below)] at comparison
    have squareBound : unit ^ 2 ≤ radius ^ 2 := by
      apply (mul_le_mul_iff_left₀ denominatorPositive).mp
      simpa only [mul_comm] using comparison
    have unitBound : unit ≤ radius :=
      (le_abs_self _).trans (abs_le_of_sq_le_sq squareBound radiusNonnegative)
    apply (min_le_left _ _).trans
    exact (le_div_iff₀ unitPositive).2 (by simpa using unitBound)

/-- A mathematical consumer for the complete source producer's exact quotient
identities and actual Q64 comparisons. No continuum tail is represented here. -/
theorem outward_bounds (k0 : ℝ) (mask : Mask) (a : Coefficients)
    (full retained omittedNumerator denominator lowerFull lowerRetained radius : ℝ)
    (denominatorPositive : 0 < denominator)
    (fullNonnegative : 0 ≤ full) (retainedNonnegative : 0 ≤ retained)
    (omittedNonnegative : 0 ≤ omittedNumerator)
    (radiusNonnegative : 0 ≤ radius)
    (fullExact : full / denominator = energy k0 a)
    (retainedExact : retained / denominator = energy k0 (retain mask a))
    (omittedExact : omittedNumerator / denominator = energy k0 (omitted mask a))
    (fullComparison : lowerFull ^ 2 * (denominator + full) ≤ q64Unit ^ 2 * denominator)
    (retainedComparison : lowerRetained ^ 2 * (denominator + retained) ≤ q64Unit ^ 2 * denominator)
    (radiusComparison : min omittedNumerator denominator * q64Unit ^ 2 ≤ radius ^ 2 * denominator) :
    lowerFull / q64Unit ≤ meanNz k0 a ∧ meanNz k0 a ≤ 1 ∧
      lowerRetained / q64Unit ≤ meanNz k0 (retain mask a) ∧ meanNz k0 (retain mask a) ≤ 1 ∧
      |meanNz k0 a - meanNz k0 (retain mask a)| ≤ radius / q64Unit := by
  have fullBound := lower_from_comparison lowerFull q64Unit full denominator
    q64Unit_positive fullNonnegative denominatorPositive fullComparison
  have retainedBound := lower_from_comparison lowerRetained q64Unit retained denominator
    q64Unit_positive retainedNonnegative denominatorPositive retainedComparison
  have radiusBound := radius_from_comparison radius q64Unit omittedNumerator denominator
    radiusNonnegative q64Unit_positive omittedNonnegative denominatorPositive radiusComparison
  rw [fullExact] at fullBound
  rw [retainedExact] at retainedBound
  rw [omittedExact] at radiusBound
  exact ⟨fullBound.trans (meanNz_bounds k0 a).1, (meanNz_bounds k0 a).2,
    retainedBound.trans (meanNz_bounds k0 (retain mask a)).1,
    (meanNz_bounds k0 (retain mask a)).2, (meanNz_retention k0 mask a).trans radiusBound⟩

end
end Navier.FreeSurfaceResponse.CatalogueObservation
