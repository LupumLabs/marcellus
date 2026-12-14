import Navier.Stokes3Analytic.Observation.SharpNormalTail
import Navier.Stokes3Analytic.Observation.HeatRowPhase

/-! Outward finite row costs for a sharp patch, using only phase magnitudes. -/

namespace Navier.Stokes3Analytic.Observation.SharpNormal

open Bilinear Pressure Trace Reference.FinitePath

set_option autoImplicit false

/-- For a lower bound on the absolute sinc argument, use one through the origin and the
reciprocal beyond one. At a zero argument the exact sinc is one. -/
noncomputable def sincUpper (a : ℝ) : ℝ := if a ≤ 1 then 1 else 1 / a

private theorem sincUpper_nonneg (a : ℝ) : 0 ≤ sincUpper a := by
  unfold sincUpper
  split_ifs with inside
  · exact zero_le_one
  · exact one_div_nonneg.mpr ((zero_lt_one.trans (lt_of_not_ge inside)).le)

theorem abs_sinc_le_of_lower {a x : ℝ} (lower : a ≤ |x|) : |Real.sinc x| ≤ sincUpper a := by
  unfold sincUpper
  split_ifs with inside
  · exact Real.abs_sinc_le_one x
  · have pos : 0 < a := zero_lt_one.trans (lt_of_not_ge inside)
    rw [Real.sinc_of_ne_zero (abs_pos.mp (pos.trans_le lower)), abs_div]
    exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one x) (abs_nonneg _)).trans
      (one_div_le_one_div_of_le pos lower)

private theorem norm_patchIntegral_eq (L : Lengths) (P : Patch) (l : Mode) :
    ‖patchIntegral L P l‖ = P.area * |HeatRowPhase.symbol L P l| := by
  rw [HeatRowPhase.patchIntegral_factor, norm_mul, norm_mul, norm_phase,
    Complex.norm_real, Real.norm_of_nonneg P.area_nonneg, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

/-- The same patch integral is bounded by its area times two sinc bounds at the original
tangential arguments. The midpoint phase has modulus one. -/
theorem patch_integral_le_of_phase_lower (L : Lengths) (P : Patch) (l : Mode) {a b : ℝ}
    (first : a ≤ |kappa L l (tangent P.axis 0) * P.span 0 / 2|)
    (second : b ≤ |kappa L l (tangent P.axis 1) * P.span 1 / 2|) :
    ‖patchIntegral L P l‖ ≤ P.area * (sincUpper a * sincUpper b) := by
  rw [norm_patchIntegral_eq, HeatRowPhase.symbol, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (abs_sinc_le_of_lower first) (abs_sinc_le_of_lower second) (abs_nonneg _)
      (sincUpper_nonneg a)) P.area_nonneg

/-- The original turn geometry admits direct directed arguments `piLo * |l_i| * span_i`. -/
theorem patch_integral_le_of_turns_pi_lower (L : Lengths) (axis : Fin 3) (positive : Bool)
    (plane : ℝ) (start span : Fin 2 → ℝ) (span_nonneg : ∀ i, 0 ≤ span i) (l : Mode)
    {piLo : ℝ} (pi_lower : piLo ≤ Real.pi) :
    let P := Patch.ofTurns L axis positive plane start span span_nonneg
    ‖patchIntegral L P l‖ ≤ P.area *
      (sincUpper (piLo * |(l (tangent axis 0) : ℝ)| * span 0) *
        sincUpper (piLo * |(l (tangent axis 1) : ℝ)| * span 1)) := by
  dsimp only
  have lower (i : Fin 2) : piLo * |(l (tangent axis i) : ℝ)| * span i ≤
      |kappa L l (tangent axis i) * (Patch.ofTurns L axis positive plane start span span_nonneg).span i / 2| := by
    simp only [Patch.ofTurns, kappa_apply]
    have period := L.positive (tangent axis i)
    rw [show 2 * Real.pi * (l (tangent axis i) : ℝ) / L.L (tangent axis i) *
        (L.L (tangent axis i) * span i) / 2 = Real.pi * (l (tangent axis i) : ℝ) * span i by
      field_simp [period.ne']]
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg (span_nonneg i)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right pi_lower (abs_nonneg _)) (span_nonneg i)
  exact patch_integral_le_of_phase_lower L _ l (lower 0) (lower 1)

/-- Exact squared norm of the projected wave, multiplied by the squared input wave norm.
This avoids forming a square root in a ceiling check. -/
theorem projected_wave_sq_mul (L : Lengths) {j : Mode} (input : j ≠ 0) (m : Mode) :
    ‖leray L j (kappaC L m)‖ ^ 2 * ‖kappa L j‖ ^ 2 =
       ‖kappa L m‖ ^ 2 * ‖kappa L j‖ ^ 2 - ‖dot L j (kappaC L m)‖ ^ 2 := by
  have nonzero : ‖kappa L j‖ ≠ 0 := by
    rw [norm_ne_zero_iff, Ne, kappa_eq_zero_iff]
    exact input
  have split := Submodule.norm_sq_eq_add_norm_sq_starProjection
    (kappaC L m) (ℂ ∙ kappaC L j)
  rw [← leray_eq_starProjection L input, Submodule.starProjection_singleton, ← dot_eq_inner,
    norm_smul, norm_div] at split
  change ‖kappaC L m‖ ^ 2 =
    (‖dot L j (kappaC L m)‖ / ‖((‖kappaC L j‖ ^ 2 : ℝ) : ℂ)‖ * ‖kappaC L j‖) ^ 2 +
      ‖leray L j (kappaC L m)‖ ^ 2 at split
  simp only [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_kappaC] at split
  calc
    _ = (‖kappa L m‖ ^ 2 - (‖dot L j (kappaC L m)‖ / ‖kappa L j‖ ^ 2 * ‖kappa L j‖) ^ 2) *
        ‖kappa L j‖ ^ 2 := by congr 1; linarith
    _ = _ := by field_simp [nonzero]

/-- A nonnegative candidate ceiling is sufficient when its square clears the exact projected
wave numerator against the squared input norm. -/
theorem projected_wave_le_of_square (L : Lengths) {j : Mode} (input : j ≠ 0) (m : Mode)
    {upper : ℝ} (nonneg : 0 ≤ upper)
    (square : ‖kappa L m‖ ^ 2 * ‖kappa L j‖ ^ 2 - ‖dot L j (kappaC L m)‖ ^ 2 ≤
      upper ^ 2 * ‖kappa L j‖ ^ 2) :
    ‖leray L j (kappaC L m)‖ ≤ upper := by
  have pos : 0 < ‖kappa L j‖ := by
    rw [norm_pos_iff, Ne, kappa_eq_zero_iff]
    exact input
  rw [← projected_wave_sq_mul L input m] at square
  exact (sq_le_sq₀ (norm_nonneg _) nonneg).mp
    (le_of_mul_le_mul_right square (pow_pos pos 2))

/-- One projected mixed-pressure summand. The two mixed orders are included by the factor two
in its cost, after taking the norm. -/
noncomputable def projectedPressureTerm (L : Lengths) (P : Patch) (U : Coeff) (j m : Mode) :
    EuclideanSpace ℂ (Fin 3) :=
  (patchIntegral L P (m + j) * dot L (m + j) (U m) /
    ((‖kappa L (m + j)‖ ^ 2 : ℝ) : ℂ)) • leray L j (kappaC L m)

/-- The term cost uses upper bounds on the absolute patch weight, dot and projected wave,
and a positive lower bound on the squared output. -/
theorem pressure_term_le_of_bounds (L : Lengths) (P : Patch) (U : Coeff) (j m : Mode)
    {W A B Q : ℝ} (patch : ‖patchIntegral L P (m + j)‖ ≤ W)
    (amplitude : ‖dot L (m + j) (U m)‖ ≤ A) (wave : ‖leray L j (kappaC L m)‖ ≤ B)
    (positive : 0 < Q) (frequency : Q ≤ ‖kappa L (m + j)‖ ^ 2) :
    2 * ‖projectedPressureTerm L P U j m‖ ≤ 2 * W * A * B / Q := by
  have hW := (norm_nonneg _).trans patch
  have hA := (norm_nonneg _).trans amplitude
  have hB := (norm_nonneg _).trans wave
  rw [projectedPressureTerm, norm_smul, norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]
  calc
    _ = 2 * ‖patchIntegral L P (m + j)‖ * ‖dot L (m + j) (U m)‖ *
        ‖leray L j (kappaC L m)‖ / ‖kappa L (m + j)‖ ^ 2 := by ring
    _ ≤ 2 * W * A * B / ‖kappa L (m + j)‖ ^ 2 := by gcongr
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) positive frequency

/-- A complete near row bound on the exact finite core. A shifted zero output has zero cost.
Every other summand is supplied with its directed nonnegative cost. -/
theorem projected_row_le_of_costs {nu : ℝ} {L : Lengths} (P : Patch) {S : Finset Mode}
    {U : Coeff} (core : OnCarrier S U) (viscosity : 0 ≤ nu) (j : Mode) (cost : Mode → ℝ)
    (bounds : ∀ m ∈ S, m + j ≠ 0 → 2 * ‖projectedPressureTerm L P U j m‖ ≤ cost m) :
    ‖leray L j (row nu L P U P.axis j)‖ ≤
      4 * nu * √(P.span 0 ^ 2 + P.span 1 ^ 2) + ∑ m ∈ S, if m + j = 0 then 0 else cost m := by
  have split :
      leray L j (row nu L P U P.axis j) =
        leray L j (rowVisc nu L P P.axis j) + (2 * P.sign) •
          ∑ m ∈ S, if m + j = 0 then 0 else projectedPressureTerm L P U j m := by
    rw [projected_row_eq_sum P core j]
    simp only [projectedPressureTerm]
    congr 1
    rw [rowVisc, ← add_smul, smul_smul, leray_smul]
    congr 1
    ring
  rw [split]
  apply (norm_add_le _ _).trans
  refine add_le_add (norm_leray_rowVisc_normal_le L P j viscosity) ?_
  have scalar : ‖(2 * P.sign : ℂ)‖ = 2 := by rw [norm_mul, P.norm_sign, mul_one]; norm_num
  rw [norm_smul, scalar]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun m hm => by
    by_cases zero : m + j = 0
    · simp [zero]
    · simpa only [if_neg zero] using bounds m hm zero

end Navier.Stokes3Analytic.Observation.SharpNormal

/-- info: 'Navier.Stokes3Analytic.Observation.SharpNormal.abs_sinc_le_of_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.SharpNormal.abs_sinc_le_of_lower

/-- info: 'Navier.Stokes3Analytic.Observation.SharpNormal.patch_integral_le_of_phase_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.SharpNormal.patch_integral_le_of_phase_lower

/-- info: 'Navier.Stokes3Analytic.Observation.SharpNormal.patch_integral_le_of_turns_pi_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.SharpNormal.patch_integral_le_of_turns_pi_lower

/-- info: 'Navier.Stokes3Analytic.Observation.SharpNormal.projected_wave_sq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.SharpNormal.projected_wave_sq_mul

/-- info: 'Navier.Stokes3Analytic.Observation.SharpNormal.projected_wave_le_of_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.SharpNormal.projected_wave_le_of_square

/-- info: 'Navier.Stokes3Analytic.Observation.SharpNormal.pressure_term_le_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.SharpNormal.pressure_term_le_of_bounds

/-- info: 'Navier.Stokes3Analytic.Observation.SharpNormal.projected_row_le_of_costs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.SharpNormal.projected_row_le_of_costs
