import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedResidualRows
import Navier.Stokes3Analytic.Reference.FinitePressureNormal

/-! The rational pressure contraction of the original second archived slab. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedPressure

open Navier.Stokes3Analytic Navier.Stokes3Analytic.Reference
open Bilinear Pressure Lattice Supplier
open EnergyBasis (dotQ toQ vecC normSq fixture_scaled dot_vecC dot_smul norm_kappa_sq)
open ArchivedCorrection (ArchiveRow endpoint endpointCarrier endpoint_onCarrier secondCoefficients secondRows)
open ArchivedCaps (amplitude at_row mode rowCarrier rowValue second_coefficients second_nodup_keys)
open ArchivedResidual (character gather integerWave lookup)

set_option autoImplicit false

private noncomputable def phase (n : Mode) : ℂ :=
  Residual.phase (fun i => (PrimarySeeds.turns i : ℝ)) n

private noncomputable def scale : ℂ := ((Real.pi / (15 : ℕ) : ℝ) : ℂ)

private theorem scale_ne_zero : scale ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (div_ne_zero Real.pi_ne_zero (by norm_num))

private theorem character_ne_zero (n : Mode) : character n ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.exp_ne_zero _)

private theorem output_sub (n : Mode) (r : ArchiveRow) :
    frequency fixtureK n - mode r = frequency fixtureK (n - r.index.mode) := by
  apply sub_eq_of_eq_add
  rw [show mode r = frequency fixtureK r.index.mode from rfl, ← frequency_add, sub_add_cancel]

private theorem coefficient_left (p : Fin 4) (n : Mode) (r : ArchiveRow) :
    secondCoefficients p (frequency fixtureK n - mode r) =
      character (n - r.index.mode) • vecC (lookup secondRows p (n - r.index.mode)) := by
  rw [output_sub]
  simpa only [second_coefficients] using
    ArchivedResidual.coefficient_at (rows := secondRows) second_nodup_keys p (n - r.index.mode)

private theorem coefficient_right (q : Fin 4) {r : ArchiveRow} (inside : r ∈ secondRows.toFinset) :
    secondCoefficients q (mode r) = character r.index.mode • vecC (amplitude r q) := by
  rw [second_coefficients, at_row second_nodup_keys inside]
  rfl

private theorem shift_dot_eq_output (p : Fin 4) (n : Mode) (r : ArchiveRow) :
    dotQ (toQ (integerWave r.index.mode)) (lookup secondRows p (n - r.index.mode)) =
      dotQ (toQ (integerWave n)) (lookup secondRows p (n - r.index.mode)) := by
  have equality := dot_output_frequency (ArchivedCaps.second_solenoidal p)
    (frequency fixtureK n) (mode r)
  rw [coefficient_left, dot_smul, dot_smul, dot_vecC fixture_scaled, dot_vecC fixture_scaled] at equality
  have left := mul_left_cancel₀ (character_ne_zero (n - r.index.mode)) equality
  have dotEquality := mul_left_cancel₀ scale_ne_zero left
  exact_mod_cast dotEquality

/-- Contract the original unprojected gather with the output wave. Transversality
changes the first wave from the right input wave to the output wave. -/
theorem gather_dot_output (p q : Fin 4) (n : Mode) :
    dotQ (toQ (integerWave n)) (gather secondRows p q n) =
      ∑ r ∈ secondRows.toFinset,
        dotQ (toQ (integerWave n)) (lookup secondRows p (n - r.index.mode)) *
          dotQ (toQ (integerWave n)) (amplitude r q) := by
  let shifted (r : ArchiveRow) :=
    dotQ (toQ (integerWave r.index.mode)) (lookup secondRows p (n - r.index.mode))
  change (∑ i, toQ (integerWave n) i *
    (∑ r ∈ secondRows.toFinset, shifted r * amplitude r q i)) = _
  have distributive : (∑ i, toQ (integerWave n) i *
      (∑ r ∈ secondRows.toFinset, shifted r * amplitude r q i)) =
      ∑ r ∈ secondRows.toFinset, shifted r * dotQ (toQ (integerWave n)) (amplitude r q) := by
    simp only [dotQ, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by ring
  refine distributive.trans (Finset.sum_congr rfl fun r _ => ?_)
  dsimp only [shifted]
  rw [shift_dot_eq_output]

private theorem pair_at_row (p q : Fin 4) (n : Mode) {r : ArchiveRow}
    (inside : r ∈ secondRows.toFinset) :
    pair fixtureLengths (secondCoefficients p) (secondCoefficients q) (frequency fixtureK n) (mode r) =
      -(phase n * scale ^ 2) *
        ((dotQ (toQ (integerWave n)) (lookup secondRows p (n - r.index.mode)) *
          dotQ (toQ (integerWave n)) (amplitude r q) : ℚ) : ℂ) := by
  rw [pair, coefficient_left, coefficient_right q inside, dot_smul, dot_smul,
    dot_vecC fixture_scaled, dot_vecC fixture_scaled, Rat.cast_mul]
  have phaseProduct : phase (n - r.index.mode) * phase r.index.mode = phase n := by
    simp only [phase, ← Residual.phase_add, sub_add_cancel]
  let a : ℂ := (dotQ (toQ (integerWave n)) (lookup secondRows p (n - r.index.mode)) : ℂ)
  let b : ℂ := (dotQ (toQ (integerWave n)) (amplitude r q) : ℂ)
  change (-Complex.I * phase (n - r.index.mode) * (scale * a)) *
      (-Complex.I * phase r.index.mode * (scale * b)) = -(phase n * scale ^ 2) * (a * b)
  rw [← phaseProduct]
  linear_combination
    phase (n - r.index.mode) * phase r.index.mode * scale ^ 2 * a * b * Complex.I_sq

private theorem degree_sum (p q : Fin 4) (n : Mode) :
    (∑ m ∈ endpointCarrier,
      pair fixtureLengths (secondCoefficients p) (secondCoefficients q) (frequency fixtureK n) m) =
      -(phase n * scale ^ 2) *
        (dotQ (toQ (integerWave n)) (gather secondRows p q n) : ℂ) := by
  classical
  rw [show endpointCarrier = rowCarrier secondRows from rfl, rowCarrier,
    Finset.sum_image (fun _ ha _ hb eq => ArchivedCaps.row_mode_inj second_nodup_keys ha hb eq),
    gather_dot_output, Rat.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r inside => pair_at_row p q n inside

private def degreeWeight (p : Fin 4) : ℚ := (1 / 32) ^ (p : ℕ)

private theorem endpoint_dot (l m : Mode) :
    dot fixtureLengths l (endpoint m) =
      ∑ p : Fin 4, (degreeWeight p : ℂ) * dot fixtureLengths l (secondCoefficients p m) := by
  simp only [endpoint, PhysicalTimePolynomial.value_eq, Residual.polynomial,
    Finset.sum_apply, Pi.smul_apply]
  rw [dot_eq_inner, ← innerSL_apply_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [innerSL_apply_apply, ← dot_eq_inner, ← Residual.ofReal_smul, dot_smul]
  congr 1
  simp [degreeWeight, Rat.cast_pow]

private theorem endpoint_pair (l m : Mode) :
    pair fixtureLengths endpoint endpoint l m =
      ∑ p : Fin 4, ∑ q : Fin 4, ((degreeWeight p * degreeWeight q : ℚ) : ℂ) *
        pair fixtureLengths (secondCoefficients p) (secondCoefficients q) l m := by
  rw [pair, endpoint_dot, endpoint_dot]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [pair, Rat.cast_mul]
  ring

private theorem endpoint_pair_sum (l : Mode) :
    (∑ m ∈ endpointCarrier, pair fixtureLengths endpoint endpoint l m) =
      ∑ p : Fin 4, ∑ q : Fin 4, ((degreeWeight p * degreeWeight q : ℚ) : ℂ) *
        ∑ m ∈ endpointCarrier, pair fixtureLengths (secondCoefficients p) (secondCoefficients q) l m := by
  simp only [endpoint_pair, Finset.mul_sum]
  calc
    _ = ∑ p : Fin 4, ∑ m ∈ endpointCarrier, ∑ q : Fin 4,
      ((degreeWeight p * degreeWeight q : ℚ) : ℂ) *
        pair fixtureLengths (secondCoefficients p) (secondCoefficients q) l m := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private def numerator (n : Mode) : ℚ :=
  ∑ p : Fin 4, ∑ q : Fin 4, degreeWeight p * degreeWeight q *
    dotQ (toQ (integerWave n)) (gather secondRows p q n)

/-- The rational pressure amplitude at the exact elapsed-time endpoint. It uses
the ordered-pair gathers before Leray projection and the same gauge at the mean. -/
def pressureAmplitude (n : Mode) : ℚ := numerator n / (normSq (integerWave n) : ℚ)

private theorem amplitude_cubic (r : ArchiveRow) : amplitude r 3 = 0 := by
  funext i
  fin_cases i <;> rfl

private theorem lookup_cubic (n : Mode) : lookup secondRows 3 n = 0 := by
  unfold lookup
  cases secondRows.find? (fun r => decide (r.index.mode = n)) with
  | none => rfl
  | some r => simpa only [Option.map_some, Option.getD_some] using amplitude_cubic r

private theorem gather_left_cubic (q : Fin 4) (n : Mode) : gather secondRows 3 q n = 0 := by
  funext i
  simp [gather, lookup_cubic, dotQ]

private theorem gather_right_cubic (p : Fin 4) (n : Mode) : gather secondRows p 3 n = 0 := by
  funext i
  simp [gather, amplitude_cubic]

/-- Only the nine ordered quadratic degree pairs from the archived gathers
are needed in the rational pressure contraction. -/
theorem pressureAmplitude_quadratic (n : Mode) :
    pressureAmplitude n = (∑ p : Fin 3, ∑ q : Fin 3,
      (1 / 32 : ℚ) ^ (p : ℕ) * (1 / 32 : ℚ) ^ (q : ℕ) *
        dotQ (toQ (integerWave n)) (gather secondRows p.castSucc q.castSucc n)) /
      (normSq (integerWave n) : ℚ) := by
  unfold pressureAmplitude numerator
  congr 1
  have zeroDot : dotQ (toQ (integerWave n)) 0 = 0 := by simp [dotQ]
  rw [Fin.sum_univ_castSucc]
  simp only [show Fin.last 3 = 3 from rfl, gather_left_cubic, zeroDot, mul_zero,
    Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fin.sum_univ_castSucc]
  simp only [show Fin.last 3 = 3 from rfl, gather_right_cubic, zeroDot, mul_zero, add_zero,
    degreeWeight, Fin.val_castSucc]

/-- Restore the original signed mode phase on the actual archived endpoint pressure.
The two negative imaginary factors cancel the pressure sign and the physical wave
scale cancels from the rational coefficient. -/
theorem endpoint_pressure_at (n : Mode) :
    pressure fixtureLengths endpoint endpoint (frequency fixtureK n) =
      Residual.phase (fun i => (PrimarySeeds.turns i : ℝ)) n * (pressureAmplitude n : ℂ) := by
  have contraction : (∑ m ∈ endpointCarrier,
      pair fixtureLengths endpoint endpoint (frequency fixtureK n) m) =
      -(phase n * scale ^ 2) * (numerator n : ℂ) := by
    rw [endpoint_pair_sum]
    simp_rw [degree_sum]
    simp only [numerator, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [FinitePressureNormal.pressure_eq_sum endpoint_onCarrier, contraction, norm_kappa_sq fixture_scaled]
  simp only [neg_mul, neg_neg, pressureAmplitude, Rat.cast_div, Rat.cast_intCast,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_intCast]
  change phase n * scale ^ 2 * (numerator n : ℂ) / (scale ^ 2 * (normSq (integerWave n) : ℂ)) =
    phase n * ((numerator n : ℂ) / (normSq (integerWave n) : ℂ))
  rw [mul_assoc, mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero _ scale_ne_zero)]

/-- The rational amplitude uses the same zero gauge as the physical pressure. -/
theorem pressureAmplitude_zero : pressureAmplitude 0 = 0 := by
  have waveZero : normSq (integerWave 0) = 0 := by
    simp [normSq, EnergyBasis.dotZ, integerWave, EnergyBasis.wave, frequency]
  simp [pressureAmplitude, waveZero]

/-- The dynamic pressure has gauge zero on the original reference. -/
theorem endpoint_pressure_zero : pressure fixtureLengths endpoint endpoint 0 = 0 :=
  pressure_zero _ _ _

/-- Only the original signed convolution carrier can contribute dynamic pressure. -/
theorem endpoint_pressure_off_carrier {l : Mode}
    (outside : l ∉ Residual.sumCarrier endpointCarrier endpointCarrier) :
    pressure fixtureLengths endpoint endpoint l = 0 :=
  FinitePressureNormal.pressure_supported endpoint_onCarrier endpoint_onCarrier _ outside

end NavierStokes3ArchivedRowMaximumCapture.ArchivedPressure

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedPressure.gather_dot_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedPressure.gather_dot_output

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedPressure.pressureAmplitude_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedPressure.pressureAmplitude_quadratic

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedPressure.endpoint_pressure_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedPressure.endpoint_pressure_at

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedPressure.pressureAmplitude_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedPressure.pressureAmplitude_zero

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedPressure.endpoint_pressure_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedPressure.endpoint_pressure_zero

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedPressure.endpoint_pressure_off_carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedPressure.endpoint_pressure_off_carrier
