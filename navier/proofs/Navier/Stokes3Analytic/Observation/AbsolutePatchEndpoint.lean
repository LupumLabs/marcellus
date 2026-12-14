import Navier.Stokes3Analytic.Trace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Endpoint characters for the Fourier moment of an absolute traction patch.
The turn lengths are unwrapped. Each physical tangent contributes its torus side length
times the dimensionless endpoint integral. -/

namespace Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint

open Trace

set_option autoImplicit false

noncomputable section

/-- The Fourier character at a phase measured in turns. -/
def turnCharacter (t : ℝ) : ℂ := phase (2 * Real.pi * t)

/-- The tangent factor in turns. The denominator records the original signed frequency. -/
def endpoint (m : ℤ) (s h : ℝ) : ℂ :=
  if m = 0 then (h : ℂ)
  else (turnCharacter ((m : ℝ) * (s + h)) - turnCharacter ((m : ℝ) * s)) /
    (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ))

/-- The endpoint expression for one Fourier mode on a patch specified in turns. -/
def patchMoment (L : Lengths) (a : Fin 3) (plane : ℝ) (start span : Fin 2 → ℝ)
    (l : Mode) : ℂ :=
  (L.L (tangent a 0) : ℂ) * (L.L (tangent a 1) : ℂ) *
    turnCharacter ((l a : ℝ) * plane) *
    endpoint (l (tangent a 0)) (start 0) (span 0) *
    endpoint (l (tangent a 1)) (start 1) (span 1)

theorem endpoint_zero_frequency (s h : ℝ) : endpoint 0 s h = h := by simp [endpoint]

/-- The endpoint difference evaluates the interval integral for any nonzero physical
wave number, with either sign. -/
theorem segment_nonzero {k : ℝ} (nonzero : k ≠ 0) (s h : ℝ) :
    Trace.segment k s h = (phase (k * (s + h)) - phase (k * s)) / ((k : ℂ) * Complex.I) := by
  have integrand (x : ℝ) : phase (k * x) = Complex.exp (((k : ℂ) * Complex.I) * x) := by
    rw [phase, Complex.ofReal_mul, mul_right_comm]
  simp only [Trace.segment, integrand, integral_exp_mul_complex
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr nonzero) Complex.I_ne_zero)]

private theorem scaled_angle {len : ℝ} (period : 0 < len) (m : ℤ) (s : ℝ) :
    2 * Real.pi * (m : ℝ) / len * (len * s) = 2 * Real.pi * ((m : ℝ) * s) := by
  field_simp [period.ne']

/-- The physical segment at wave number `2πm / len` is `len` times the endpoint factor. -/
theorem segment_ofTurns {len : ℝ} (period : 0 < len) (m : ℤ) (s h : ℝ) :
    Trace.segment (2 * Real.pi * (m : ℝ) / len) (len * s) (len * h) =
      (len : ℂ) * endpoint m s h := by
  by_cases zero : m = 0
  · simp [zero, Trace.segment, phase, endpoint]
  have nonzero : 2 * Real.pi * (m : ℝ) / len ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
      (Int.cast_ne_zero.mpr zero)) period.ne'
  have denominator : ((2 * Real.pi * (m : ℝ) / len : ℝ) : ℂ) * Complex.I =
      (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) / len := by
    push_cast
    ring
  rw [segment_nonzero nonzero, ← mul_add, scaled_angle period, scaled_angle period,
    endpoint, if_neg zero, turnCharacter, turnCharacter, denominator, div_div_eq_mul_div]
  ring

/-- On the unit period the endpoint formula gives the defining `Trace.segment` integral. -/
theorem endpoint_eq_segment (m : ℤ) (s h : ℝ) :
    endpoint m s h = Trace.segment (2 * Real.pi * (m : ℝ)) s h := by
  simpa using (segment_ofTurns (len := 1) one_pos m s h).symm

/-- The moment of an existing physical patch is its plane character times both signed
tangent factors and both physical side lengths. -/
theorem patchIntegral_ofTurns (L : Lengths) (a : Fin 3) (positive : Bool) (plane : ℝ)
    (start span : Fin 2 → ℝ) (nonneg : ∀ j, 0 ≤ span j) (l : Mode) :
    patchIntegral L (Patch.ofTurns L a positive plane start span nonneg) l =
      patchMoment L a plane start span l := by
  simp only [patchIntegral, patchMoment, Patch.ofTurns, kappa_apply]
  rw [segment_ofTurns (L.positive _), segment_ofTurns (L.positive _),
    scaled_angle (L.positive _), turnCharacter]
  ring

theorem turnCharacter_add_int (t : ℝ) (n : ℤ) :
    turnCharacter (t + n) = turnCharacter t := by
  simp only [turnCharacter, phase, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  have turns : ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I =
      (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [turns, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem character_mul_add_int (m : ℤ) (s : ℝ) (n : ℤ) :
    turnCharacter ((m : ℝ) * (s + n)) = turnCharacter ((m : ℝ) * s) := by
  rw [mul_add, ← Int.cast_mul, turnCharacter_add_int]

/-- Moving the unwrapped tangent start by any integer preserves its full weight. -/
theorem endpoint_add_int (m : ℤ) (s h : ℝ) (n : ℤ) :
    endpoint m (s + n) h = endpoint m s h := by
  unfold endpoint
  rw [show s + (n : ℝ) + h = s + h + n by abel,
    character_mul_add_int, character_mul_add_int]

/-- Splitting an unwrapped segment at any intermediate endpoint adds the two integrals. -/
theorem endpoint_split (m : ℤ) (s h₁ h₂ : ℝ) :
    endpoint m s (h₁ + h₂) = endpoint m s h₁ + endpoint m (s + h₁) h₂ := by
  by_cases zero : m = 0
  · simp [zero, endpoint]
  simp only [endpoint, if_neg zero, ← add_assoc]
  ring

/-- At an integer seam the second piece can restart at zero in its own lift. -/
theorem endpoint_split_at_int (m : ℤ) (s h : ℝ) (n : ℤ) :
    endpoint m s h = endpoint m s ((n : ℝ) - s) + endpoint m 0 (s + h - n) := by
  have split := endpoint_split m s ((n : ℝ) - s) (s + h - n)
  rwa [show (n : ℝ) - s + (s + h - n) = h by ring,
    show s + ((n : ℝ) - s) = 0 + n by ring, endpoint_add_int] at split

/-- Integer lifts of the plane and both starts leave the same physical mode moment. -/
theorem patchIntegral_add_int (L : Lengths) (a : Fin 3) (positive : Bool) (plane : ℝ)
    (start span : Fin 2 → ℝ) (nonneg : ∀ j, 0 ≤ span j) (l : Mode)
    (planeLift : ℤ) (startLift : Fin 2 → ℤ) :
    patchIntegral L (Patch.ofTurns L a positive (plane + planeLift)
      (fun j => start j + startLift j) span nonneg) l =
      patchIntegral L (Patch.ofTurns L a positive plane start span nonneg) l := by
  simp only [patchIntegral_ofTurns, patchMoment, character_mul_add_int, endpoint_add_int]

/-- A nonzero frequency with an integer number of oscillations across the span cancels. -/
theorem endpoint_zero_of_integer_span {m : ℤ} (nonzero : m ≠ 0) (s h : ℝ) (n : ℤ)
    (turns : (m : ℝ) * h = n) : endpoint m s h = 0 := by
  rw [endpoint, if_neg nonzero, mul_add, turns, turnCharacter_add_int, sub_self, zero_div]

theorem endpoint_full_turn {m : ℤ} (nonzero : m ≠ 0) (s : ℝ) : endpoint m s 1 = 0 :=
  endpoint_zero_of_integer_span nonzero s 1 m (mul_one _)

/-- A full tangent period kills the physical moment whenever that tangent frequency is
nonzero, on every normal axis and for either orientation. -/
theorem patchIntegral_full_tangent (L : Lengths) (a : Fin 3) (positive : Bool) (plane : ℝ)
    (start span : Fin 2 → ℝ) (nonneg : ∀ j, 0 ≤ span j) (l : Mode) (j : Fin 2)
    (full : span j = 1) (nonzero : l (tangent a j) ≠ 0) :
    patchIntegral L (Patch.ofTurns L a positive plane start span nonneg) l = 0 := by
  rw [patchIntegral_ofTurns, patchMoment]
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · rw [full, endpoint_full_turn nonzero, mul_zero, zero_mul]
  · rw [full, endpoint_full_turn nonzero, mul_zero]

/-! ### Exact half-turn and seam controls -/

private theorem character_add (t u : ℝ) :
    turnCharacter (t + u) = turnCharacter t * turnCharacter u := by
  simp only [turnCharacter, phase, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem character_zero : turnCharacter 0 = 1 := by simp [turnCharacter, phase]

private theorem character_half : turnCharacter (1 / 2) = -1 := by
  rw [turnCharacter, show 2 * Real.pi * (1 / 2) = Real.pi by ring, phase, Complex.exp_pi_mul_I]

private theorem character_quarter : turnCharacter (1 / 4) = Complex.I := by
  rw [turnCharacter, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, phase, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]

private theorem character_odd_half (n : ℤ) :
    turnCharacter (((2 * n + 1 : ℤ) : ℝ) * (1 / 2)) = -1 := by
  rw [show ((2 * n + 1 : ℤ) : ℝ) * (1 / 2) = 1 / 2 + (n : ℝ) by push_cast; ring,
    turnCharacter_add_int, character_half]

/-- At the origin every odd signed frequency has the same half-turn endpoint characters
`(1, -1)`. Its integral is exactly `i / (π (2n+1))`. -/
theorem endpoint_odd_half_turn (n : ℤ) :
    endpoint (2 * n + 1) 0 (1 / 2) = Complex.I / (((2 * n + 1 : ℤ) : ℂ) * Real.pi) := by
  have nonzero : 2 * n + 1 ≠ 0 := by omega
  have freq : ((2 * n + 1 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr nonzero
  have pi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [endpoint, if_neg nonzero, zero_add, character_odd_half, mul_zero, character_zero]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) pi_ne)
    Complex.I_ne_zero) freq) (mul_ne_zero freq pi_ne)).mpr
  ring_nf
  simp [Complex.I_sq]

/-- Frequencies 1 and 3 have identical endpoint data on this half turn, yet their exact
integrals differ. Thus a denominator reconstructed from the reduced characters loses data. -/
theorem half_turn_frequency_alias :
    (turnCharacter ((1 : ℝ) * 0), turnCharacter ((1 : ℝ) * (1 / 2))) =
      (turnCharacter ((3 : ℝ) * 0), turnCharacter ((3 : ℝ) * (1 / 2))) ∧
    endpoint 1 0 (1 / 2) ≠ endpoint 3 0 (1 / 2) := by
  have one := character_odd_half 0
  have three := character_odd_half 1
  norm_num at one three
  constructor
  · rw [show (3 : ℝ) * (1 / 2) = 3 / 2 by ring]
    simpa only [one_mul, mul_zero, Prod.mk.injEq, true_and] using one.trans three.symm
  · have first := endpoint_odd_half_turn 0
    have third := endpoint_odd_half_turn 1
    norm_num at first third
    rw [first, third]
    intro eq
    have pi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [pi_ne] at eq
    norm_num at eq

private theorem endpoint_one_half_turn (s : ℝ) :
    endpoint 1 s (1 / 2) = turnCharacter (s + 1 / 4) / (Real.pi : ℂ) := by
  simp only [endpoint, one_ne_zero, if_false, Int.cast_one, one_mul, mul_one,
    character_add, character_half, character_quarter]
  have pi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [pi_ne]
  ring_nf
  simp [Complex.I_sq]

/-- On this seam-crossing patch the true half-turn midpoint is 9/8. Averaging the individually
reduced endpoints gives 5/8 and reverses the sign of this nonzero integral. -/
theorem seam_midpoint_control :
    endpoint 1 (7 / 8) (1 / 2) = turnCharacter (9 / 8) / (Real.pi : ℂ) ∧
    endpoint 1 (7 / 8) (1 / 2) = -(turnCharacter (5 / 8) / (Real.pi : ℂ)) ∧
    endpoint 1 (7 / 8) (1 / 2) ≠ turnCharacter (5 / 8) / (Real.pi : ℂ) := by
  have midpoint := endpoint_one_half_turn (7 / 8)
  rw [show (7 / 8 : ℝ) + 1 / 4 = 9 / 8 by norm_num] at midpoint
  have opposite : turnCharacter (9 / 8) = -turnCharacter (5 / 8) := by
    rw [show (9 / 8 : ℝ) = 5 / 8 + 1 / 2 by norm_num, character_add, character_half,
      mul_neg_one]
  refine ⟨midpoint, ?_⟩
  rw [midpoint, opposite, neg_div]
  refine ⟨rfl, ?_⟩
  intro eq
  have nonzero : turnCharacter (5 / 8) / (Real.pi : ℂ) ≠ 0 :=
    div_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  apply nonzero
  linear_combination -(1 / 2 : ℂ) * eq

/-- The imaginary part of the physical seam segment equals the report's sine integral. -/
theorem seam_sine_integral {len : ℝ} (period : 0 < len) :
    (Trace.segment (2 * Real.pi / len) (len * (7 / 8)) (len * (1 / 2))).im =
      len * Real.sqrt 2 / (2 * Real.pi) := by
  have segment_eq := segment_ofTurns period 1 (7 / 8) (1 / 2)
  rw [Int.cast_one, mul_one, seam_midpoint_control.1] at segment_eq
  have lifted : turnCharacter (9 / 8) = turnCharacter (1 / 8) := by
    rw [show (9 / 8 : ℝ) = 1 / 8 + (1 : ℤ) by norm_num, turnCharacter_add_int]
  rw [segment_eq, lifted, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.div_ofReal_im, turnCharacter, phase,
    Complex.exp_ofReal_mul_I_im, show 2 * Real.pi * (1 / 8) = Real.pi / 4 by ring,
    Real.sin_pi_div_four]
  ring

end

end Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.endpoint_zero_frequency'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.endpoint_zero_frequency

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.segment_nonzero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.segment_nonzero

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.segment_ofTurns'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.segment_ofTurns

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.endpoint_eq_segment'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.endpoint_eq_segment

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.patchIntegral_ofTurns'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.patchIntegral_ofTurns

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.turnCharacter_add_int'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.turnCharacter_add_int

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.endpoint_add_int'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.endpoint_add_int

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.endpoint_split'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.endpoint_split

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.endpoint_split_at_int'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.endpoint_split_at_int

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.patchIntegral_add_int'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.patchIntegral_add_int

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.endpoint_zero_of_integer_span'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.endpoint_zero_of_integer_span

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.endpoint_full_turn'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.endpoint_full_turn

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.patchIntegral_full_tangent'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.patchIntegral_full_tangent

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.endpoint_odd_half_turn'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.endpoint_odd_half_turn

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.half_turn_frequency_alias'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.half_turn_frequency_alias

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.seam_midpoint_control'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.seam_midpoint_control

/-- info: 'Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.seam_sine_integral'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.AbsolutePatchEndpoint.seam_sine_integral
