import Navier.FreeSurfaceResponseCurl.Continuation.Enstrophy
import Navier.FreeSurfaceResponseCurl.Projection.ControlsProfiles

/-! An exact two-shear control in the same velocity basis and triad. -/

namespace Navier.FreeSurfaceResponseCurl.Continuation.Controls

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics
open Navier.FreeSurfaceResponseDetail (Sector)
open Projection Projection.Controls Stretching FreeSurfacePolynomialDenotation
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192

noncomputable section

def controlOrder : Order := Projection.Controls.controlOrder false

def shearPair (a b : ℚ) : Rate
  | .poloidal => 0
  | .transverse => fun m ph i => if ph = 0 ∧ i = 0 then ![a, b, 0] m else 0

def shearPairRate (a b : ℚ) : Rate := fun s m ph i =>
  if m = 2 then
    match s with
    | .poloidal =>
      if ph = 0 then
        if i = 0 then (12 / 7) * a * b else if i = 1 then (84 / 19) * a * b else 0
      else 0
    | .transverse => if ph = 1 ∧ i = 0 then (9 / 10) * a * b else 0
  else 0

private theorem poloidal_shearPair (a b : ℚ) : activeProfile controlOrder (shearPair a b) .poloidal = 0 := by
  funext m ph
  simp [activeProfile, shearPair]

private theorem transverse_shearPair (a b : ℚ) :
    activeProfile controlOrder (shearPair a b) .transverse = ![![monomial 1 a, 0], ![monomial 1 b, 0], 0] := by
  funext m ph
  fin_cases m <;> fin_cases ph <;>
    norm_num [activeProfile, controlOrder, Projection.Controls.controlOrder, shearPair,
      shape_transverse_zero, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.tail_cons, C_mul_X_eq_monomial]

private theorem lastCases_zero {α : Type*} (z : α) (horizontal : Fin 2 → α) :
    Fin.lastCases z horizontal (0 : Fin 3) = horizontal 0 := rfl

private theorem lastCases_one {α : Type*} (z : α) (horizontal : Fin 2 → α) :
    Fin.lastCases z horizontal (1 : Fin 3) = horizontal 1 := rfl

private theorem lastCases_two {α : Type*} (z : α) (horizontal : Fin 2 → α) :
    Fin.lastCases z horizontal (2 : Fin 3) = z := rfl

private theorem X_eq_monomial : (X : Polynomial ℚ) = monomial 1 1 := by
  simpa using Polynomial.X_pow_eq_monomial (R := ℚ) 1

private theorem numeral_mul_monomial (n : ℕ) [n.AtLeastTwo] (i : ℕ) (a : ℚ) :
    (ofNat(n) : Polynomial ℚ) * monomial i a = monomial i (ofNat(n) * a) := by
  rw [← Polynomial.C_ofNat, Polynomial.C_mul_monomial]

private theorem monomial_mul_numeral (n : ℕ) [n.AtLeastTwo] (i : ℕ) (a : ℚ) :
    monomial i a * (ofNat(n) : Polynomial ℚ) = monomial i (a * ofNat(n)) := by
  rw [← Polynomial.C_ofNat, Polynomial.monomial_mul_C]

private theorem numeral_mul_C (n : ℕ) [n.AtLeastTwo] (a : ℚ) :
    (ofNat(n) : Polynomial ℚ) * C a = C (ofNat(n) * a) := by
  rw [← Polynomial.C_ofNat, Polynomial.C_mul]

private theorem C_mul_numeral (n : ℕ) [n.AtLeastTwo] (a : ℚ) :
    C a * (ofNat(n) : Polynomial ℚ) = C (a * ofNat(n)) := by
  rw [← Polynomial.C_ofNat, Polynomial.C_mul]

private theorem moment_numeral (n : ℕ) [n.AtLeastTwo] :
    FreeSurfacePolynomial.moment (ofNat(n) : Polynomial ℚ) = (ofNat(n) : ℚ) := by
  rw [← Polynomial.C_ofNat, moment_C]

local macro "reduce_modal_entries" : tactic =>
  `(tactic| norm_num [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, lastCases_zero, lastCases_one, lastCases_two,
    curlPolynomials, gradientPolynomials, velocityPolynomials, scaledGradientEntry, scaledVelocityEntry,
    curlEntry, quarterTurn, waveQ, squareQ, integerWave, Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Polynomial.derivative_monomial])

local macro "reduce_rational_moments" : tactic =>
  `(tactic| norm_num [Polynomial.X_pow_eq_monomial, X_eq_monomial,
    add_mul, mul_add, sub_mul, mul_sub, Polynomial.monomial_mul_monomial, Polynomial.C_mul_monomial,
    Polynomial.monomial_mul_C, numeral_mul_monomial, monomial_mul_numeral, ← Polynomial.C_mul,
    numeral_mul_C, C_mul_numeral, FreeSurfacePolynomial.moment_add,
    moment_sub, moment_neg, moment_monomial, moment_C, moment_zero, moment_one, moment_numeral])

set_option maxHeartbeats 3500000 in
/-- Every active row of the rational solve for two transverse shears. The
sum-frequency response has a poloidal component as well as a transverse one. -/
theorem shearPairFits (a b : ℚ) : FitsRate 1 1 controlOrder (shearPair a b) (shearPairRate a b) := by
  intro s m ph i active
  rw [poloidal_shearPair, transverse_shearPair, basisLoad_at_mode]
  have hi : i = 0 ∨ i = 1 := by
    have bound : i.val < 2 := by
      cases s <;> simp [controlOrder, Projection.Controls.controlOrder] at active <;> omega
    omega
  rcases hi with rfl | rfl <;> cases s <;> fin_cases m <;> fin_cases ph <;>
    norm_num [controlOrder, Projection.Controls.controlOrder] at active
  all_goals
    simp (disch := decide) only [matrixApply, gramEntry, controlOrder, Projection.Controls.controlOrder, shearPairRate,
      Fin.sum_univ_succ, if_pos, if_neg, shape_poloidal_zero, shape_poloidal_one, shape_transverse_zero,
      retainedForce, retainedProduct, otherModes, Matrix.cons_val_zero]
  all_goals reduce_modal_entries
  all_goals try simp (disch := decide) [basisProfile, shape_poloidal_zero, shape_poloidal_one, shape_transverse_zero]
  all_goals reduce_modal_entries
  all_goals reduce_rational_moments
  all_goals ring

def mixedShearRates : KickRates := ⟨0, 0, shearPairRate 1 1⟩

theorem mixedShearRates_fits :
    mixedShearRates.Fits 1 1 controlOrder (shearPair 1 0) (shearPair 0 1) := by
  have atZeroRight : shearPairRate 1 0 = 0 := by
    funext s m ph i
    cases s <;> simp [shearPairRate]
  have atZeroLeft : shearPairRate 0 1 = 0 := by
    funext s m ph i
    cases s <;> simp [shearPairRate]
  have addShears : shearPair 1 0 + shearPair 0 1 = shearPair 1 1 := by
    funext s m ph i
    cases s <;> fin_cases m <;> simp [shearPair, Matrix.cons_val_two, Matrix.tail_cons]
  constructor
  · change FitsRate _ _ _ _ 0
    simpa only [atZeroRight] using shearPairFits 1 0
  · change FitsRate _ _ _ _ 0
    simpa only [atZeroLeft] using shearPairFits 0 1
  · change FitsRate _ _ _ _ (shearPairRate 1 1)
    simpa only [addShears] using shearPairFits 1 1

private def rationalAfter : Rate := shearPair 1 0 + durationRate 1 mixedShearRates.rational

private theorem radicalAfter :
    shearPair 0 1 + durationRate 1 mixedShearRates.radical = shearPair 0 1 := by
  funext s m ph i
  norm_num [durationRate, KickRates.radical, mixedShearRates]

private theorem poloidalAfter :
    activeProfile controlOrder rationalAfter .poloidal =
      ![0, 0, ![monomial 2 (-180 / 133) + monomial 3 (42 / 19), 0]] := by
  funext m ph
  fin_cases m <;> fin_cases ph <;>
    simp (disch := decide) [activeProfile, controlOrder, Projection.Controls.controlOrder, Fin.sum_univ_succ,
      rationalAfter, mixedShearRates, shearPair, shearPairRate, durationRate, KickRates.rational,
      shape_poloidal_zero, shape_poloidal_one, Matrix.cons_val_two, Matrix.tail_cons]
  norm_num
  simp only [← Polynomial.C_mul]
  rw [mul_sub, ← add_sub_assoc, add_sub_right_comm, ← sub_mul, ← Polynomial.C_sub]
  norm_num [C_mul_X_pow_eq_monomial]

private theorem transverseAfter :
    activeProfile controlOrder rationalAfter .transverse = ![![monomial 1 1, 0], 0, ![0, monomial 1 (9 / 20)]] := by
  funext m ph
  fin_cases m <;> fin_cases ph <;>
    simp (disch := decide) [activeProfile, controlOrder, Projection.Controls.controlOrder, Fin.sum_univ_succ,
      rationalAfter, mixedShearRates, shearPair, shearPairRate, durationRate, KickRates.rational,
      shape_transverse_zero, Matrix.cons_val_two, Matrix.tail_cons, X_eq_monomial]
  all_goals norm_num [← Polynomial.C_mul, Polynomial.C_mul_monomial]

set_option maxHeartbeats 4500000 in
theorem mixedShear_enstrophies :
    carriedEnstrophy 1 1 controlOrder 1 (shearPair 1 0) (shearPair 0 1) mixedShearRates = ⟨324609 / 50540, 0⟩ ∧
      nativeEnstrophy 1 1 controlOrder (shearPair 1 0) (shearPair 0 1) = ⟨3, 0⟩ := by
  change nativeEnstrophy 1 1 controlOrder rationalAfter
    (shearPair 0 1 + durationRate 1 mixedShearRates.radical) = _ ∧ _
  rw [radicalAfter]
  constructor <;> unfold nativeEnstrophy activeCurlMoment <;> congr 1
  all_goals
    simp only [poloidal_shearPair, transverse_shearPair, poloidalAfter, transverseAfter,
      curlMoment, modalPairMoment]
  all_goals reduce_modal_entries
  all_goals reduce_rational_moments

end
end Navier.FreeSurfaceResponseCurl.Continuation.Controls
