import Navier.FreeSurfaceResponseCurl.Projection.EnergyMoments
import Navier.FreeSurfaceResponseCurl.Projection.LoadRetained
import Navier.FreeSurfaceResponseCurl.Transport.Controls
import Navier.Semantics.FreeSurfacePolynomialDenotation

/-! One wind endpoint field represented in two different active spaces. -/

namespace Navier.FreeSurfaceResponseCurl.Projection.Controls

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics
open Navier.FreeSurfaceResponseDetail (Sector)
open Stretching FreeSurfacePolynomialDenotation
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192

noncomputable section

def controlOrder (enriched : Bool) : Order
  | .poloidal => 2
  | .transverse => if enriched then 2 else 1

/-- The extra transverse coefficient vanishes at the common starting field. -/
def controlInput : Rate
  | .poloidal => ![0, 0, ![![1, 2, 0, 0, 0, 0, 0, 0], 0]]
  | .transverse =>
    let row : Fin 2 → Fin 8 → ℚ := ![![1, 0, 0, 0, 0, 0, 0, 0], 0]
    ![row, row, 0]

def poloidalInput : RatModes := ![0, 0, ![C 2 * X ^ 3 - X ^ 2, 0]]

def transverseInput : RatModes := ![![X, 0], ![X, 0], 0]

theorem shape_poloidal_zero : shapeQ .poloidal 0 = X ^ 2 := first_shapes.1

theorem shape_poloidal_one : shapeQ .poloidal 1 = X ^ 3 - X ^ 2 := first_shapes.2.1

theorem shape_transverse_zero : shapeQ .transverse 0 = X := first_shapes.2.2

theorem shape_transverse_one : shapeQ .transverse 1 = X ^ 2 - X := by
  norm_num [shapeQ, transversePotential, doublePrimitiveProfile, doublePrimitive, legendreCoefficients,
    Fin.sum_univ_succ, ← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, ← Polynomial.C_mul]
  ring

theorem activeProfile_poloidalInput (enriched : Bool) :
    activeProfile (controlOrder enriched) controlInput .poloidal = poloidalInput := by
  funext m ph
  fin_cases m <;> fin_cases ph <;>
    norm_num [activeProfile, controlOrder, controlInput, poloidalInput, Fin.sum_univ_succ,
      shape_poloidal_zero, shape_poloidal_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Polynomial.C_ofNat]
  ring

theorem activeProfile_transverseInput (enriched : Bool) :
    activeProfile (controlOrder enriched) controlInput .transverse = transverseInput := by
  funext m ph
  cases enriched <;> fin_cases m <;> fin_cases ph <;>
    norm_num [activeProfile, controlOrder, controlInput, transverseInput, Fin.sum_univ_succ,
      shape_transverse_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

def controlVelocity (p : Parameters) : Transport.SlabVelocity :=
  physicalVelocity p (realProfiles poloidalInput) (realProfiles transverseInput)

theorem controlVelocity_eq (p : Parameters) :
    controlVelocity p = Transport.Controls.velocity p 1 2 := by
  have w : realProfiles poloidalInput = Transport.Controls.poloidalModes 1 2 := by
    funext m ph
    fin_cases m <;> fin_cases ph <;>
      norm_num [realProfiles, poloidalInput, Transport.Controls.poloidalModes, Transport.Controls.profile_eq,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Polynomial.C_ofNat]
    ring
  have b : realProfiles transverseInput = Transport.Controls.transverseModes := by
    funext m ph
    fin_cases m <;> fin_cases ph <;>
      simp [realProfiles, transverseInput, Transport.Controls.transverseModes, first_shapes.2.2,
        Navier.FreeSurfaceResponse.realPolynomial, Matrix.cons_val_two, Matrix.tail_cons]
  rw [controlVelocity, Transport.Controls.velocity, w, b]

/-- In either sector the second active shape is the difference of the two monomials. -/
private def shapeRates (a b : ℚ) (i : Fin 8) : ℚ :=
  if i = 0 then a + b else if i = 1 then b else 0

private def transverseLinear (enriched : Bool) : ℚ := if enriched then -12 / 5 else 21 / 10

private def transverseQuadratic (enriched : Bool) : ℚ := if enriched then 6 else 0

/-- Rational Galerkin velocity in the basis, before division by `√2`. -/
def controlRate (enriched : Bool) : Rate
  | .poloidal => ![![0, shapeRates (-67149 / 22190) (12709 / 3170)],
      ![0, shapeRates (3492 / 80395) (10282 / 11485)], ![shapeRates (-360 / 133) (84 / 19), 0]]
  | .transverse => ![![shapeRates (-4 / 5 * transverseLinear enriched)
      (-4 / 5 * transverseQuadratic enriched), 0],
      ![shapeRates (-1 / 5 * transverseLinear enriched) (-1 / 5 * transverseQuadratic enriched), 0],
      ![0, if enriched then shapeRates 0 (6 / 5) else shapeRates (9 / 10) 0]]

private def poloidalMonomials (a b : ℚ) : Polynomial ℚ := monomial 2 a + monomial 3 b

private def transverseMonomials (a b : ℚ) : Polynomial ℚ := monomial 1 a + monomial 2 b

def poloidalKick : RatModes := ![![0, poloidalMonomials (-67149 / 22190) (12709 / 3170)],
  ![0, poloidalMonomials (3492 / 80395) (10282 / 11485)], ![poloidalMonomials (-360 / 133) (84 / 19), 0]]

def transverseKick (enriched : Bool) : RatModes :=
  ![![transverseMonomials (-4 / 5 * transverseLinear enriched) (-4 / 5 * transverseQuadratic enriched), 0],
    ![transverseMonomials (-1 / 5 * transverseLinear enriched) (-1 / 5 * transverseQuadratic enriched), 0],
    ![0, if enriched then transverseMonomials 0 (6 / 5) else transverseMonomials (9 / 10) 0]]

private theorem from_shapeRates (a b : ℚ) (n : ℕ) :
    C (a + b) * X ^ n + C b * (X ^ (n + 1) - X ^ n) = monomial n a + monomial (n + 1) b := by
  simp only [map_add, ← Polynomial.C_mul_X_pow_eq_monomial]
  ring

private theorem from_poloidalRates (a b : ℚ) :
    C (a + b) * X ^ 2 + C b * (X ^ 3 - X ^ 2) = poloidalMonomials a b :=
  from_shapeRates a b 2

private theorem from_transverseRates (a b : ℚ) :
    C (a + b) * X + C b * (X ^ 2 - X) = transverseMonomials a b := by
  simpa [transverseMonomials] using from_shapeRates a b 1

theorem activeProfile_poloidalKick (enriched : Bool) :
    activeProfile (controlOrder enriched) (controlRate enriched) .poloidal = poloidalKick := by
  funext m ph
  fin_cases m <;> fin_cases ph <;>
    simp [-map_add, activeProfile, controlOrder, controlRate, shapeRates, poloidalKick,
      Fin.sum_univ_succ, shape_poloidal_zero, shape_poloidal_one, from_poloidalRates,
      Matrix.cons_val_two, Matrix.tail_cons]

theorem activeProfile_transverseKick (enriched : Bool) :
    activeProfile (controlOrder enriched) (controlRate enriched) .transverse = transverseKick enriched := by
  funext m ph
  cases enriched <;> fin_cases m <;> fin_cases ph <;>
    simp [-map_add, -map_mul, activeProfile, controlOrder, controlRate, shapeRates, transverseKick,
      transverseMonomials, transverseLinear, transverseQuadratic, Fin.sum_univ_succ, shape_transverse_zero,
      shape_transverse_one, from_transverseRates, Matrix.cons_val_two, Matrix.tail_cons,
      ← Polynomial.C_mul_X_pow_eq_monomial]
  ring

private theorem lastCases_zero {α : Type*} (z : α) (horizontal : Fin 2 → α) :
    Fin.lastCases z horizontal (0 : Fin 3) = horizontal 0 := rfl

private theorem lastCases_one {α : Type*} (z : α) (horizontal : Fin 2 → α) :
    Fin.lastCases z horizontal (1 : Fin 3) = horizontal 1 := rfl

private theorem lastCases_two {α : Type*} (z : α) (horizontal : Fin 2 → α) :
    Fin.lastCases z horizontal (2 : Fin 3) = z := rfl

private theorem X_power_monomial (n : ℕ) : (X : Polynomial ℚ) ^ n = monomial n 1 := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul]

private theorem X_monomial : (X : Polynomial ℚ) = monomial 1 1 := by
  simpa using X_power_monomial 1

private theorem numeral_mul_monomial (n : ℕ) [n.AtLeastTwo] (i : ℕ) (a : ℚ) :
    (ofNat(n) : Polynomial ℚ) * monomial i a = monomial i (ofNat(n) * a) := by
  rw [← Polynomial.C_ofNat, Polynomial.C_mul_monomial]

private theorem monomial_mul_numeral (n : ℕ) [n.AtLeastTwo] (i : ℕ) (a : ℚ) :
    monomial i a * (ofNat(n) : Polynomial ℚ) = monomial i (a * ofNat(n)) := by
  rw [← Polynomial.C_ofNat, Polynomial.monomial_mul_C]

local macro "reduce_control_polynomials" : tactic =>
  `(tactic| norm_num [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, lastCases_zero, lastCases_one, lastCases_two,
    curlPolynomials, gradientPolynomials, velocityPolynomials, scaledGradientEntry, scaledVelocityEntry,
    curlEntry, quarterTurn, waveQ, squareQ, integerWave, Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Polynomial.derivative_monomial])

local macro "reduce_control_moments" : tactic =>
  `(tactic| norm_num [X_power_monomial, X_monomial, add_mul, mul_add, sub_mul, mul_sub, Polynomial.monomial_mul_monomial,
    Polynomial.C_mul_monomial, Polynomial.monomial_mul_C, numeral_mul_monomial, monomial_mul_numeral, ← Polynomial.C_mul,
    FreeSurfacePolynomial.moment_add, moment_sub, moment_neg, moment_monomial, moment_C, moment_zero])

def controlMixedCurl (enriched : Bool) : ℚ := if enriched then -4352 / 3325 else 3628 / 3325

def controlSquaredCurl (enriched : Bool) : ℚ :=
  if enriched then 3247634188244559709751 / 23446812227823722500
  else 2707982358008968912691 / 23446812227823722500

set_option maxHeartbeats 4500000 in
/-- The mixed curl numerators and the full quadratic curl norm use every component. -/
theorem control_curl_moments (enriched : Bool) :
    curlMoment 1 1 poloidalInput transverseInput poloidalKick (transverseKick enriched) = controlMixedCurl enriched ∧
    curlMoment 1 1 poloidalKick (transverseKick enriched) poloidalKick (transverseKick enriched) =
      controlSquaredCurl enriched := by
  cases enriched <;> constructor <;>
    simp only [curlMoment, modalPairMoment, controlMixedCurl, controlSquaredCurl,
      poloidalInput, transverseInput, poloidalKick, transverseKick,
      poloidalMonomials, transverseMonomials, transverseLinear, transverseQuadratic, Bool.false_eq_true,
      ↓reduceIte, Fin.sum_univ_three, Fin.sum_univ_two] <;>
    reduce_control_polynomials <;> reduce_control_moments

theorem basisLoad_at_mode (h k₀ : ℚ) (w b : RatModes) (s : Sector) (m : Fin 3)
    (ph : Fin 2) (i : Fin 8) :
    basisLoad h k₀ w b s m ph i = FreeSurfacePolynomial.moment (∑ a, ∑ q,
      retainedForce (velocityPolynomials h k₀ w b) (gradientPolynomials h k₀ w b) m a q *
      velocityPolynomials h k₀ (basisProfile s .poloidal m ph i) (basisProfile s .transverse m ph i) m a q) := by
  rw [basisLoad_retainedForce, modalPairMoment]
  apply congrArg FreeSurfacePolynomial.moment
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_eq_single m (fun n _ different => ?_) (by simp)
  refine Finset.sum_eq_zero fun q _ => ?_
  have poloidalZero (phase : Fin 2) : basisProfile s .poloidal m ph i n phase = 0 := by
    simp [basisProfile, different]
  have transverseZero (phase : Fin 2) : basisProfile s .transverse m ph i n phase = 0 := by
    simp [basisProfile, different]
  suffices velocityPolynomials h k₀ (basisProfile s .poloidal m ph i)
      (basisProfile s .transverse m ph i) n a q = 0 by rw [this, mul_zero]
  refine Fin.lastCases ?_ (fun j => ?_) a
  · simp only [velocityPolynomials, scaledVelocityEntry, Fin.lastCases_last, poloidalZero]
  · rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;>
      simp only [velocityPolynomials, scaledVelocityEntry, Fin.lastCases_castSucc, quarterTurn,
        Matrix.cons_val_zero, Matrix.cons_val_one, poloidalZero, transverseZero,
        Polynomial.derivative_zero, neg_zero, mul_zero, add_zero]

set_option maxHeartbeats 4500000 in
/-- Each active Galerkin row is satisfied by the exact rational rates. -/
theorem control_matrix_residual (enriched : Bool) (s : Sector) (m : Fin 3) (ph : Fin 2) (i : Fin 8)
    (active : i.val < controlOrder enriched s) :
    matrixApply 1 1 (controlOrder enriched) (controlRate enriched) s m ph i =
      basisLoad 1 1 poloidalInput transverseInput s m ph i := by
  have hi : i = 0 ∨ i = 1 := by
    have h : i.val < 2 := by
      cases enriched <;> cases s <;> simp [controlOrder] at active <;> omega
    omega
  rcases hi with rfl | rfl <;> cases enriched <;> cases s <;> fin_cases m <;> fin_cases ph <;>
    norm_num [controlOrder] at active
  all_goals
    rw [basisLoad_at_mode]
    simp (disch := decide) only [matrixApply, gramEntry, controlRate, controlOrder,
      poloidalInput, transverseInput, transverseLinear, transverseQuadratic, Fin.sum_univ_succ,
      Bool.false_eq_true, ↓reduceIte, shape_poloidal_zero, shape_poloidal_one, shape_transverse_zero,
      shape_transverse_one, velocityPolynomials, scaledVelocityEntry,
      lastCases_zero, quarterTurn, waveQ, squareQ, integerWave,
      basisProfile, Matrix.cons_val_zero, if_pos, if_neg]
  all_goals norm_num [shapeRates, shape_poloidal_one, shape_transverse_one]
  all_goals simp (disch := decide) only [retainedForce, retainedProduct, otherModes, if_pos, if_neg]
  all_goals reduce_control_polynomials
  all_goals reduce_control_moments

end
end Navier.FreeSurfaceResponseCurl.Projection.Controls
