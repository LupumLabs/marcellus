import Navier.FreeSurfaceResponse.ResidualMoments

/-! Rational polynomial assembly for the exact physical residual fields.
Original finite words can enter through their dyadic values; no rounded
operator matrix occurs in these formulas. χ is the velocity shape ζ′. -/

namespace Navier.FreeSurfaceResponse.ResidualPolynomial

open Polynomial Navier.Semantics FreeSurfaceVertical FreeSurfacePrimitive
open FreeSurfacePolynomialDenotation FreeSurfaceModeFamily ResidualPath
open scoped RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

structure RationalParameters where
  depth : ℚ
  density : ℚ
  viscosity : ℚ
  gravity : ℚ
  surfaceTension : ℚ
  fundamental : ℚ
  depth_pos : 0 < depth
  density_pos : 0 < density
  viscosity_pos : 0 < viscosity
  gravity_pos : 0 < gravity
  surfaceTension_pos : 0 < surfaceTension
  fundamental_pos : 0 < fundamental

def RationalParameters.parameters (r : RationalParameters) : Parameters where
  physical :=
    ⟨{depth := r.depth, density := r.density, viscosity := r.viscosity,
      gravity := r.gravity, surfaceTension := r.surfaceTension},
      {depth := by change 0 < (r.depth : ℝ); exact_mod_cast r.depth_pos,
       density := by change 0 < (r.density : ℝ); exact_mod_cast r.density_pos,
       viscosity := by change 0 < (r.viscosity : ℝ); exact_mod_cast r.viscosity_pos,
       gravity := by change 0 < (r.gravity : ℝ); exact_mod_cast r.gravity_pos,
       surfaceTension := by change 0 < (r.surfaceTension : ℝ); exact_mod_cast r.surfaceTension_pos}⟩
  fundamental := r.fundamental
  fundamental_pos := by exact_mod_cast r.fundamental_pos

def RationalParameters.lambda (r : RationalParameters) (k : Frequency) : ℚ :=
  r.fundamental^2*((k.wavevector 0 : ℚ)^2+(k.wavevector 1 : ℚ)^2)

def RationalParameters.restoring (r : RationalParameters) (k : Frequency) : ℚ :=
  r.density*r.gravity+r.surfaceTension*r.lambda k

theorem RationalParameters.lambda_cast (r : RationalParameters) (k : Frequency) :
    (r.lambda k : ℝ) = r.parameters.waveSquare k := by
  simp [RationalParameters.lambda, Parameters.waveSquare,
    RationalParameters.parameters, FreeSurfaceModeFamily.waveSquare]

theorem RationalParameters.restoring_cast (r : RationalParameters) (k : Frequency) :
    (r.restoring k : ℝ) = r.parameters.restoring k := by
  simp [RationalParameters.restoring, Parameters.restoring,
    RationalParameters.parameters, r.lambda_cast]

theorem rational_polynomialL2 (q : Polynomial ℚ) : rational q = polynomialL2 q := rfl

theorem rational_C (a : ℚ) : rational (C a) = (a : ℝ) • one := by
  rw [rational, Polynomial.map_C]
  exact toL2_C a

theorem rational_one : rational 1 = one := by
  simpa only [Polynomial.C_1, Rat.cast_one, one_smul] using rational_C 1

def poloidal (r : RationalParameters) (k : Frequency) (w rate : Polynomial ℚ)
    (restoringMinusNormal turnedShear : ℚ) : Polynomial ℚ :=
  (r.density*r.depth) • backwardRat (backwardRat rate) +
    (r.density/(r.lambda k*r.depth)) • backwardRat rate.derivative +
    (4*r.viscosity/r.depth) • backwardRat w.derivative +
    (r.viscosity/(r.lambda k*r.depth^3)) •
      ((w.derivative.derivative+(r.lambda k*r.depth^2) • w) +
        (r.lambda k*r.depth^2) •
          backwardRat (backwardRat (w.derivative.derivative+(r.lambda k*r.depth^2) • w))) +
    restoringMinusNormal • backwardRat 1 +
    C (turnedShear/(r.lambda k*r.depth))

def transverse (r : RationalParameters) (k : Frequency) (potential rate : Polynomial ℚ)
    (shear : ℚ) : Polynomial ℚ :=
  (r.density*r.depth*r.lambda k) • backwardRat rate.derivative +
    (r.viscosity*r.lambda k/r.depth) • potential.derivative.derivative +
    (r.viscosity*r.depth*r.lambda k^2) • backwardRat potential.derivative - C shear

/-- Native χ is a velocity shape. Its potential ζ is kept distinct. -/
def transverseVelocity (r : RationalParameters) (k : Frequency) (chi rateChi : Polynomial ℚ)
    (shear : ℚ) : Polynomial ℚ :=
  (r.density*r.depth*r.lambda k) • backwardRat rateChi +
    (r.viscosity*r.lambda k/r.depth) • chi.derivative +
    (r.viscosity*r.depth*r.lambda k^2) • backwardRat chi - C shear

theorem transverse_potential_contact (r : RationalParameters) (k : Frequency)
    (potential rate : Polynomial ℚ) (s : ℚ) :
    transverse r k potential rate s =
      transverseVelocity r k potential.derivative rate.derivative s := rfl

def kinematic (heightRate : ℚ) (w : Polynomial ℚ) : ℚ := heightRate-w.eval 1

theorem poloidal_denotes (r : RationalParameters) (k : Frequency)
    (w rate : ClampedPolynomial) (z s : ℚ) :
    rational (poloidal r k w.polynomial rate.polynomial z s) =
      poloidalField r.parameters k w.profile rate.profile z s := by
  simp only [poloidal, rational_add, rational_smul, rational_C, ← Kstar_rational,
    Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, r.lambda_cast,
    poloidalField]
  rw [rational_one]
  simp only [rational_polynomialL2, ClampedPolynomial.valueL2,
    ClampedPolynomial.slopeL2, ClampedPolynomial.secondL2, RationalParameters.parameters]

theorem transverse_denotes (r : RationalParameters) (k : Frequency)
    (potential rate : ClampedPolynomial) (s : ℚ) :
    rational (transverse r k potential.polynomial rate.polynomial s) =
      transverseField r.parameters k potential.profile rate.profile s := by
  simp only [transverse, rational_add, rational_sub, rational_smul, rational_C,
    ← Kstar_rational, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, r.lambda_cast, transverseField]
  simp only [rational_polynomialL2, ClampedPolynomial.slopeL2,
    ClampedPolynomial.secondL2, RationalParameters.parameters]

theorem kinematic_denotes (heightRate : ℚ) (w : ClampedPolynomial) :
    (kinematic heightRate w.polynomial : ℝ) = (heightRate : ℝ)-w.profile.top := by
  simp only [kinematic, Rat.cast_sub, ClampedPolynomial.profile, Profile.top, realPolynomial]
  congr 1
  rw [Polynomial.eval_map, Polynomial.eval₂_at_one]
  rfl

/-- Primitive coefficients used by the integer implementation, before common
denominators are cleared. This is the full polynomial, not sampled values. -/
theorem backward_coefficients (q : Polynomial ℚ) (n : ℕ) :
    (backwardRat q).coeff n =
      (if n = 0 then (forwardRat q).eval 1 else 0) -
        (forwardRat q).coeff n := by
  simp [backwardRat, Polynomial.coeff_sub, Polynomial.coeff_C]

theorem forward_constant (q : Polynomial ℚ) : (forwardRat q).coeff 0 = 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [forwardRat_add, hp, hq]
  | monomial n a => simp [forwardRat_monomial]

theorem forward_coefficient (q : Polynomial ℚ) (n : ℕ) :
    (forwardRat q).coeff (n+1) = q.coeff n/(n+1) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [forwardRat_add, hp, hq, add_div]
  | monomial j a =>
    simp only [forwardRat_monomial, Polynomial.coeff_monomial, Nat.add_right_cancel_iff]
    split_ifs with eq
    · subst j
      rfl
    · simp

/-- J does not require a hidden tail: its new constant is the whole original
polynomial moment, and every other coefficient is the signed primitive. -/
theorem backward_constant (q : Polynomial ℚ) :
    (backwardRat q).coeff 0 = moment q := by
  rw [backward_coefficients, if_pos rfl, forward_constant, sub_zero]
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [forwardRat_add, FreeSurfacePolynomial.moment_add, hp, hq]
  | monomial n a => simp [forwardRat_monomial, moment_monomial]

theorem backward_coefficient (q : Polynomial ℚ) (n : ℕ) :
    (backwardRat q).coeff (n+1) = -q.coeff n/(n+1) := by
  rw [backward_coefficients, if_neg (by omega), forward_coefficient]
  ring

theorem backward_degree (q : Polynomial ℚ) (n : ℕ) (bound : q.natDegree ≤ n) :
    (backwardRat q).natDegree ≤ n+1 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i above
  cases i with
  | zero => omega
  | succ i =>
    rw [backward_coefficient, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

theorem backward_add (p q : Polynomial ℚ) : backwardRat (p+q) = backwardRat p+backwardRat q := by
  simp only [backwardRat, forwardRat_add, Polynomial.eval_add, map_add]
  abel

def secondMoment (q : Polynomial ℚ) : ℚ := q.sum (fun n a => a/(n+2))

theorem secondMoment_add (p q : Polynomial ℚ) :
    secondMoment (p+q) = secondMoment p+secondMoment q := by
  exact Polynomial.sum_add_index p q _ (by simp) (by intros; simp [add_div])

theorem twice_backward_constant (q : Polynomial ℚ) :
    (backwardRat (backwardRat q)).coeff 0 = secondMoment q := by
  rw [backward_constant]
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [backward_add, FreeSurfacePolynomial.moment_add, secondMoment_add, hp, hq]
  | monomial n a =>
    simp only [backwardRat, forwardRat_monomial, Polynomial.eval_monomial, one_pow, mul_one,
      moment_sub, moment_C, moment_monomial]
    simp only [secondMoment, Polynomial.sum_monomial_index, zero_div]
    push_cast
    field_simp
    ring

theorem twice_backward_linear (q : Polynomial ℚ) :
    (backwardRat (backwardRat q)).coeff 1 = -moment q := by
  simpa only [Nat.zero_add, Nat.cast_zero, zero_add, div_one, backward_constant] using
    backward_coefficient (backwardRat q) 0

theorem twice_backward_coefficient (q : Polynomial ℚ) (n : ℕ) :
    (backwardRat (backwardRat q)).coeff (n+2) = q.coeff n/((n+1)*(n+2)) := by
  rw [show n+2 = (n+1)+1 by omega, backward_coefficient, backward_coefficient]
  push_cast
  simp only [div_mul_eq_div_div]
  ring

private theorem smul_degree (a : ℚ) (q : Polynomial ℚ) (n : ℕ) (h : q.natDegree ≤ n) :
    (a • q).natDegree ≤ n := (Polynomial.natDegree_smul_le a q).trans h

private theorem derivative_degree (q : Polynomial ℚ) (n : ℕ) (h : q.natDegree ≤ n) :
    q.derivative.natDegree ≤ n := (Polynomial.natDegree_derivative_le q).trans (by omega)

/-- The implemented12 spatial slots contain the whole poloidal field. -/
theorem poloidal_degree (r : RationalParameters) (k : Frequency)
    (w rate : Polynomial ℚ) (z s : ℚ) (hw : w.natDegree ≤ 9) (hr : rate.natDegree ≤ 9) :
    (poloidal r k w rate z s).natDegree ≤ 11 := by
  have jr : (backwardRat (backwardRat rate)).natDegree ≤ 11 := by
    exact backward_degree _ 10 (backward_degree _ 9 hr)
  have jrd : (backwardRat rate.derivative).natDegree ≤ 11 :=
    (backward_degree _ 9 (derivative_degree _ 9 hr)).trans (by decide)
  have jwd : (backwardRat w.derivative).natDegree ≤ 11 :=
    (backward_degree _ 9 (derivative_degree _ 9 hw)).trans (by decide)
  let u := w.derivative.derivative+(r.lambda k*r.depth^2) • w
  have hu : u.natDegree ≤ 9 := Polynomial.natDegree_add_le_of_degree_le
    (derivative_degree _ 9 (derivative_degree _ 9 hw)) (smul_degree _ _ 9 hw)
  have jju : (backwardRat (backwardRat u)).natDegree ≤ 11 :=
    backward_degree _ 10 (backward_degree _ 9 hu)
  have combined : (u+(r.lambda k*r.depth^2) • backwardRat (backwardRat u)).natDegree ≤ 11 :=
    Polynomial.natDegree_add_le_of_degree_le (hu.trans (by decide)) (smul_degree _ _ 11 jju)
  have oneBound : (backwardRat (1 : Polynomial ℚ)).natDegree ≤ 11 :=
    (backward_degree _ 0 (by simp)).trans (by decide)
  unfold poloidal
  exact Polynomial.natDegree_add_le_of_degree_le
    (Polynomial.natDegree_add_le_of_degree_le
      (Polynomial.natDegree_add_le_of_degree_le
        (Polynomial.natDegree_add_le_of_degree_le
          (Polynomial.natDegree_add_le_of_degree_le (smul_degree _ _ 11 jr) (smul_degree _ _ 11 jrd))
          (smul_degree _ _ 11 jwd)) (smul_degree _ _ 11 combined)) (smul_degree _ _ 11 oneBound))
    (by simp)

/-- The implemented10 spatial slots contain the whole transverse field. -/
theorem transverseVelocity_degree (r : RationalParameters) (k : Frequency)
    (chi rateChi : Polynomial ℚ) (s : ℚ) (hc : chi.natDegree ≤ 8) (hr : rateChi.natDegree ≤ 8) :
    (transverseVelocity r k chi rateChi s).natDegree ≤ 9 := by
  have jrate := backward_degree rateChi 8 hr
  have jchi := backward_degree chi 8 hc
  have dchi : chi.derivative.natDegree ≤ 9 := (derivative_degree _ 8 hc).trans (by decide)
  unfold transverseVelocity
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le
    (Polynomial.natDegree_add_le_of_degree_le
      (Polynomial.natDegree_add_le_of_degree_le (smul_degree _ _ 9 jrate) (smul_degree _ _ 9 dchi))
      (smul_degree _ _ 9 jchi)) (by simp))

end
end Navier.FreeSurfaceResponse.ResidualPolynomial
