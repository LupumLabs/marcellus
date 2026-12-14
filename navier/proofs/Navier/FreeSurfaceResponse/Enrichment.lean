import Navier.FreeSurfaceResponse.Basis

/-! The bounded integrated-Legendre family used by the native proposer.
All shapes are rational polynomials; higher shapes preserve the two top traces.
No approximation rate or target fidelity follows from these identities. -/

namespace Navier.FreeSurfaceResponse

open Polynomial Navier.Semantics FreeSurfaceVertical
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def legendreCoefficients : Fin 8 → Fin 8 → ℚ :=
  ![![1,0,0,0,0,0,0,0], ![-1,2,0,0,0,0,0,0], ![1,-6,6,0,0,0,0,0],
    ![-1,12,-30,20,0,0,0,0], ![1,-20,90,-140,70,0,0,0],
    ![-1,30,-210,560,-630,252,0,0], ![1,-42,420,-1680,3150,-2772,924,0],
    ![-1,56,-756,4200,-11550,16632,-12012,3432]]

def doublePrimitive (coefficients : Fin 8 → ℚ) : Polynomial ℚ :=
  ∑ j, monomial (j.val+2) (coefficients j / ((j.val+1)*(j.val+2)))

def doublePrimitiveProfile (coefficients : Fin 8 → ℚ) : ClampedPolynomial :=
  ⟨doublePrimitive coefficients, by simp [doublePrimitive, Polynomial.eval_finsetSum],
    by simp [doublePrimitive, Polynomial.eval_finsetSum]⟩

def poloidal (i : Fin 8) : ClampedPolynomial :=
  if i = 0 then beta0 else if i = 1 then beta1 else doublePrimitiveProfile (legendreCoefficients i)

def transversePotential (i : Fin 8) : ClampedPolynomial :=
  if i = 0 then ⟨C (1/2)*X^2, by simp, by simp⟩
  else doublePrimitiveProfile (legendreCoefficients i)

theorem first_shapes : (poloidal 0).polynomial = X^2 ∧
    (poloidal 1).polynomial = X^3-X^2 ∧
    (transversePotential 0).polynomial.derivative = X := by
  norm_num [poloidal, transversePotential, beta0, beta1, ← mul_assoc, ← Polynomial.C_mul]

theorem poloidal_traces (i : Fin 8) :
    (poloidal i).profile.top = (if i = 0 then 1 else 0) ∧
    (poloidal i).profile.slope 1 = (if i = 0 then 2 else if i = 1 then 1 else 0) := by
  fin_cases i <;> norm_num [poloidal, beta0, beta1, doublePrimitiveProfile, doublePrimitive,
    legendreCoefficients, ClampedPolynomial.profile, Profile.top, realPolynomial, Fin.sum_univ_succ]

theorem transverse_traces (i : Fin 8) :
    (transversePotential i).profile.slope 1 = (if i = 0 then 1 else 0) := by
  fin_cases i <;> norm_num [transversePotential, doublePrimitiveProfile, doublePrimitive,
    legendreCoefficients, ClampedPolynomial.profile, realPolynomial, Fin.sum_univ_succ]

theorem independent_top_traces (normal slope : ℝ) :
    ∃ E D : ℝ, E = normal ∧ 2*E+D = slope :=
  ⟨normal, slope-2*normal, rfl, by ring⟩

end
end Navier.FreeSurfaceResponse
