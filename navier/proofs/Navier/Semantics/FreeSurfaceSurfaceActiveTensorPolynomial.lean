import Navier.Semantics.FreeSurfaceSurfaceActiveTensorLayout
import Navier.Semantics.FreeSurfaceSurfaceActiveDegree

/-! Exact 21-coefficient complete tensor. Cubic viscous depth profiles are
reconstructed from physical values; the independently checked auxiliary
profiles retain their six-degree depth support and quadratic time support. -/
namespace Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial
open Set MeasureTheory
open FreeSurfaceSurfaceActiveAlgebra FreeSurfaceSurfaceActiveMoments FreeSurfaceSurfaceActiveWork
open FreeSurfaceSurfaceActiveStress FreeSurfaceSurfaceActiveDegree FreeSurfaceSurfaceActiveTensorLayout
open FreeSurfacePoloidalTriadStress (depthPolynomial)
open FreeSurfacePoloidalTriadAlgebra (f fp fpp)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

def viscousDepth (a : Coeff) (m : Fin 8) (i j : Fin 3) : Fin 7 → ℝ :=
  let v0 := viscousProfile a m i j 0
  let v1 := viscousProfile a m i j 1
  let vn := viscousProfile a m i j (-1)
  let v2 := viscousProfile a m i j 2
  ![v0,v1-vn/3-v2/6-v0/2,(v1+vn-2*v0)/2,(v2-3*v1-vn+3*v0)/6,0,0,0]

theorem viscous_depth_polynomial (a : Coeff) (m : Fin 8) (i j : Fin 3) (r : ℝ) :
    viscousProfile a m i j r=depthPolynomial (viscousDepth a m i j) r := by
  fin_cases m <;> fin_cases i <;> fin_cases j <;>
    simp [viscousDepth,viscousProfile,primaryViscous,cosineEntry,depthPolynomial,
      strainCos,strainSin,gradientCos,gradientSin,depthCos,depthSin,velocityCos,velocitySin,
      FreeSurfacePoloidalTriadConvection.wave,f,fp,fpp,Fin.sum_univ_succ] <;> ring

theorem viscous_affine (a c : Coeff) (m : Fin 8) (i j : Fin 3) (t r : ℝ) :
    viscousProfile (a+t • c) m i j r=viscousProfile a m i j r+t*viscousProfile c m i j r := by
  fin_cases m <;> fin_cases i <;> fin_cases j <;>
    simp [viscousProfile,primaryViscous,cosineEntry,
      strainCos,strainSin,gradientCos,gradientSin,depthCos,depthSin,velocityCos,velocitySin,
      FreeSurfacePoloidalTriadConvection.wave] <;> ring

def viscousPolynomial (a c : Coeff) (m : Fin 8) (i j : Fin 3) :
    FreeSurfacePoloidalTriadTensorPolynomial.Polynomial := ![viscousDepth a m i j,viscousDepth c m i j,0]

theorem evaluate_linear_depth (p q : Fin 7 → ℝ) (t r : ℝ) :
    FreeSurfacePoloidalTriadTensorPolynomial.evaluate ![p,q,0] t r=
      depthPolynomial p r+t*depthPolynomial q r := by
  simp [FreeSurfacePoloidalTriadTensorPolynomial.evaluate,depthPolynomial,Fin.sum_univ_succ]
  ring
theorem viscousPolynomial_meaning (a c : Coeff) (m : Fin 8) (i j : Fin 3) (t r : ℝ) :
    FreeSurfacePoloidalTriadTensorPolynomial.evaluate (viscousPolynomial a c m i j) t r=
      viscousProfile (a+t • c) m i j r := by
  rw [viscousPolynomial,evaluate_linear_depth,←viscous_depth_polynomial,←viscous_depth_polynomial,viscous_affine]

def coefficients (a b c : Coeff) (z v w n : Height) (s : Shear)
    (i j : Fin 3) : Mode → FreeSurfacePoloidalTriadTensorPolynomial.Polynomial
  | none => profilePolynomial a b c z v w n s i j none
  | some m => viscousPolynomial a c m i j+profilePolynomial a b c z v w n s i j (some m)

theorem coefficients_meaning (a b c : Coeff) (z v w n : Height) (s : Shear)
    (i j : Fin 3) (m : Mode) (t r : ℝ) :
    FreeSurfacePoloidalTriadTensorPolynomial.evaluate (coefficients a b c z v w n s i j m) t r=
      tensorProfile (a+t • c) b (z+t • v+t^2 • w) n s i j m r := by
  cases m <;> simp only [coefficients,tensorProfile,
    FreeSurfacePoloidalTriadTensorPolynomial.evaluate_add,viscousPolynomial_meaning,profilePolynomial_meaning]

theorem coefficient_count : Fintype.card (Fin 3×Fin 7)=21 := by decide
theorem ordered_square_product_count : Fintype.card ((Fin 3×Fin 7)×(Fin 3×Fin 7))=441 := by decide
theorem square_degrees (u v : Fin 3×Fin 7) : u.1.val+v.1.val≤4 ∧ u.2.val+v.2.val≤12 := by omega

/-- The same general finite moment identity applies to this new, actually
proved coefficient representation. No old-family coefficient table is used. -/
theorem profile_square_moment (a b c : Coeff) (z v w n : Height) (s : Shear)
    (i j : Fin 3) (m : Mode) :
    (∫ t in Set.Icc (0:ℝ) 1,∫ r in Set.Icc (0:ℝ) 1,
      tensorProfile (a+t • c) b (z+t • v+t^2 • w) n s i j m r^2)=
        FreeSurfacePoloidalTriadTensorPolynomial.squareMoment (coefficients a b c z v w n s i j m) := by
  simp_rw [←coefficients_meaning]
  exact FreeSurfacePoloidalTriadTensorPolynomial.spacetime_square_integral _

end
end Navier.Semantics.FreeSurfaceSurfaceActiveTensorPolynomial
