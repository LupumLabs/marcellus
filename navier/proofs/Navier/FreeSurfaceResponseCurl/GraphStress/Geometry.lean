import Navier.FreeSurfaceResponseCurl.GraphFlux.Kinematics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.CrossProduct

/-! Upward unit normal and the signed capillary curvature of a graph. -/

namespace Navier.FreeSurfaceResponseCurl.GraphStress

open Navier.Semantics.FreeSurfaceHorizontalRealization
open Matrix
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

abbrev Vector := Fin 3 → ℝ
abbrev Stress := Matrix (Fin 3) (Fin 3) ℝ
abbrev HeightHessian := Matrix (Fin 2) (Fin 2) ℝ

def slopeSquare (s : Fin 2 → ℝ) : ℝ := s 0 ^ 2 + s 1 ^ 2

theorem slopeSquare_nonneg (s : Fin 2 → ℝ) : 0 ≤ slopeSquare s := by
  unfold slopeSquare
  positivity

/-- Upward oriented surface area per unit horizontal area. -/
def graphNormal (s : Fin 2 → ℝ) : Vector := ![-s 0, -s 1, 1]

def invSqrt (q : ℝ) : ℝ := (Real.sqrt (1 + q))⁻¹

def invD (q : ℝ) : ℝ := (1 + q)⁻¹

def invDSqrt (q : ℝ) : ℝ := ((1 + q) * Real.sqrt (1 + q))⁻¹

def unitNormal (s : Fin 2 → ℝ) : Vector := invSqrt (slopeSquare s) • graphNormal s

theorem unitNormal_apply (s : Fin 2 → ℝ) (i : Fin 3) :
    unitNormal s i = invSqrt (slopeSquare s) * graphNormal s i := rfl

theorem invSqrt_sq {q : ℝ} (hq : 0 ≤ q) : invSqrt q ^ 2 = invD q := by
  rw [invSqrt, invD, inv_pow, Real.sq_sqrt (by positivity)]

theorem normal_dot_self (s : Fin 2 → ℝ) :
    graphNormal s ⬝ᵥ graphNormal s = 1 + slopeSquare s := by
  simp [graphNormal, slopeSquare, pow_two]
  ring

theorem unitNormal_dot_self (s : Fin 2 → ℝ) : unitNormal s ⬝ᵥ unitNormal s = 1 := by
  rw [unitNormal, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    normal_dot_self, ← mul_assoc, ← pow_two, invSqrt_sq (slopeSquare_nonneg s), invD]
  exact inv_mul_cancel₀ (by linarith [slopeSquare_nonneg s])

def laplacian (H : HeightHessian) : ℝ := H 0 0 + H 1 1

def curvatureNumerator (s : Fin 2 → ℝ) (H : HeightHessian) : ℝ :=
  (1 + slopeSquare s) * laplacian H - s ⬝ᵥ H.mulVec s

theorem curvatureNumerator_components (s : Fin 2 → ℝ) (H : HeightHessian) :
    curvatureNumerator s H =
      (1 + s 1 ^ 2) * H 0 0 + (1 + s 0 ^ 2) * H 1 1 -
        s 0 * s 1 * (H 0 1 + H 1 0) := by
  simp only [curvatureNumerator, slopeSquare, laplacian, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- The capillary sign convention is `κ = div(∇η / √(1 + |∇η|²))`. -/
def curvature (s : Fin 2 → ℝ) (H : HeightHessian) : ℝ :=
  curvatureNumerator s H * invDSqrt (slopeSquare s)

def heightGradient (eta : Horizontal → ℝ) (x : Horizontal) (j : Fin 2) : ℝ :=
  horizontalPartial eta x j

/-- The first index is the direction of differentiation. -/
def heightHessian (eta : Horizontal → ℝ) (x : Horizontal) : HeightHessian :=
  fun i j => horizontalPartial (fun y => heightGradient eta y j) x i

theorem curvature_eq_divergence (eta : Horizontal → ℝ)
    (slopeDifferentiable : ∀ i, Differentiable ℝ (fun x => heightGradient eta x i))
    (x : Horizontal) :
    curvature (heightGradient eta x) (heightHessian eta x) =
      ∑ j : Fin 2, horizontalPartial
        (fun y => heightGradient eta y j * invSqrt (slopeSquare (heightGradient eta y))) x j := by
  let s := heightGradient eta x
  let H := heightHessian eta x
  let J := Real.sqrt (1 + slopeSquare s)
  have hD : 0 < 1 + slopeSquare s := by linarith [slopeSquare_nonneg s]
  have hJ : 0 < J := Real.sqrt_pos.2 hD
  have hJ2 : J ^ 2 = 1 + slopeSquare s := Real.sq_sqrt hD.le
  have components (j : Fin 2) : horizontalPartial
        (fun y => heightGradient eta y j * invSqrt (slopeSquare (heightGradient eta y))) x j =
      H j j / J - s j * (s 0 * H j 0 + s 1 * H j 1) / ((1 + slopeSquare s) * J) := by
    let line (t : ℝ) := x + t • Pi.single j 1
    have atZero : line 0 = x := by simp [line]
    have ds (i : Fin 2) : HasDerivAt (fun t => heightGradient eta (line t) i) (H j i) 0 :=
      GraphFlux.horizontalPartial_hasDerivAt (slopeDifferentiable i) x j
    have dsq (i : Fin 2) : HasDerivAt (fun t => heightGradient eta (line t) i ^ 2)
        (2 * (s i * H j i)) 0 := by
      have derivative := (ds i).mul (ds i)
      rw [atZero] at derivative
      have coefficient : H j i * s i + s i * H j i = 2 * (s i * H j i) := by ring
      simpa only [s, pow_two, ← coefficient] using! derivative
    have dq : HasDerivAt (fun t => 1 + slopeSquare (heightGradient eta (line t)))
        (2 * (s 0 * H j 0 + s 1 * H j 1)) 0 := by
      rw [mul_add]
      exact ((dsq 0).add (dsq 1)).const_add 1
    have dJ : HasDerivAt (fun t => Real.sqrt (1 + slopeSquare (heightGradient eta (line t))))
        ((s 0 * H j 0 + s 1 * H j 1) / J) 0 := by
      have coefficient : (1 / (2 * J)) * (2 * (s 0 * H j 0 + s 1 * H j 1)) =
          (s 0 * H j 0 + s 1 * H j 1) / J := by ring
      rw [← coefficient]
      exact (Real.hasDerivAt_sqrt hD.ne').comp_of_eq (0 : ℝ) dq (by simp [atZero, s])
    have quotient := (ds j).div dJ (by simpa [line, s, J] using hJ.ne')
    have same : (fun t => heightGradient eta (line t) j *
        invSqrt (slopeSquare (heightGradient eta (line t)))) =
        (fun t => heightGradient eta (line t) j / Real.sqrt (1 + slopeSquare (heightGradient eta (line t)))) := by
      simp only [invSqrt, div_eq_mul_inv]
    change deriv (fun t => heightGradient eta (line t) j *
      invSqrt (slopeSquare (heightGradient eta (line t)))) 0 = _
    rw [same]
    change deriv ((fun t => heightGradient eta (line t) j) /
      fun t => Real.sqrt (1 + slopeSquare (heightGradient eta (line t)))) 0 = _
    rw [quotient.deriv, atZero]
    change (H j j * J - s j * ((s 0 * H j 0 + s 1 * H j 1) / J)) / J ^ 2 = _
    rw [← hJ2]
    field_simp [hJ.ne']
  rw [Fin.sum_univ_two, components 0, components 1]
  change curvature s H = _
  unfold curvature curvatureNumerator invDSqrt laplacian
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [← hJ2, Real.sqrt_sq hJ.le]
  field_simp [hJ.ne']
  ring

end
end Navier.FreeSurfaceResponseCurl.GraphStress
