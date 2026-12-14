import Navier.FreeSurfaceResponseCurl.Transport.BalanceCalculus

/-! Graph kinematics of a fixed Eulerian velocity in Cartesian metres. The
velocity polynomials define the same ambient field at every graph amplitude. -/

namespace Navier.FreeSurfaceResponseCurl.GraphFlux

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceCellCertificate FreeSurfaceHorizontalRealization
open Stretching Transport
open scoped BigOperators ContDiff

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- The upward, unnormalized graph-normal flux per unit horizontal area. A
material graph has time derivative equal to this flux. -/
def graphFlux (v : SlabVelocity) (eta : Horizontal → ℝ) (x : Horizontal) : ℝ :=
  v (eta x) x 2 - ∑ j : Fin 2, v (eta x) x j.castSucc * horizontalPartial eta x j

@[simp] theorem graphFlux_flat (v : SlabVelocity) (x : Horizontal) :
    graphFlux v 0 x = v 0 x 2 := by
  simp [graphFlux, horizontalPartial]

/-- Taylor displacement of the vertical velocity and horizontal transport of
the graph, both evaluated at the flat reference top. -/
def firstVariation (v : SlabVelocity) (eta : Horizontal → ℝ) (x : Horizontal) : ℝ :=
  eta x * cartesianGradient v 0 x 2 2 -
    ∑ j : Fin 2, v 0 x j.castSucc * horizontalPartial eta x j

theorem physicalHeight_smooth (p : Parameters) (a : Fin 3 → PhaseVector) :
    ContDiff ℝ ∞ (physicalHeight p a) := by
  change ContDiff ℝ ∞ (fun x => physicalHeight p a x)
  simp only [physicalHeight, bandHeight, height_apply, angle, Pi.smul_apply, smul_eq_mul]
  apply ContDiff.sum
  intro m _
  fun_prop

theorem horizontalPartial_hasDerivAt {f : Horizontal → ℝ} (hf : Differentiable ℝ f)
    (x : Horizontal) (j : Fin 2) :
    HasDerivAt (fun t : ℝ => f (x + t • Pi.single j 1)) (horizontalPartial f x j) 0 :=
  ((hf.comp (by fun_prop)) 0).hasDerivAt

theorem velocity_vertical_hasDerivAt (p : Parameters) (w b : DepthPolynomials) (z : ℝ)
    (x : Horizontal) (i : Fin 3) :
    HasDerivAt (fun t => physicalVelocity p w b t x i)
      (cartesianGradient (physicalVelocity p w b) z x i 2) z := by
  have line : (fun t => physicalVelocity p w b t x i) =
      fun t => packed (fun d y => physicalVelocity p w b d y i) (position t x) := by
    funext t
    rw [packed_position]
  have smooth : Differentiable ℝ (fun t => physicalVelocity p w b t x i) := by
    rw [line]
    exact ((physicalVelocity_smooth p w b i).differentiable (by simp)).comp
      (by unfold position; fun_prop)
  change HasDerivAt _ (deriv (fun t => physicalVelocity p w b t x i) z) z
  exact (smooth z).hasDerivAt

theorem velocity_horizontal_smooth (p : Parameters) (w b : DepthPolynomials)
    (z : ℝ) (i : Fin 3) :
    ContDiff ℝ ∞ (fun x => physicalVelocity p w b z x i) := by
  simp_rw [physicalVelocity_eq_height]
  exact physicalHeight_smooth p _

/-- The derivative is taken along signed graph amplitudes while the physical
velocity remains fixed. -/
theorem graphFlux_hasDerivAt_flat (p : Parameters) (w b : DepthPolynomials)
    (eta : Horizontal → ℝ) (smooth : Differentiable ℝ eta) (x : Horizontal) :
    HasDerivAt (fun e => graphFlux (physicalVelocity p w b) (fun y => e * eta y) x)
      (firstVariation (physicalVelocity p w b) eta x) 0 := by
  let v := physicalVelocity p w b
  have scaledSlope (e : ℝ) (j : Fin 2) :
      horizontalPartial (fun y => e * eta y) x j = e * horizontalPartial eta x j :=
    ((horizontalPartial_hasDerivAt smooth x j).const_mul e).deriv
  have trace (i : Fin 3) : HasDerivAt (fun e => v (e * eta x) x i)
      (eta x * cartesianGradient v 0 x i 2) 0 := by
    simpa [v, Function.comp_def, mul_comm] using
      (velocity_vertical_hasDerivAt p w b 0 x i).comp_of_eq 0
        ((hasDerivAt_id' (0 : ℝ)).mul_const (eta x)) (by simp)
  have transport (j : Fin 2) :
      HasDerivAt (fun e => v (e * eta x) x j.castSucc * (e * horizontalPartial eta x j))
        (v 0 x j.castSucc * horizontalPartial eta x j) 0 := by
    simpa using!
      (trace j.castSucc).mul ((hasDerivAt_id' (0 : ℝ)).mul_const (horizontalPartial eta x j))
  simp only [graphFlux, scaledSlope, firstVariation]
  exact (trace 2).sub (HasDerivAt.fun_sum fun j _ => transport j)

/-- Incompressibility combines both kinematic contributions into a single
horizontal divergence at the flat top. -/
theorem firstVariation_eq_neg_divergence (p : Parameters) (w b : DepthPolynomials)
    (eta : Horizontal → ℝ) (smooth : Differentiable ℝ eta) (x : Horizontal) :
    firstVariation (physicalVelocity p w b) eta x =
      -∑ j : Fin 2, horizontalPartial (fun y => eta y *
        physicalVelocity p w b 0 y j.castSucc) x j := by
  let v := physicalVelocity p w b
  have transport (j : Fin 2) :
      horizontalPartial (fun y => eta y * v 0 y j.castSucc) x j =
        horizontalPartial eta x j * v 0 x j.castSucc +
          eta x * cartesianGradient v 0 x j.castSucc j.castSucc := by
    have hd := horizontalPartial_hasDerivAt
      ((velocity_horizontal_smooth p w b 0 j.castSucc).differentiable (by simp)) x j
    simpa [v, horizontalPartial, cartesianGradient]
      using! ((horizontalPartial_hasDerivAt smooth x j).mul hd).deriv
  change firstVariation v eta x = -∑ j : Fin 2, horizontalPartial (fun y => eta y * v 0 y j.castSucc) x j
  simp only [firstVariation, transport, Fin.sum_univ_two, Fin.castSucc_zero, Fin.castSucc_one]
  have div := physicalVelocity_divergence_zero p w b 0 x
  change ∑ j : Fin 3, cartesianGradient v 0 x j j = 0 at div
  rw [Fin.sum_univ_three] at div
  linear_combination eta x * div

end
end Navier.FreeSurfaceResponseCurl.GraphFlux
