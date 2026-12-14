import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Source

/-! The boundary trace and work on the displaced graph and reference lid. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open Projection (BasisIndex)
open GraphStress (heightGradient slopeSquare)
open GraphMechanical (SurfaceModel)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

noncomputable section

def surfaceDepth (c : Trajectory) (moving : Bool) (θ : ℝ) (x : Horizontal) : ℝ :=
  if moving then c.graph θ x else 0

def surfaceArea (c : Trajectory) (model : SurfaceModel) (moving : Bool) (θ : ℝ) (x : Horizontal) : ℝ :=
  if moving then model.area (slopeSquare (heightGradient (c.graph θ) x)) else 1

def basisDensity (c : Trajectory) (moving : Bool) (k : BasisIndex) (θ : ℝ) (x : Horizontal) : ℝ :=
  surfaceArea c .polynomial moving θ x *
    ∑ a, c.applied θ x a * Projection.indexedBasis c.parameters k (surfaceDepth c moving θ x) x a

def loadPower (c : Trajectory) (moving : Bool) (θ : ℝ) (x : Horizontal) : ℝ :=
  ∑ a, c.applied θ x a * c.velocity θ (surfaceDepth c moving θ x) x a

def windDensity (c : Trajectory) (model : SurfaceModel) (moving : Bool) (θ : ℝ) (x : Horizontal) : ℝ :=
  surfaceArea c model moving θ x * loadPower c moving θ x

theorem timeValue_graphLoadTime (c : Trajectory) (k : BasisIndex) (θ : ℝ) (x : Horizontal) :
    timeValue c.parameters θ x (graphLoadTime c k) = (basisDensity c true k θ x : ℂ) := by
  simp only [graphLoadTime, map_mul, map_sum, timeValue_areaTime _ _ _ _ _ (timeValue_slopeSquareTime c θ x),
    timeValue_loadTime, timeValue_basisGraphTime, basisDensity, surfaceArea, surfaceDepth, if_true,
    GraphMechanical.SurfaceModel.area, Complex.ofReal_mul, Complex.ofReal_sum]

theorem timeValue_lidLoadTime (c : Trajectory) (k : BasisIndex) (θ : ℝ) (x : Horizontal) :
    timeValue c.parameters θ x (lidLoadTime c k) = (basisDensity c false k θ x : ℂ) := by
  simp only [lidLoadTime, map_sum, map_mul, timeValue_loadTime, timeValue_basisLidTime,
    basisDensity, surfaceArea, surfaceDepth, Bool.false_eq_true, if_false, one_mul,
    Complex.ofReal_mul, Complex.ofReal_sum]

theorem phaseField_continuous {n : ℕ} (p : Parameters) (f : Fin n → Fin 3 → Fin 2 → ℚ) :
    Continuous (fun q : ℝ × Horizontal => physicalHeight p
      (fun m => WithLp.toLp 2 (fun ph => Trajectory.powerValue q.1 (fun j => f j m ph))) q.2) := by
  have cont (m : Fin 3) (ph : Fin 2) :
      Continuous (fun q : ℝ × Horizontal => Trajectory.powerValue q.1 (fun j => f j m ph)) := by
    unfold Trajectory.powerValue
    exact continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_fst.pow _)
  simp only [physicalHeight, bandHeight, height_apply]
  apply continuous_finsetSum
  intro m _
  have arg : Continuous (fun q : ℝ × Horizontal => angle (responseBand.frequency m).wavevector
    (p.fundamental • q.2)) := by
    unfold angle
    fun_prop
  exact (((cont m 0).mul (Real.continuous_cos.comp arg)).add
    ((cont m 1).mul (Real.continuous_sin.comp arg))).const_mul _

theorem graph_continuous (c : Trajectory) : Continuous (fun q : ℝ × Horizontal => c.graph q.1 q.2) :=
  phaseField_continuous _ _

theorem slope_continuous (c : Trajectory) (a : Fin 2) :
    Continuous (fun q : ℝ × Horizontal => heightGradient (c.graph q.1) q.2 a) := by
  simp_rw [slope_eq_height]
  exact phaseField_continuous _ _

theorem applied_continuous (c : Trajectory) (a : Fin 3) :
    Continuous (fun q : ℝ × Horizontal => c.applied q.1 q.2 a) := phaseField_continuous _ _

theorem depth_continuous (c : Trajectory) (moving : Bool) :
    Continuous (fun q : ℝ × Horizontal => surfaceDepth c moving q.1 q.2) := by
  cases moving
  · exact continuous_const
  · exact graph_continuous c

theorem area_continuous (c : Trajectory) (model : SurfaceModel) (moving : Bool) :
    Continuous (fun q : ℝ × Horizontal => surfaceArea c model moving q.1 q.2) := by
  cases moving
  · exact continuous_const
  · have h : Continuous (fun q : ℝ × Horizontal => slopeSquare (heightGradient (c.graph q.1) q.2)) :=
      ((slope_continuous c 0).pow 2).add ((slope_continuous c 1).pow 2)
    cases model
    · exact Real.continuous_sqrt.comp (h.const_add 1)
    · change Continuous (fun q : ℝ × Horizontal =>
        GraphMechanical.areaPolynomial (slopeSquare (heightGradient (c.graph q.1) q.2)))
      unfold GraphMechanical.areaPolynomial
      fun_prop

theorem basis_continuous (c : Trajectory) (moving : Bool) (k : BasisIndex) (a : Fin 3) :
    Continuous (fun q : ℝ × Horizontal =>
      Projection.indexedBasis c.parameters k (surfaceDepth c moving q.1 q.2) q.2 a) := by
  have chart : Continuous (fun q : ℝ × Horizontal => Transport.position (surfaceDepth c moving q.1 q.2) q.2) := by
    unfold Transport.position
    have h := depth_continuous c moving
    fun_prop
  have b := (Projection.indexedBasis_smooth c.parameters k a).continuous.comp chart
  simpa only [Function.comp_def, Transport.packed_position] using b

theorem basisDensity_continuous (c : Trajectory) (moving : Bool) (k : BasisIndex) :
    Continuous (fun q : ℝ × Horizontal => basisDensity c moving k q.1 q.2) :=
  (area_continuous c .polynomial moving).mul
    (continuous_finsetSum _ fun a _ => (applied_continuous c a).mul (basis_continuous c moving k a))

theorem power_on_surface_continuous (c : Trajectory) (moving : Bool) (a : Fin 3) :
    Continuous (fun q : ℝ × Horizontal => c.velocity q.1 (surfaceDepth c moving q.1 q.2) q.2 a) := by
  simp_rw [c.velocity_sum]
  apply continuous_finsetSum
  intro k _
  have coeff : Continuous (fun q : ℝ × Horizontal => Trajectory.powerValue q.1 (c.powerCoefficient k)) :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_fst.pow j.val)
  exact coeff.mul (basis_continuous c moving k a)

theorem loadPower_continuous (c : Trajectory) (moving : Bool) :
    Continuous (fun q : ℝ × Horizontal => loadPower c moving q.1 q.2) :=
  continuous_finsetSum _ fun a _ => (applied_continuous c a).mul (power_on_surface_continuous c moving a)

theorem windDensity_continuous (c : Trajectory) (model : SurfaceModel) (moving : Bool) :
    Continuous (fun q : ℝ × Horizontal => windDensity c model moving q.1 q.2) :=
  (area_continuous c model moving).mul (loadPower_continuous c moving)

theorem normalizedMean_continuous (p : Parameters) (f : ℝ → Horizontal → ℝ)
    (hf : Continuous (Function.uncurry f)) : Continuous (fun θ => normalizedMean p (f θ)) := by
  unfold normalizedMean patchMean
  apply Continuous.const_mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  apply Continuous.const_mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hf.comp (by change Continuous (fun q : (ℝ × ℝ) × ℝ =>
    (q.1.1, p.fundamental⁻¹ • (![q.1.2, q.2] : Horizontal))); fun_prop)

theorem continuous_slice {f : ℝ → Horizontal → ℝ} (h : Continuous (Function.uncurry f)) (t : ℝ) :
    Continuous (f t) :=
  h.comp (show Continuous (fun x : Horizontal => (t, x)) from continuous_const.prodMk continuous_id)

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse
