import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.MomentNodes

/-! Signed weak wind impulses and work for the entire original cell. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open Projection (BasisIndex)
open GraphFlux.ExactSpectrum (realRadical)
open GraphKinetic (constantCoefficient)
open GraphMechanical (SurfaceModel)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 300000

noncomputable section

def windMean (c : Trajectory) (model : SurfaceModel) (moving : Bool) (θ : ℝ) : ℝ :=
  normalizedMean c.parameters (windDensity c model moving θ)

def windWork (c : Trajectory) (model : SurfaceModel) (moving : Bool) : ℝ :=
  (c.duration : ℝ) * ∫ θ in (0 : ℝ)..1, windMean c model moving θ

def trueWindWork (c : Trajectory) : ℝ := windWork c .exact true

def proxyWindWork (c : Trajectory) : ℝ := windWork c .polynomial true

def lidWindWork (c : Trajectory) : ℝ := windWork c .exact false

theorem windWork_physicalSeconds (c : Trajectory) (model : SurfaceModel) (moving : Bool) :
    windWork c model moving =
      ∫ t in startSeconds c..(startSeconds c + wordValue c.receipt.duration.bits.val),
        windMean c model moving ((t - startSeconds c) / c.duration) := physicalSeconds c _

theorem windMean_continuous (c : Trajectory) (model : SurfaceModel) (moving : Bool) :
    Continuous (windMean c model moving) :=
  normalizedMean_continuous _ _ (windDensity_continuous c model moving)

def testTrace (c : Trajectory) (moving : Bool) (weights : BasisIndex → Fin 3 → ℝ)
    (θ : ℝ) (x : Horizontal) (a : Fin 3) : ℝ :=
  ∑ k, ∑ j, weights k j * θ ^ j.val * Projection.indexedBasis c.parameters k (surfaceDepth c moving θ x) x a

def testWork (c : Trajectory) (moving : Bool) (weights : BasisIndex → Fin 3 → ℝ) : ℝ :=
  (c.duration : ℝ) * ∫ θ in (0 : ℝ)..1,
    normalizedMean c.parameters (fun x => surfaceArea c .polynomial moving θ x *
      ∑ a, c.applied θ x a * testTrace c moving weights θ x a)

theorem testWork_eq_sum (c : Trajectory) (moving : Bool) (weights : BasisIndex → Fin 3 → ℝ) :
    testWork c moving weights = ∑ k, ∑ j, weights k j * moment c moving k j := by
  let term (k : BasisIndex) (j : Fin 3) (θ : ℝ) := weights k j * (θ ^ j.val * basisMean c moving k θ)
  have termContinuous (k : BasisIndex) (j : Fin 3) : Continuous (term k j) :=
    ((continuous_id.pow _).mul (basisMean_continuous c moving k)).const_mul _
  have integrand (θ : ℝ) : normalizedMean c.parameters (fun x => surfaceArea c .polynomial moving θ x *
      ∑ a, c.applied θ x a * testTrace c moving weights θ x a) = ∑ k, ∑ j, term k j θ := by
    have regroup (x : Horizontal) : surfaceArea c .polynomial moving θ x *
        (∑ a, c.applied θ x a * testTrace c moving weights θ x a) =
        ∑ k, ∑ j, weights k j * θ ^ j.val * basisDensity c moving k θ x := by
      unfold testTrace basisDensity
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_congr rfl fun a _ => by ring
    simp_rw [regroup]
    have b (k : BasisIndex) : Continuous (basisDensity c moving k θ) :=
      continuous_slice (f := basisDensity c moving k) (basisDensity_continuous c moving k) θ
    rw [Stretching.normalizedMean_sum _ _ (fun k => continuous_finsetSum _ fun j _ => (b k).const_mul _)]
    apply Finset.sum_congr rfl
    intro k _
    rw [Stretching.normalizedMean_sum _ _ (fun j => (b k).const_mul _)]
    exact Finset.sum_congr rfl fun j _ => by
      rw [GraphKinetic.normalizedMean_const_mul]
      simp only [term, basisMean, mul_assoc]
  unfold testWork
  simp_rw [integrand]
  rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
    · exact Finset.sum_congr rfl fun j _ => by
        simp only [term, moment, intervalIntegral.integral_const_mul]
        ring
    · exact fun j _ => (termContinuous k j).intervalIntegrable _ _
  · exact fun k _ => (continuous_finsetSum _ fun j _ => termContinuous k j).intervalIntegrable _ _

theorem windWork_eq_testWork (c : Trajectory) (moving : Bool) :
    windWork c .polynomial moving = testWork c moving (fun k j => (c.powerCoefficient k j : ℝ)) := by
  have trace (θ : ℝ) (x : Horizontal) (a : Fin 3) :
      c.velocity θ (surfaceDepth c moving θ x) x a =
        testTrace c moving (fun k j => (c.powerCoefficient k j : ℝ)) θ x a := by
    simp only [c.velocity_sum, testTrace, Trajectory.powerValue, Finset.sum_mul]
  have density (θ : ℝ) : windDensity c .polynomial moving θ = fun x =>
      surfaceArea c .polynomial moving θ x *
        ∑ a, c.applied θ x a * testTrace c moving (fun k j => (c.powerCoefficient k j : ℝ)) θ x a := by
    funext x
    simp only [windDensity, loadPower, trace]
  simp only [windWork, windMean, testWork, density]

theorem proxyWindWork_eq_sum (c : Trajectory) :
    proxyWindWork c = ∑ k, ∑ j, (c.powerCoefficient k j : ℝ) * graphMoment c k j := by
  rw [proxyWindWork, windWork_eq_testWork, testWork_eq_sum]
  rfl

theorem lidWindWork_eq_sum (c : Trajectory) :
    lidWindWork c = ∑ k, ∑ j, (c.powerCoefficient k j : ℝ) * lidMoment c k j := by
  change windWork c .polynomial false = _
  rw [windWork_eq_testWork, testWork_eq_sum]
  rfl

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse
