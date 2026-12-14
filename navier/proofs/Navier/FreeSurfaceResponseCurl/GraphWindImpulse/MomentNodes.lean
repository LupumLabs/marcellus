import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Geometry
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Quadrature
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.SourceSamples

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

def basisMean (c : Trajectory) (moving : Bool) (k : BasisIndex) (θ : ℝ) : ℝ :=
  normalizedMean c.parameters (basisDensity c moving k θ)

def moment (c : Trajectory) (moving : Bool) (k : BasisIndex) (j : Fin 3) : ℝ :=
  (c.duration : ℝ) * ∫ θ in (0 : ℝ)..1, θ ^ j.val * basisMean c moving k θ

def graphMoment (c : Trajectory) (k : BasisIndex) (j : Fin 3) : ℝ := moment c true k j

def lidMoment (c : Trajectory) (k : BasisIndex) (j : Fin 3) : ℝ := moment c false k j

theorem moment_physicalSeconds (c : Trajectory) (moving : Bool) (k : BasisIndex) (j : Fin 3) :
    moment c moving k j =
      ∫ t in startSeconds c..(startSeconds c + wordValue c.receipt.duration.bits.val),
        ((t - startSeconds c) / c.duration) ^ j.val *
          basisMean c moving k ((t - startSeconds c) / c.duration) := physicalSeconds c _

theorem basisMean_continuous (c : Trajectory) (moving : Bool) (k : BasisIndex) :
    Continuous (basisMean c moving k) :=
  normalizedMean_continuous _ _ (basisDensity_continuous c moving k)

theorem basisMean_eq_polynomial (c : Trajectory) (moving : Bool) (k : BasisIndex) (θ : ℝ) :
    basisMean c moving k θ =
      (meanPolynomial (if moving then graphLoadTime c k else lidLoadTime c k)).eval θ := by
  cases moving
  · exact (meanPolynomial_physical _ _ _ _ (timeValue_lidLoadTime c k θ)).symm
  · exact (meanPolynomial_physical _ _ _ _ (timeValue_graphLoadTime c k θ)).symm

theorem basisMean_node (c : Trajectory) (moving : Bool) {k : BasisIndex} (active : c.active k) (θ : ℚ) :
    basisMean c moving k (θ : ℝ) = realRadical (constantCoefficient (sampleSpectrum c θ moving k)) := by
  rw [basisMean_eq_polynomial, sample_sum_eq c θ moving active, meanPolynomial_node c.parameters]

theorem graphMoment_quadrature (c : Trajectory) {k : BasisIndex} (active : c.active k)
    (j : Fin 3) (timeActive : j.val ≤ c.temporalDegree) :
    graphMoment c k j = ∑ i : Node c,
      ((c.duration * barycentricWeight c i * (node c i) ^ j.val : ℚ) : ℝ) *
        realRadical (constantCoefficient (sampleSpectrum c (node c i) true k)) := by
  let p : Polynomial ℝ := X ^ j.val * meanPolynomial (graphLoadTime c k)
  have degree : p.natDegree < nodeDegree c + 1 := by
    have h := (meanPolynomial_degree _).trans (graphLoadTime_degree c active)
    have b := natDegree_mul_le_of_le (show (X ^ j.val : Polynomial ℝ).natDegree ≤ j.val by simp) h
    change p.natDegree ≤ j.val + (1 + (c.depthDegree + 6) * c.temporalDegree) at b
    unfold nodeDegree
    simp only [Nat.add_mul]
    simp only [Nat.add_mul] at b
    omega
  have value (θ : ℝ) : p.eval θ = θ ^ j.val * basisMean c true k θ := by
    rw [basisMean_eq_polynomial]
    simp [p]
  unfold graphMoment moment
  simp_rw [← value]
  rw [quadrature_exact (node_injective c) _ degree, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [value, basisMean_node c true active]
  simp only [barycentricWeight, Rat.cast_mul, Rat.cast_pow]
  ring

theorem lidMean_affine (c : Trajectory) (k : BasisIndex) (θ : ℝ) :
    basisMean c false k θ = (1 - θ) * basisMean c false k 0 + θ * basisMean c false k 1 := by
  let p := meanPolynomial (lidLoadTime c k)
  have small : p.natDegree < 2 :=
    Nat.lt_succ_of_le ((meanPolynomial_degree _).trans (lidLoadTime_degree c k))
  have form (t : ℝ) : basisMean c false k t = p.coeff 0 + p.coeff 1 * t := by
    rw [basisMean_eq_polynomial]
    change p.eval t = _
    rw [eval_eq_sum_range' small]
    norm_num [Finset.sum_range_succ]
  simp only [form, mul_zero, add_zero, mul_one]
  ring

theorem lidMoment_affine (c : Trajectory) (k : BasisIndex) (j : Fin 3) :
    lidMoment c k j =
      ((c.duration / ((j.val + 1 : ℚ) * (j.val + 2 : ℚ)) : ℚ) : ℝ) * basisMean c false k 0 +
      ((c.duration / (j.val + 2 : ℚ) : ℚ) : ℝ) * basisMean c false k 1 := by
  let left := basisMean c false k 0
  let right := basisMean c false k 1
  have expansion (θ : ℝ) : θ ^ j.val * basisMean c false k θ =
      left * θ ^ j.val + (right - left) * θ ^ (j.val + 1) := by
    rw [lidMean_affine, pow_succ]
    dsimp only [left, right]
    ring
  unfold lidMoment moment
  simp_rw [expansion]
  have hL : Continuous (fun θ : ℝ => left * θ ^ j.val) := (continuous_id.pow _).const_mul _
  have hR : Continuous (fun θ : ℝ => (right - left) * θ ^ (j.val + 1)) := (continuous_id.pow _).const_mul _
  rw [intervalIntegral.integral_add (hL.intervalIntegrable 0 1)
    (hR.intervalIntegrable 0 1), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  simp only [one_pow, zero_pow (by omega : j.val + 1 ≠ 0),
    zero_pow (by omega : j.val + 1 + 1 ≠ 0), sub_zero, Rat.cast_div, Rat.cast_mul,
    Rat.cast_add, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat]
  have hj : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  change (c.duration : ℝ) * (left * _ + (right - left) * _) = _ * left + _ * right
  push_cast
  field_simp
  ring

theorem lidMoment_samples (c : Trajectory) {k : BasisIndex} (active : c.active k) (j : Fin 3) :
    lidMoment c k j =
      ((c.duration / ((j.val + 1 : ℚ) * (j.val + 2 : ℚ)) : ℚ) : ℝ) *
        realRadical (constantCoefficient (sampleSpectrum c 0 false k)) +
      ((c.duration / (j.val + 2 : ℚ) : ℚ) : ℝ) *
        realRadical (constantCoefficient (sampleSpectrum c 1 false k)) := by
  rw [lidMoment_affine]
  simpa only [Rat.cast_zero, Rat.cast_one] using congrArg₂ (· + ·)
    (congrArg (fun x => ((c.duration / ((j.val + 1 : ℚ) * (j.val + 2 : ℚ)) : ℚ) : ℝ) * x)
      (basisMean_node c false active 0))
    (congrArg (fun x => ((c.duration / (j.val + 2 : ℚ) : ℚ) : ℝ) * x)
      (basisMean_node c false active 1))

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse
