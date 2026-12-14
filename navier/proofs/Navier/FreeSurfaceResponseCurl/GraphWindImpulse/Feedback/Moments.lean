import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback.Projection
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.MomentNodes

/-! The second kick uses the zeroth weak moment of the cubic-area graph minus
that of the lid, with exact signed interpolatory weights. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback

open Polynomial Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open Projection (BasisIndex)
open GraphFlux.ExactSpectrum (realRadical)
open GraphKinetic (constantCoefficient)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

noncomputable section

def Path.graphMean (path : Path) (k : BasisIndex) (θ : ℝ) : ℝ :=
  normalizedMean path.trajectory.parameters (path.graphDensity k θ)

def Path.graphMoment (path : Path) (k : BasisIndex) : ℝ :=
  (path.trajectory.duration : ℝ) * ∫ θ in (0 : ℝ)..1, path.graphMean k θ

def Path.sourceImpulse (path : Path) (k : BasisIndex) : ℝ :=
  path.graphMoment k - lidMoment path.trajectory k 0

theorem Path.graphMean_polynomial (path : Path) (k : BasisIndex) (θ : ℝ) :
    path.graphMean k θ = (meanPolynomial (path.graphLoadTime k)).eval θ :=
  (meanPolynomial_physical _ _ _ _ (path.timeValue_graphLoadTime k θ)).symm

theorem Path.graphMean_continuous (path : Path) (k : BasisIndex) : Continuous (path.graphMean k) := by
  rw [show path.graphMean k = (meanPolynomial (path.graphLoadTime k)).eval from
    funext (path.graphMean_polynomial k)]
  exact (meanPolynomial (path.graphLoadTime k)).continuous

/-- Both weak traces use the receipt's affine Cartesian traction. The time
interval is its exact stored start and duration in seconds. -/
theorem Path.sourceImpulse_physicalSeconds (path : Path) (k : BasisIndex) :
    path.sourceImpulse k =
      ∫ t in startSeconds path.trajectory..(startSeconds path.trajectory +
          wordValue path.trajectory.receipt.duration.bits.val),
        path.graphMean k ((t - startSeconds path.trajectory) / path.trajectory.duration) -
          basisMean path.trajectory false k ((t - startSeconds path.trajectory) / path.trajectory.duration) := by
  simp only [Path.sourceImpulse, Path.graphMoment, lidMoment, moment, Fin.val_zero, pow_zero, one_mul]
  rw [← mul_sub, ← intervalIntegral.integral_sub ((path.graphMean_continuous k).intervalIntegrable _ _)
    ((basisMean_continuous path.trajectory false k).intervalIntegrable _ _)]
  exact physicalSeconds path.trajectory _

/-- The interpolation degree includes one affine traction factor, the test
profile composed with the dense depth, and the cubic in squared slope. -/
def Path.nodeDegree (path : Path) : ℕ :=
  1 + (path.trajectory.depthDegree + 6) * path.trajectory.temporalDegree

abbrev Node (path : Path) := Fin (path.nodeDegree + 1)

def Path.node (path : Path) (i : Node path) : ℚ := uniformNode i

private theorem node_injective (path : Path) : Function.Injective path.node :=
  uniformNode_injective (by unfold Path.nodeDegree; positivity)

def Path.weight (path : Path) (i : Node path) : ℚ := GraphWindImpulse.weight path.node i

def Path.cardinalNumerator (path : Path) (i : Node path) : Polynomial ℤ :=
  uniformCardinalNumerator i

def Path.cardinalDenominator (path : Path) (i : Node path) : ℤ :=
  uniformCardinalDenominator i

theorem Path.weight_numerator (path : Path) (i : Node path) :
    path.weight i = ∑ j : Node path,
      ((path.cardinalNumerator i).coeff j.val : ℚ) /
        ((path.cardinalDenominator i : ℚ) * (j.val + 1 : ℚ)) :=
  uniformWeight_numerator (by unfold Path.nodeDegree; positivity) i

theorem Path.graphMoment_quadrature (path : Path) {k : BasisIndex} (active : path.trajectory.active k) :
    path.graphMoment k = ∑ i : Node path,
      ((path.trajectory.duration * path.weight i : ℚ) : ℝ) *
        realRadical (constantCoefficient (atTime (path.node i) (path.graphLoadTime k))) := by
  let p := meanPolynomial (path.graphLoadTime k)
  have degree : p.natDegree < path.nodeDegree + 1 :=
    Nat.lt_succ_of_le ((meanPolynomial_degree _).trans (path.graphLoadTime_degree active))
  simp_rw [Path.graphMoment, path.graphMean_polynomial k]
  rw [quadrature_exact (node_injective path) _ degree, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [meanPolynomial_node path.trajectory.parameters, Rat.cast_mul, mul_assoc]
    rfl

theorem lidMoment_midpoint (c : Trajectory) (k : BasisIndex) :
    lidMoment c k 0 = (c.duration : ℝ) * basisMean c false k (1 / 2) := by
  rw [lidMoment_affine, lidMean_affine c k (1 / 2)]
  norm_num
  ring

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.Feedback
