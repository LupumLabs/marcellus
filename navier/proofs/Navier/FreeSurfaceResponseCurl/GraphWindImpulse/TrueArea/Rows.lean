import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.NativeMoments
import Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea.RowsCaps

/-! Real true-area wind impulse and its rational enclosure on the original cell. -/

namespace Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open Projection (BasisIndex indexedBasis)
open GraphKinetic (storedGraph)
open GraphMechanical (SurfaceModel areaError)
open GraphStress (heightGradient slopeSquare slopeSquare_nonneg)
open Set
open scoped BigOperators Interval

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- Normalized horizontal integration of this density pairs Cartesian traction
with a reference-slab test evaluated on the graph. Only the area factor varies. -/
def graphRowDensity (p : Parameters) (model : SurfaceModel) (η : Horizontal → ℝ)
    (τ : Horizontal → Fin 3 → ℝ) (k : BasisIndex) (x : Horizontal) : ℝ :=
  model.area (slopeSquare (heightGradient η x)) * ∑ a, τ x a * indexedBasis p k (η x) x a

def graphRowMean (c : Trajectory) (model : SurfaceModel) (k : BasisIndex) (θ : ℝ) : ℝ :=
  normalizedMean c.parameters (graphRowDensity c.parameters model (c.graph θ) (c.applied θ) k)

def graphRowImpulse (c : Trajectory) (model : SurfaceModel) (k : BasisIndex) : ℝ :=
  (c.duration : ℝ) * ∫ θ in (0 : ℝ)..1, graphRowMean c model k θ

def trueImpulse (c : Trajectory) (k : BasisIndex) : ℝ :=
  graphRowImpulse c .exact k - lidMoment c k 0

def rowError (c : Trajectory) (k : BasisIndex) : ℝ :=
  trueImpulse c k - sourceImpulse c k

private theorem graphRowDensity_continuous (c : Trajectory) (model : SurfaceModel) (k : BasisIndex) :
    Continuous (Function.uncurry (fun θ => graphRowDensity c.parameters model (c.graph θ) (c.applied θ) k)) :=
  (area_continuous c model true).mul (continuous_finsetSum _ fun a _ =>
    (applied_continuous c a).mul (basis_continuous c true k a))

private theorem graphRowMean_continuous (c : Trajectory) (model : SurfaceModel) (k : BasisIndex) :
    Continuous (graphRowMean c model k) :=
  normalizedMean_continuous _ _ (graphRowDensity_continuous c model k)

theorem graphRowImpulse_polynomial (c : Trajectory) (k : BasisIndex) :
    graphRowImpulse c .polynomial k = graphMoment c k 0 := by
  simp only [graphRowImpulse, graphMoment, moment, Fin.val_zero, pow_zero, one_mul]
  rfl

theorem rowError_eq_integral (c : Trajectory) (k : BasisIndex) :
    rowError c k = (c.duration : ℝ) * ∫ θ in (0 : ℝ)..1,
      normalizedMean c.parameters
        (graphRowDensity c.parameters .exact (c.graph θ) (c.applied θ) k -
          graphRowDensity c.parameters .polynomial (c.graph θ) (c.applied θ) k) := by
  have difference : rowError c k = graphRowImpulse c .exact k - graphRowImpulse c .polynomial k := by
    rw [rowError, trueImpulse, sourceImpulse, graphRowImpulse_polynomial]
    ring
  rw [difference, graphRowImpulse, graphRowImpulse, ← mul_sub, ← intervalIntegral.integral_sub
    ((graphRowMean_continuous c .exact k).intervalIntegrable 0 1)
    ((graphRowMean_continuous c .polynomial k).intervalIntegrable 0 1)]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  exact (GraphKinetic.normalizedMean_sub c.parameters
    (continuous_slice (graphRowDensity_continuous c .exact k) θ)
    (continuous_slice (graphRowDensity_continuous c .polynomial k) θ)).symm

private theorem differenceMean_abs_le (c : Trajectory) {k : BasisIndex} (active : c.active k)
    {θ : ℝ} (h : θ ∈ Icc 0 1) :
    |normalizedMean c.parameters
        (graphRowDensity c.parameters .exact (c.graph θ) (c.applied θ) k -
          graphRowDensity c.parameters .polynomial (c.graph θ) (c.applied θ) k)| ≤
      areaError (slopeCap c : ℝ) * (rowPairingCap c k : ℝ) := by
  let f := graphRowDensity c.parameters .exact (c.graph θ) (c.applied θ) k -
    graphRowDensity c.parameters .polynomial (c.graph θ) (c.applied θ) k
  have hf : Continuous f :=
    (continuous_slice (graphRowDensity_continuous c .exact k) θ).sub
      (continuous_slice (graphRowDensity_continuous c .polynomial k) θ)
  let C := areaError (slopeCap c : ℝ) * (rowPairingCap c k : ℝ)
  have pointwise (x : Horizontal) : |f x| ≤ C := by
    let q := slopeSquare (heightGradient (c.graph θ) x)
    let pairing := ∑ a, c.applied θ x a * indexedBasis c.parameters k (c.graph θ x) x a
    change |GraphMechanical.graphArea q * pairing - GraphMechanical.areaPolynomial q * pairing| ≤ C
    rw [← sub_mul, abs_mul]
    have area := GraphMechanical.area_error_of_le (slopeSquare_nonneg _) (slopeCap_bound c h x)
    exact mul_le_mul area (rowPairing_abs_le c active h x) (abs_nonneg _) ((abs_nonneg _).trans area)
  refine abs_le.mpr ⟨?_, ?_⟩
  · simpa only [GraphMechanical.normalizedMean_const] using
      GraphMechanical.normalizedMean_mono c.parameters continuous_const hf (fun x => (abs_le.mp (pointwise x)).1)
  · simpa only [GraphMechanical.normalizedMean_const] using
      GraphMechanical.normalizedMean_mono c.parameters hf continuous_const (fun x => (abs_le.mp (pointwise x)).2)

/-- Each active original velocity test has its own absolute error enclosure. -/
theorem rowError_le (c : Trajectory) {k : BasisIndex} (active : c.active k) :
    |rowError c k| ≤ (rowCap c k : ℝ) := by
  rw [rowError_eq_integral, abs_mul, abs_of_pos c.duration_pos]
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun θ => normalizedMean c.parameters
      (graphRowDensity c.parameters .exact (c.graph θ) (c.applied θ) k -
        graphRowDensity c.parameters .polynomial (c.graph θ) (c.applied θ) k))
    (C := areaError (slopeCap c : ℝ) * (rowPairingCap c k : ℝ)) (fun θ h => by
      rw [uIoc_of_le zero_le_one] at h
      rw [Real.norm_eq_abs]
      exact differenceMean_abs_le c active (Ioc_subset_Icc_self h))
  simp only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at bound
  refine (mul_le_mul_of_nonneg_left bound c.duration_pos.le).trans_eq ?_
  unfold rowCap areaError
  push_cast
  ring

/-- The weak row error per unit projected area, integrated in physical seconds
against the graph polynomial stored in the original receipt. -/
def physicalRowError (c : Trajectory) (k : BasisIndex) : ℝ :=
  ∫ t in startSeconds c..(startSeconds c + wordValue c.receipt.duration.bits.val),
    let η := storedGraph c.receipt c.admitted (t - startSeconds c)
    let τ := c.applied ((t - startSeconds c) / c.duration)
    normalizedMean c.parameters
      (graphRowDensity c.parameters .exact η τ k - graphRowDensity c.parameters .polynomial η τ k)

theorem rowError_physicalSeconds (c : Trajectory) (k : BasisIndex) :
    rowError c k = physicalRowError c k := by
  rw [rowError_eq_integral, physicalSeconds]
  simp only [physicalRowError, Trajectory.graph_stored]

/-- The rational clearance check places the physical graph strictly above
the bed throughout the original time interval. -/
theorem wet_on_physicalCell (c : Trajectory)
    (checked : 2 * heightCap c ^ 2 < c.parametersQ.depth ^ 2)
    {t : ℝ} (ht : t ∈ Icc (startSeconds c) (startSeconds c + wordValue c.receipt.duration.bits.val))
    (x : Horizontal) :
    -c.parameters.physical.1.depth < storedGraph c.receipt c.admitted (t - startSeconds c) x := by
  have hθ : (t - startSeconds c) / (c.duration : ℝ) ∈ Icc 0 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr ht.1) c.duration_pos.le, (div_le_iff₀ c.duration_pos).2 ?_⟩
    rw [one_mul, c.duration_word]
    linarith [ht.2]
  rw [← c.graph_stored]
  exact wet_of_heightCap c checked hθ x

/-- The rational bound applies to the physical graph on the full wet cell,
with affine Cartesian traction and the same reference-lid contribution. -/
theorem physical_rowError_le (c : Trajectory) {k : BasisIndex} (active : c.active k)
    (checked : 2 * heightCap c ^ 2 < c.parametersQ.depth ^ 2) :
    (∀ t ∈ Icc (startSeconds c) (startSeconds c + wordValue c.receipt.duration.bits.val), ∀ x,
      -c.parameters.physical.1.depth < storedGraph c.receipt c.admitted (t - startSeconds c) x) ∧
    |physicalRowError c k| ≤ (rowCap c k : ℝ) :=
  ⟨fun _ ht x => wet_on_physicalCell c checked ht x, by
    rw [← rowError_physicalSeconds]
    exact rowError_le c active⟩

end
end Navier.FreeSurfaceResponseCurl.GraphWindImpulse.TrueArea
