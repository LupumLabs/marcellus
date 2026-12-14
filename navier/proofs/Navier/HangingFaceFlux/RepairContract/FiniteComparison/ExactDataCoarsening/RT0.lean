import Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening
import Navier.HangingFaceFlux.RepairContract.OldOptimum.RingBound

/-! The whole-side RT₀ case in physical `L²`, with one common parent load. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening

open OldOptimum PhysicalRT0 Set
open TargetGap (Field Scalar HasH1Gradient conformingGradients)

noncomputable section

/-- Whole-side data leave the actual retained RT₀ neighbors fixed. -/
theorem rt0_ring_neighbors_eq {fine : Set Side} {r : FreshRing fine} {f : ℝ} {b : Faces}
    (h : r.Admissible f) (hdata : r.data = b.data f) (s : Side) (hs : s ∈ fine) :
    (r.coarsen h).neighbors s hs = r.neighbors s hs := by
  apply NeighborPair.project_eq_self
  obtain ⟨h0, h1⟩ := h.inner s hs
  rw [h0, h1, hdata, Side.normal_data, Side.normal_data]

private theorem h1_gradients_eq_closure :
    {q : Field | ∃ v : Scalar, HasH1Gradient v q} =
      (conformingGradients.topologicalClosure : Set Field) := by
  ext q
  constructor
  · rintro ⟨v, hv⟩
    exact h1_gradient_mem hv
  · intro hq
    change q ∈ closure (conformingGradients : Set Field) at hq
    obtain ⟨g, hg, hlim⟩ := mem_closure_iff_seq_limit.1 hq
    choose u hu heq using hg
    apply TargetGap.potential_of_limit u hu
    simpa only [← heq] using hlim

/-- All sixteen RT₀ layouts have exact constant-one cost when the parent normals
are whole-side constants. The norm in `changeSq` includes every retained neighbor. -/
theorem rt0_ring_changeSq_eq_gradientDistance_sq {fine : Set Side} {r : FreshRing fine}
    {f : ℝ} {b : Faces} (h : r.Admissible f) (hdata : r.data = b.data f) :
    r.changeSq h = Metric.infDist (fluxField r.patch)
      {q : Field | ∃ v : Scalar, HasH1Gradient v q} ^ 2 := by
  have hp : (r.coarsen h).parent = b.parent := by
    change (averagedFaces r.data).parent = b.parent
    rw [hdata, averaged_data]
  have ha : Admits (b.data f) r.patch := hdata ▸ h.patch
  have hDist := gradientDistance_eq_norm_sub
    (conformingGradients.le_topologicalClosure (parent_gradient b.parent)) (residual_orthogonal ha)
  rw [FreshRing.changeSq_eq h, hp, hdata, averaged_data, h1_gradients_eq_closure, hDist,
    norm_sub_rev]
  simp [Faces.data]

/-- On the isolated whole-side parent, the physical RT₀ fresh minimizer of an H¹
gradient target is already the inherited coarse realization. Its supported difference
is legal by the full source and trace equations, and Green's identity gives orthogonality. -/
theorem rt0_parent_discreteMin_eq {b : Faces} {f : ℝ} {u : Coeff}
    (hu : Admits (b.data f) u) {v : Scalar} {q : Field} (hq : HasH1Gradient v q) :
    discreteMin u q = fluxField b.parent.restrict := by
  let parent : ParentRestriction Field Field :=
    ⟨LinearMap.id, LinearIsometry.id, fun _ _ => rfl⟩
  have horth : discreteSpace ≤ conformingGradients.topologicalClosureᗮ := by
    rw [Submodule.orthogonal_closure]
    exact nested
  have hg := conformingGradients.le_topologicalClosure (parent_gradient b.parent)
  have hu' := (discrete_relative (b.parent.restriction_admits (coarsen_admits hu))
    (fluxField u)).mp ⟨u, hu, rfl⟩
  have hzero : discreteMin u q - fluxField b.parent.restrict ∈ discreteSpace := by
    rw [← sub_add_sub_cancel (discreteMin u q) (fluxField u) (fluxField b.parent.restrict)]
    exact discreteSpace.add_mem (affineMinimizer_feasible discreteSpace (fluxField u) q) hu'
  exact fresh_parent_eq_gradientAnchor parent discreteSpace horth hg (h1_gradient_mem hq) hzero hzero

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ExactDataCoarsening
