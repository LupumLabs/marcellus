import Navier.HangingFaceFlux.RepairContract.FiniteComparison.Defect
import Navier.HangingFaceFlux.RepairContract.OldOptimum.RingDetector.RT0
import Navier.HangingFaceFlux.RepairContract.OldOptimum.RingDetector.Space
import Navier.HangingFaceFlux.RepairContract.OldOptimum.RingGram
import Navier.HangingFaceFlux.RepairContract.PolynomialCauchy.Physical

/-! The gradient error on the parent controls the physical RT₀ one-ring correction. -/

open InnerProductSpace

namespace Navier.HangingFaceFlux.RepairContract.OldOptimum

open PhysicalRT0
open TargetGap (Field Scalar WeakGradient rotatedField unitSquare)

noncomputable section

namespace RingDetector

private def parentTests : Set Field :=
  {z | ∃ (ψ : ℂ → ℝ) (hψ : ContDiff ℝ 2 ψ),
    (∀ x ∉ unitSquare.interior, ψ x = 0) ∧ z = rotatedField ψ hψ}

private theorem patchDefect_zero (u : PatchSpace)
    (h : ∀ z ∈ parentTests, ⟪z, patchField u⟫_ℝ = 0) : patchDefect u = 0 := by
  have hu := (admits_patchData_iff u).2 u.property
  have ht : PolynomialCauchy.DetectorVanishes (polynomialPatch u) := by
    intro ψ hψ h0
    rw [fluxField_polynomialPatch, real_inner_comm, ← patchField_apply u]
    exact h _ ⟨ψ, hψ, h0, rfl⟩
  obtain ⟨p, _, _, hp⟩ := PolynomialCauchy.detector_parent (polynomialPatch_isRT u (0, 0))
    (polynomialPatch_divergence hu fun _ => rfl)
    (polynomialPatch_vertical hu) (polynomialPatch_horizontal hu) ht
  rw [patchDefect_apply, averaged_parent_eq_of_polynomialPatch hu hp, sub_self]

/-- The averaged-face parent modification is bounded in physical L² by the distance
to any weak gradient. One constant works for all common loads and boundary data. -/
theorem exists_parent_bound_of_weakGradient :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d : Data} {u : Coeff} {f : ℝ} {v : Scalar} {q : Field},
      Admits d u → (∀ c, d.source c = f) → WeakGradient v q →
      ‖fluxField u - fluxField ((averagedFaces d).parent.restrict)‖ ≤ C * ‖fluxField u - q‖ := by
  obtain ⟨n, test, htest, C, hC, bound⟩ :=
    FiniteComparison.exists_finite_pairing_bound patchField patchDefect parentTests patchDefect_zero
  refine ⟨C, hC, ?_⟩
  intro d u f v q hu hf hq
  have hdata := patchData_eq hu hf
  let a : PatchSpace := ⟨u, (admits_patchData_iff u).1 (hdata ▸ hu)⟩
  have hqtest (i : Fin n) : ⟪test i, q⟫_ℝ = 0 := by
    obtain ⟨ψ, hψ, h0, he⟩ := htest i
    rw [he, real_inner_comm]
    exact hq.inner_rotatedField_eq_zero ψ hψ h0
  simpa only [patchField_apply, patchDefect_apply, a, hdata] using bound a q hqtest

end RingDetector

/-- The same parent tests control every one-ring layout, including zero gradient error. -/
theorem FreshRing.exists_changeSq_le_of_weakGradient :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {fine : Set Side} (r : FreshRing fine) {f : ℝ}
      (h : r.Admissible f) {v : Scalar} {q : Field}, WeakGradient v q →
      r.changeSq h ≤ K * ‖fluxField r.patch - q‖ ^ 2 := by
  refine ⟨100, by norm_num, ?_⟩
  intro fine r f h v q hq
  exact FreshRing.changeSq_le_100_of_weakGradient h hq

/-- A parent that is already a weak gradient incurs zero change on the entire ring. -/
theorem FreshRing.changeSq_eq_zero_of_weakGradient {fine : Set Side} {r : FreshRing fine}
    {f : ℝ} (h : r.Admissible f) {v : Scalar} (hq : WeakGradient v (fluxField r.patch)) :
    r.changeSq h = 0 := by
  obtain ⟨_, _, bound⟩ := exists_changeSq_le_of_weakGradient
  refine le_antisymm (by simpa using bound r h hq) ?_
  classical
  have hn (s : Side) : 0 ≤ r.neighborCost h s := by
    by_cases hs : s ∈ fine
    · rw [neighborCost, dif_pos hs]
      change 0 ≤ (r.neighbors s hs).changeSq (r.neighbors s hs).project s
      rw [NeighborPair.project_changeSq]
      positivity
    · simp [neighborCost, hs]
  unfold changeSq
  exact add_nonneg (sq_nonneg _) (add_nonneg (add_nonneg (add_nonneg (hn .west) (hn .east))
    (hn .south)) (hn .north))

end
end Navier.HangingFaceFlux.RepairContract.OldOptimum
