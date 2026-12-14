import Navier.HangingFaceFlux.RepairContract.FiniteComparison.SplitRT0.Constraints
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.SplitRT0.Integral

/-! The four-child arithmetic certificate supplies the comparison once the ambient fields
realize the checked moments and the continuous repairs agree on the named tests.
The physical instantiation is in `Navier.HangingFaceFlux.RepairContract.PhysicalRT0`. -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.SplitRT0

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev brokenSpace (w : Fin 16 → E) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range w)

abbrev homogeneousSpace (w : Fin 16 → E) : Submodule ℝ E :=
  ℝ ∙ synthesis w zReal

private theorem synthesis_smul (w : Fin 16 → E) (t : ℝ) (u : Fin 16 → ℝ) :
    synthesis w (t • u) = t • synthesis w u :=
  (Fintype.linearCombination ℝ w).map_smul t u

theorem homogeneousSpace_le_brokenSpace (w : Fin 16 → E) :
    homogeneousSpace w ≤ brokenSpace w := by
  intro v hv
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hv
  exact (brokenSpace w).smul_mem t (synthesis_mem_span w zReal)

/-- The coefficient equations give precisely the synthesized homogeneous repair space. -/
theorem mem_homogeneousSpace_iff (w : Fin 16 → E) (v : E) :
    v ∈ homogeneousSpace w ↔ ∃ u, Homogeneous u ∧ v = synthesis w u := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t • zReal, (homogeneous_iff _).2 ⟨t, rfl⟩, (synthesis_smul w t zReal).symm⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨t, rfl⟩ := (homogeneous_iff u).1 hu
    exact ⟨t, (synthesis_smul w t zReal).symm⟩

/-- The norm and pairing identities required of a realization of the assembled moments. -/
structure RealizesMoments (w : Fin 16 → E) (grad : Fin 24 → E) : Prop where
  mass : ∀ i j, realMatrix G i j = inner ℝ (w i) (w j)
  stiffness : ∀ i j, realMatrix S i j = inner ℝ (grad i) (grad j)
  coupling : ∀ i j, realMatrix B i j = inner ℝ (grad i) (w j)

/-- The checked matrices give a Gram certificate for every such realization. -/
def realizedCertificate (w : Fin 16 → E) (grad : Fin 24 → E)
    (moments : RealizesMoments w grad) :
    GramCertificate (brokenSpace w) (homogeneousSpace w) w grad (1 / 2) (Fin 15) where
  G := realMatrix G
  S := realMatrix S
  B := realMatrix B
  R := realMatrix R
  Y := realMatrix Y
  mass := moments.mass
  stiffness := moments.stiffness
  coupling := moments.coupling
  covers := by
    intro r hr
    have hspan := hr.1
    change r ∈ Submodule.span ℝ (Set.range w) at hspan
    rw [← Fintype.range_linearCombination, LinearMap.mem_range] at hspan
    obtain ⟨u, hu⟩ := hspan
    change synthesis w u = r at hu
    have ho : inner ℝ (synthesis w u) (synthesis w zReal) = 0 := by
      rw [hu]
      exact Submodule.inner_left_of_mem_orthogonal (Submodule.mem_span_singleton_self _) hr.2
    rw [inner_synthesis w w _ _ (realMatrix G) moments.mass] at ho
    obtain ⟨y, hy⟩ := residual_coordinates ho
    exact ⟨y, by rw [hy, hu]⟩
  solves := normal_equation_real
  comparison := comparison_psd

/-- The checked four-child rational matrices give the constant `√2` for any ambient
realization of the moments with nested affine repairs and the stated test agreement. -/
theorem comparison (w : Fin 16 → E) (grad : Fin 24 → E)
    (moments : RealizesMoments w grad) (Zc : Submodule ℝ E) [Zc.HasOrthogonalProjection]
    (nested : homogeneousSpace w ≤ Zc) {a q : E} (htarget : q - a ∈ brokenSpace w)
    (agrees : ∀ t : E, t - a ∈ Zc → ∀ i, inner ℝ (grad i) t = inner ℝ (grad i) a) :
    minimumError (homogeneousSpace w) a q ≤ Real.sqrt 2 * minimumError Zc a q ∧
      (minimumError (homogeneousSpace w) a q = 0 ↔ minimumError Zc a q = 0) := by
  letI : FiniteDimensional ℝ (Submodule.span ℝ (Set.range grad)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range grad)
  simpa using finite_comparison_of_gram Zc (homogeneousSpace_le_brokenSpace w) nested
    htarget agrees (realizedCertificate w grad moments) (by norm_num)

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.SplitRT0
