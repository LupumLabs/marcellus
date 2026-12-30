import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBinarySlice
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMomentFrame

/-! # Rotate a weak derivative direction to the first axis

The orthogonal change of frame preserves all operator norms and the
physical scale. One common rotation for the entire sample suffices.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBinaryFrame

open Electrostatics Conditioned SplitScale BranchSpectrum BranchCuspImplicit
open BranchFlatRay BranchBinarySlice HeightMomentFrame Filter Topology

set_option autoImplicit false
noncomputable section

variable {n K L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

private theorem op {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Frame) {F G : Space →L[ℝ] E} (same : ∀ z, ‖G (U z)‖ = ‖F z‖) :
    ‖G‖ = ‖F‖ := by
  apply le_antisymm
  · apply G.opNorm_le_bound (norm_nonneg _)
    intro y
    obtain ⟨z,rfl⟩ := U.surjective y
    rw [same,U.norm_map]
    exact F.le_opNorm z
  apply F.opNorm_le_bound (norm_nonneg _)
  intro z
  rw [← same]
  exact (G.le_opNorm _).trans_eq (by rw [U.norm_map])

theorem flat (U : Frame) (off : ∀ i, x ≠ p i) (base : Flat p q x L) :
    Flat (U ∘ p) q (U x) L := by
  have eq : ‖J (U ∘ p) q (U x)‖ = ‖J p q x‖ := op U fun z => by
    rw [J,J,derivative U off,U.norm_map]
  unfold Flat
  rw [slope_eq]
  change (2:ℝ)^L * ‖J (U ∘ p) q (U x)‖ ≤ _
  rw [eq]
  exact base

theorem conjugate (U : Frame) (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (u v : Space) :
    H (U ∘ p) q (U x) (U u) (U v) = U (H p q x u v) := by
  obtain ⟨d,near⟩ := BranchFlatRayAxis.along off q u
  obtain ⟨d',_⟩ := BranchFlatRayAxis.along
    (p := U ∘ p) (x := U x) (fun i => U.injective.ne (off i)) q (U u)
  have src := d.clm_apply (hasDerivAt_const 0 v)
  have dst := d'.clm_apply (hasDerivAt_const 0 (U v))
  simp only [map_zero,add_zero] at src dst
  have strong := U.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 src
  apply dst.unique (strong.congr_of_eventuallyEq ?_)
  filter_upwards [near] with t ht
  change J (U ∘ p) q (U x + t • U u) (U v) = U (J p q (x + t • u) v)
  rw [← map_smul,← map_add]
  exact derivative U ht q v

theorem slice (U : Frame) (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (u : Space) :
    ‖H (U ∘ p) q (U x) (U u)‖ = ‖H p q x u‖ := op U fun v => by
  rw [conjugate U off,U.norm_map]

variable [NeZero n]

theorem large (U : Frame) (off : ∀ i, x ≠ p i) (base : Large p q x K) :
    Large (U ∘ p) q (U x) K := by
  have eq : ‖H (U ∘ p) q (U x)‖ = ‖H p q x‖ := op U (slice U off q)
  rw [Large,slope_eq,gap_eq,eq]
  exact base

theorem rotate (live : ∃ i, q i ≠ 0) (off : ∀ i, x ≠ p i)
    (miss : ¬ SecondGain p q x K) :
    ∃ U : Frame, BranchBinaryTensor.weak
      (BranchFlatDualPhysical.tensor (U ∘ p) q (U x)) ((2:ℝ)^K)⁻¹ := by
  obtain ⟨e,unit,h⟩ := direction miss
  obtain ⟨U,hu⟩ := place unit
  refine ⟨U,BranchBinarySlice.small live (fun i => U.injective.ne (off i)) ?_⟩
  change U e = basis 0 at hu
  rw [← hu,slice U off,gap_eq,slope_eq]
  exact h

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchBinaryFrame
