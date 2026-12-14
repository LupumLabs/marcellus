import Navier.HangingFaceFlux.NineCell.Excess.Decomposition

/-! The one-level detail estimate. The spaces, trace mass and fields are
data of the native refinement. Only bubble-bubble and bubble-face
orthogonality enter the proof. -/

namespace Navier.HangingFaceFlux.NineCell.Excess.Hierarchy

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] {β φ : Type*}

private theorem norm_sum_bubbles_sq (s : Finset β) (b : β → X)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℝ (b i) (b j) = 0) :
    ‖∑ i ∈ s, b i‖ ^ 2 = ∑ i ∈ s, ‖b i‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum, Finset.sum_eq_single_of_mem i hi (fun j hj hji => h i hi j hj hji.symm),
    real_inner_self_eq_norm_sq]

/-- After restriction to the physical ambient space by `P`, these fields lie
in the predeclared bubble and face patches. `traceMass` represents the child
volume times the sum of the four squared interface normal values. -/
structure Detail (P : X →ₗᵢ[ℝ] E) (B : Finset β) (F : Finset φ)
    (W : β → Submodule ℝ E) (H : φ → Submodule ℝ E) (d : X) where
  bubble : β → X
  face : φ → X
  traceMass : φ → ℝ
  bubble_mem : ∀ i ∈ B, P (bubble i) ∈ W i
  face_mem : ∀ i ∈ F, P (face i) ∈ H i
  sum_eq : (∑ i ∈ B, bubble i) + (∑ i ∈ F, face i) = d
  bubbles_orthogonal : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → inner ℝ (bubble i) (bubble j) = 0
  bubble_face_orthogonal : ∀ i ∈ B, ∀ j ∈ F, inner ℝ (bubble i) (face j) = 0
  lift_cost : ∀ i ∈ F, ‖face i‖ ^ 2 ≤ (8/3 : ℝ) * traceMass i
  trace_cost : ∑ i ∈ F, traceMass i ≤ 2 * ‖d‖ ^ 2

variable {P : X →ₗᵢ[ℝ] E} {B : Finset β} {F : Finset φ}
  {W : β → Submodule ℝ E} {H : φ → Submodule ℝ E} {d : X}

/-- The evaluated one-level constant for separate unit-weight patch costs. -/
theorem Detail.cost (a : Detail P B F W H d) :
    (∑ i ∈ B, ‖a.bubble i‖ ^ 2) + (∑ i ∈ F, ‖a.face i‖ ^ 2) ≤ (19/3 : ℝ) * ‖d‖ ^ 2 := by
  have horth : inner ℝ (∑ i ∈ B, a.bubble i) (∑ j ∈ F, a.face j) = 0 := by
    rw [sum_inner]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [inner_sum]
    exact Finset.sum_eq_zero fun j hj => a.bubble_face_orthogonal i hi j hj
  have hsplit := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  simp only [← pow_two, a.sum_eq, norm_sum_bubbles_sq _ _ a.bubbles_orthogonal] at hsplit
  have hfaces := Finset.sum_le_sum a.lift_cost
  rw [← Finset.mul_sum] at hfaces
  linarith [a.trace_cost, sq_nonneg ‖∑ j ∈ F, a.face j‖]

/-- The detail witnesses a stable decomposition into the declared ambient
subspaces indexed by the disjoint union of bubble and interface labels. -/
theorem Detail.stable_parts (a : Detail P B F W H d) :
    ∃ p : β ⊕ φ → X,
      (∀ i ∈ B.disjSum F, P (p i) ∈ Sum.elim W H i) ∧
      (∑ i ∈ B.disjSum F, p i) = d ∧
      (∑ i ∈ B.disjSum F, ‖p i‖ ^ 2) ≤ (19/3 : ℝ) * ‖d‖ ^ 2 := by
  refine ⟨Sum.elim a.bubble a.face, ?_, ?_, ?_⟩
  · rintro (i | j) h
    · exact a.bubble_mem i (by simpa using h)
    · exact a.face_mem j (by simpa using h)
  · simpa only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr] using a.sum_eq
  · simpa only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr] using a.cost

end Navier.HangingFaceFlux.NineCell.Excess.Hierarchy
