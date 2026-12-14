import Navier.HangingFaceFlux.RepairContract.FiniteComparison.RefinementHistory.ProjectionBudgets.FiniteLibrary
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Automatic subfamily regularity in a fixed finite-dimensional ambient Hilbert
space. The rows are the orthogonal residuals for the individual subspaces. Their
joint restriction to the orthogonal complement of the intersection is injective
and therefore bounded below. The same constant works for every common translate. -/

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison.ProjectionBudgets

noncomputable section

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Affine fibers with a common representative and prescribed homogeneous directions. -/
def affineFamily (spaces : ι → Submodule ℝ E) (a : E) (j : ι) : Set E :=
  {v | v - a ∈ spaces j}

private theorem finite_intersection_bound (spaces : ι → Submodule ℝ E) (s : Finset ι) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a u : E) (r : ℝ), 0 ≤ r →
      (∀ j ∈ s, ∃ v ∈ affineFamily spaces a j, ‖u - v‖ ≤ r) →
      ∃ z, (∀ j ∈ s, z ∈ affineFamily spaces a j) ∧ ‖u - z‖ ≤ K * r := by
  classical
  let I : Submodule ℝ E := ⨅ j : s, spaces j
  let rows : Iᗮ →ₗ[ℝ] (s → E) := LinearMap.pi fun j : s =>
    (spaces j)ᗮ.starProjection.toLinearMap.comp Iᗮ.subtype
  have ker : LinearMap.ker rows = ⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    rw [Submodule.mem_bot]
    have mem : (v : E) ∈ I := by
      change (v : E) ∈ ⨅ j : s, spaces j
      simp only [Submodule.mem_iInf]
      intro j
      have he := congrFun (LinearMap.mem_ker.mp hv) j
      change (spaces j)ᗮ.starProjection (v : E) = 0 at he
      rw [Submodule.starProjection_orthogonal_val, sub_eq_zero] at he
      exact (spaces j).starProjection_eq_self_iff.mp he.symm
    exact (Submodule.mem_left_iff_eq_zero_of_disjoint I.orthogonal_disjoint).mp mem
  obtain ⟨K, _, hK⟩ := rows.exists_antilipschitzWith ker
  refine ⟨K, K.coe_nonneg, ?_⟩
  intro a u r hr near
  let q := I.starProjection (u - a)
  let w : Iᗮ := ⟨u - a - q, I.sub_starProjection_mem_orthogonal _⟩
  have qmem (j : s) : q ∈ spaces j :=
    (iInf_le (fun j : s => spaces j) j : I ≤ spaces j) (I.starProjection_apply_mem _)
  refine ⟨a + q, fun j hj => ?_, ?_⟩
  · change a + q - a ∈ spaces j
    simpa only [add_sub_cancel_left] using qmem ⟨j, hj⟩
  · have small : ‖rows w‖ ≤ r := by
      apply (pi_norm_le_iff_of_nonneg hr).2
      intro j
      obtain ⟨v, hv, dist⟩ := near j j.property
      have hq := (spaces j).starProjection_orthogonal_apply_eq_zero (qmem j)
      have hv' := (spaces j).starProjection_orthogonal_apply_eq_zero hv
      have he := congrArg (spaces j)ᗮ.starProjection (show u - a = (u - v) + (v - a) by abel)
      rw [map_add, hv', add_zero] at he
      change ‖(spaces j)ᗮ.starProjection (u - a - q)‖ ≤ r
      rw [map_sub, hq, sub_zero, he]
      exact ((spaces j)ᗮ.norm_starProjection_apply_le _).trans dist
    have bound := (ZeroHomClass.bound_of_antilipschitz rows hK w).trans
      (mul_le_mul_of_nonneg_left small K.coe_nonneg)
    change ‖u - a - q‖ ≤ K * r at bound
    rwa [← sub_sub]

/-- One finite regularity constant covers every subfamily and every common affine
translate in the fixed metric. It can depend on the geometry of the library. -/
theorem exists_subfamilyRegular_affine (spaces : ι → Submodule ℝ E) (library : Finset ι) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a : E, SubfamilyRegular (affineFamily spaces a) library K := by
  classical
  choose C nonnegative resolves using finite_intersection_bound spaces
  refine ⟨∑ s ∈ library.powerset, C s, Finset.sum_nonneg fun s _ => nonnegative s, ?_⟩
  intro a s hs u r hr near
  obtain ⟨z, hz, bound⟩ := resolves s a u r hr near
  exact ⟨z, hz, bound.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => nonnegative j) (Finset.mem_powerset.mpr hs)) hr)⟩

/-- A fixed finite library bounds the endpoint displacement for every word,
including repetitions and arbitrary common affine translates. -/
theorem finite_library_affine_displacement (spaces : ι → Submodule ℝ E) (library : Finset ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : E) (label : ℕ → ι) (x : ℕ → E) (n : ℕ),
      (∀ i < n, label i ∈ library) →
      (∀ i < n, x (i + 1) = affineMinimizer (spaces (label i)) a (x i)) →
      ‖x 0 - x n‖ ^ 2 ≤ C ^ 2 * squaredLoss x n := by
  obtain ⟨K, hK, regular⟩ := exists_subfamilyRegular_affine spaces library
  refine ⟨libraryFactor K library.card, libraryFactor_nonneg hK _, ?_⟩
  intro a label x n allowed step
  apply displacement_sq_le_of_subfamilyRegular _ library hK (regular a) label x n allowed
  · intro i hi
    rw [step i hi]
    exact affineMinimizer_feasible _ _ _
  · intro i hi z hz
    rw [step i hi]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [feasible_error_sq (spaces (label i)) (q := x i) hz]
    exact le_add_of_nonneg_left (sq_nonneg _)

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison.ProjectionBudgets
