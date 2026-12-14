import Mathlib.Analysis.InnerProductSpace.PiL2
import Navier.HangingFaceFlux.RepairContract.FiniteComparison.Gram

/-! The algebraic error of a feasible old iterate controls the cost of freezing at that iterate. -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.FiniteComparison

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section OldSolve

variable (old : Submodule ℝ E) [old.HasOrthogonalProjection] {a q s d : E}

/-- A feasible correction solving the physical normal equations over the full old direction
space is the displacement from the supplied old iterate to the exact old minimizer. -/
theorem old_correction_eq_of_normal_equations (hs : s - a ∈ old) (hd : d ∈ old)
    (solves : ∀ v ∈ old, inner ℝ v d = inner ℝ v (q - s)) :
    affineMinimizer old a q - s = d := by
  have hproj : old.starProjection (q - s) = d :=
    Submodule.eq_starProjection_of_mem_orthogonal hd
      (Submodule.sub_mem_orthogonal_of_inner_right fun v => (solves v v.property).symm)
  rw [affineMinimizer, ← sub_add_sub_cancel q s a, map_add, hproj,
    old.starProjection_eq_self_iff.mpr hs]
  abel

/-- The squared physical norm of the correction is the exact algebraic error in the objective
of a feasible old iterate. -/
theorem old_error_sq_of_normal_equations (hs : s - a ∈ old) (hd : d ∈ old)
    (solves : ∀ v ∈ old, inner ℝ v d = inner ℝ v (q - s)) :
    ‖q - s‖ ^ 2 = minimumError old a q ^ 2 + ‖d‖ ^ 2 := by
  rw [feasible_error_sq old hs, old_correction_eq_of_normal_equations old hs hd solves]

/-- A checked Gram system certifies the squared algebraic gap. The generators span all old
directions, and the right-hand side pairs each generator with the physical residual `q - s`.
The field correction is determined even when the list of generators is redundant. -/
theorem old_gap_sq_of_gram {ι : Type*} [Fintype ι] (hs : s - a ∈ old) (w : ι → E)
    (spans : Submodule.span ℝ (Set.range w) = old) (M : Matrix ι ι ℝ) (r u : ι → ℝ)
    (mass : ∀ i j, M i j = inner ℝ (w i) (w j))
    (residual : ∀ i, r i = inner ℝ (w i) (q - s)) (solves : M *ᵥ u = r) :
    ‖affineMinimizer old a q - s‖ ^ 2 = u ⬝ᵥ r := by
  have hd : synthesis w u ∈ old := spans ▸ synthesis_mem_span w u
  have htests (i : ι) : inner ℝ (w i) (synthesis w u) = inner ℝ (w i) (q - s) := by
    rw [← residual, ← solves]
    simp only [synthesis, inner_sum, real_inner_smul_right, Matrix.mulVec, dotProduct, mass,
      mul_comm]
  have hspan : old ≤ (ℝ ∙ ((q - s) - synthesis w u))ᗮ := by
    rw [← spans]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (by
      rw [inner_sub_right, htests, sub_self])
  have hsolves : ∀ v ∈ old, inner ℝ v (synthesis w u) = inner ℝ v (q - s) := by
    intro v hv
    have h := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hspan hv)
    rw [inner_sub_right, sub_eq_zero] at h
    exact h.symm
  rw [old_correction_eq_of_normal_equations old hs hd hsolves, ← real_inner_self_eq_norm_sq,
    inner_synthesis w w u u M mass, solves]

end OldSolve

section FrozenComparison

variable (old fresh frozen : Submodule ℝ E)
  [old.HasOrthogonalProjection] [fresh.HasOrthogonalProjection] [frozen.HasOrthogonalProjection]
  {a q s c : E}

/-- Freezing at a feasible old iterate preserves fresh feasibility. The coarsened fresh field
is an old competitor, while the supplied iterate is the inherited frozen competitor. A squared
bound for each change gives a squared comparison for the common physical objective. -/
theorem frozen_approximate_sq_of_old_candidate (hold : old ≤ fresh) (hfrozen : frozen ≤ fresh)
    (hs : s - a ∈ old) (hc : c - a ∈ old) {coarseningSq gapSq : ℝ}
    (hcoarsen : ‖affineMinimizer fresh a q - c‖ ^ 2 ≤ coarseningSq)
    (hgap : ‖affineMinimizer old a q - s‖ ^ 2 ≤ gapSq) :
    minimumError fresh a q ^ 2 ≤ minimumError frozen s q ^ 2 ∧
      minimumError frozen s q ^ 2 ≤ minimumError fresh a q ^ 2 + coarseningSq + gapSq := by
  have hF : affineMinimizer frozen s q - a ∈ fresh := by
    rw [← sub_add_sub_cancel (affineMinimizer frozen s q) s a]
    exact fresh.add_mem (hfrozen (affineMinimizer_feasible frozen s q)) (hold hs)
  have hFresh := minimumError_le fresh (q := q) hF
  have hFrozen := minimumError_le frozen (q := q) (show s - s ∈ frozen by simp)
  have hOld := minimumError_le old (q := q) hc
  refine ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hFresh, ?_⟩
  calc
    minimumError frozen s q ^ 2 ≤ ‖q - s‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hFrozen
    _ = minimumError old a q ^ 2 + ‖affineMinimizer old a q - s‖ ^ 2 :=
      feasible_error_sq old hs
    _ ≤ ‖q - c‖ ^ 2 + gapSq :=
      add_le_add ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hOld) hgap
    _ = minimumError fresh a q ^ 2 + ‖affineMinimizer fresh a q - c‖ ^ 2 + gapSq := by
      rw [feasible_error_sq fresh (hold hc)]
    _ ≤ minimumError fresh a q ^ 2 + coarseningSq + gapSq :=
      add_le_add (add_le_add le_rfl hcoarsen) le_rfl

/-- A relative physical coarsening estimate gives the factor `1 + C ^ 2` in squared error,
with a separate bound for the old algebraic gap. -/
theorem frozen_approximate_competitive_of_old_candidate
    (hold : old ≤ fresh) (hfrozen : frozen ≤ fresh) (hs : s - a ∈ old) (hc : c - a ∈ old)
    {C gapSq : ℝ} (hC : 0 ≤ C)
    (hcoarsen : ‖affineMinimizer fresh a q - c‖ ≤ C * minimumError fresh a q)
    (hgap : ‖affineMinimizer old a q - s‖ ^ 2 ≤ gapSq) :
    minimumError fresh a q ^ 2 ≤ minimumError frozen s q ^ 2 ∧
      minimumError frozen s q ^ 2 ≤ (1 + C ^ 2) * minimumError fresh a q ^ 2 + gapSq := by
  have hcoarsenSq :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mpr hcoarsen
  rw [mul_pow] at hcoarsenSq
  obtain ⟨hlower, hupper⟩ :=
    frozen_approximate_sq_of_old_candidate old fresh frozen hold hfrozen hs hc hcoarsenSq hgap
  exact ⟨hlower, by rwa [add_mul, one_mul]⟩

/-- At zero fresh error and zero coarsening change, the frozen squared minimum is bounded by
the old algebraic gap alone. -/
theorem frozen_approximate_sq_le_of_zero_fresh
    (hold : old ≤ fresh) (hfrozen : frozen ≤ fresh) (hs : s - a ∈ old) (hc : c - a ∈ old)
    (hzero : minimumError fresh a q = 0) (hcoarsen : affineMinimizer fresh a q = c)
    {gapSq : ℝ} (hgap : ‖affineMinimizer old a q - s‖ ^ 2 ≤ gapSq) :
    minimumError frozen s q ^ 2 ≤ gapSq := by
  have hcoarsenSq : ‖affineMinimizer fresh a q - c‖ ^ 2 ≤ (0 : ℝ) := by simp [hcoarsen]
  simpa [hzero] using
    (frozen_approximate_sq_of_old_candidate old fresh frozen hold hfrozen hs hc hcoarsenSq hgap).2

end FrozenComparison

/-- In three physical orthogonal directions, a feasible old iterate with zero fresh error
and zero coarsening change has frozen squared error one. Testing only the second direction
of the old plane gives zero residual pairings while the old algebraic gap is one. -/
theorem zero_fresh_error_with_invisible_old_gap :
    let axis : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => EuclideanSpace.single i 1
    let s := axis 0
    let tested := ℝ ∙ axis 1
    let old := ℝ ∙ s ⊔ tested
    let fresh : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := ⊤
    let frozen := ℝ ∙ axis 2
    s - 0 ∈ old ∧ tested < old ∧
      (∀ v ∈ tested, inner ℝ v (0 - s) = 0) ∧
      minimumError fresh 0 0 = 0 ∧ affineMinimizer fresh 0 0 = 0 ∧
      minimumError frozen s 0 ^ 2 = 1 ∧ ‖affineMinimizer old 0 0 - s‖ ^ 2 = 1 ∧
      ∀ C : ℝ, ¬ minimumError frozen s 0 ^ 2 ≤ (1 + C ^ 2) * minimumError fresh 0 0 ^ 2 := by
  intro axis s tested old fresh frozen
  have hs : s ∈ old := (show ℝ ∙ s ≤ old from le_sup_left) (Submodule.mem_span_singleton_self s)
  have hnorm : ‖s‖ = 1 := by simp [s, axis]
  have horthogonal (j : Fin 3) (hj : j ≠ 0) : -s ∈ (ℝ ∙ axis j)ᗮ := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    simp [s, axis, EuclideanSpace.inner_single_left, hj]
  have hproper : tested < old := by
    refine lt_of_le_of_ne le_sup_right ?_
    intro heq
    have h := Submodule.inner_right_of_mem_orthogonal (heq.symm ▸ hs)
      (horthogonal 1 (by decide))
    rw [inner_neg_right, real_inner_self_eq_norm_sq, hnorm] at h
    norm_num at h
  have htests : ∀ v ∈ tested, inner ℝ v (0 - s) = 0 := by
    intro v hv
    rw [zero_sub]
    exact Submodule.inner_right_of_mem_orthogonal hv (horthogonal 1 (by decide))
  have hfresh : minimumError fresh 0 0 = 0 := by simp [minimumError, affineMinimizer]
  have hproj : frozen.starProjection (0 - s) = 0 := by
    apply Submodule.eq_starProjection_of_mem_orthogonal frozen.zero_mem
    simpa only [zero_sub, sub_zero] using horthogonal 2 (by decide)
  have hfrozen : minimumError frozen s 0 ^ 2 = 1 := by
    rw [minimumError, affineMinimizer, hproj, add_zero, zero_sub, norm_neg, hnorm, one_pow]
  refine ⟨by simpa using hs, hproper, htests, hfresh, by simp [affineMinimizer],
    hfrozen, by simp [affineMinimizer, hnorm], ?_⟩
  intro C
  simp [hfrozen, hfresh]

end

end Navier.HangingFaceFlux.RepairContract.FiniteComparison
