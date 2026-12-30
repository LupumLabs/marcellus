import Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Statement

/-! # Axis exclusion and side balance

The trace on the plane is the sum W of the Coulomb weights. At an in-plane crest W < 0.
At an equilibrium x, W times the signed transverse coordinate of x is the corresponding
weighted sum of the site coordinates. Thus a crest above the axis requires a positive site
below it. This argument needs no positive site off the axis as an input.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Geometry

open Electrostatics Finset Challenge Lone Offplane Statement
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v e x : Space} {b : ℝ} {k l : Fin n}

/-- Every plane containing the two distinct sites admits an oriented frame. -/
theorem exists_frame (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) (kl : p k ≠ p l) :
    ∃ e, Frame p k l v b e := by
  obtain ⟨e, ne, tangent, perp⟩ := Twin.exists_perp v (p l - p k)
  exact ⟨e, hv, level, kl, tangent, (real_inner_comm _ _).trans perp, ne⟩

/-- Flipping the transverse vector exchanges the two open sides. -/
theorem reverse (f : Frame p k l v b e) : Frame p k l v b (-e) :=
  ⟨f.unit, f.level, f.distinct, by rw [inner_neg_right, f.tangent, neg_zero],
    by rw [inner_neg_left, f.perp, neg_zero], neg_ne_zero.mpr f.nonzero⟩

/-- On the marked line the transverse coordinate vanishes. -/
theorem height_zero_of_mem_line (f : Frame p k l v b e) (hx : x ∈ line[ℝ, p k, p l]) :
    ⟪e, x - p k⟫ = 0 := by
  obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right,
    real_inner_smul_right, f.perp, mul_zero]

/-- On the plane, an equilibrium is counted exactly when its weight sum is strictly
negative and its fold is positive. -/
theorem mem_iff_fold (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) :
    x ∈ maxima p q v b ↔ x ∈ equilibria q p ∧ ⟪v, x⟫ = b ∧
      ∑ j, weight p q x j < 0 ∧ 0 < fold p q x := by
  exact and_congr_right fun eq => and_congr_right fun onPlane =>
    crest_iff hv level onPlane (mem_iff.mp eq).1

/-- The weight sum is strictly negative at every counted point. -/
theorem mass_neg (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (hx : x ∈ maxima p q v b) : ∑ j, weight p q x j < 0 :=
  ((mem_iff_fold hv level).mp hx).2.2.1

/-- In-plane crests belong to the ambient set used by T1. -/
theorem maxima_subset (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b) :
    maxima p q v b ⊆ {x ∈ light p q | Down p q v x} :=
  fun _ hx => ⟨⟨hx.1, (mass_neg hv level hx).le⟩, hx.2.2⟩

/-- A negative definite planar Hessian is impossible at a light equilibrium on the axis.
The transverse vector there is orthogonal to both marked displacements. -/
theorem off_axis (f : Frame p k l v b e) (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j)
    (hx : x ∈ maxima p q v b) : ⟪e, x - p k⟫ ≠ 0 := by
  intro zero
  have nonneg : ∀ j ∉ ({k, l} : Finset (Fin n)), 0 ≤ q j := by
    intro j hj
    rw [mem_insert, mem_singleton, not_or] at hj
    exact (pos j hj.1 hj.2).le
  have down := hx.2.2 e f.tangent f.nonzero
  refine down.not_ge (Twin.transverse nonneg (maxima_subset f.unit f.level hx).1 ?_)
  intro j hj
  rw [real_inner_comm]
  rcases mem_insert.mp hj with rfl | h
  · exact zero
  rw [mem_singleton.mp h, ← sub_sub_sub_cancel_right x (p l) (p k), inner_sub_right,
    zero, f.perp, sub_self]

/-- In particular no in-plane crest belongs to the affine line through the marked sites. -/
theorem not_mem_line (f : Frame p k l v b e) (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j)
    (hx : x ∈ maxima p q v b) : x ∉ line[ℝ, p k, p l] :=
  fun h => off_axis f pos hx (height_zero_of_mem_line f h)

/-- Project the field equation onto any direction e about any origin o. -/
theorem balance (hx : x ∈ equilibria q p) (o e : Space) :
    (∑ j, weight p q x j) * ⟪e, x - o⟫ = ∑ j, weight p q x j * ⟪e, p j - o⟫ := by
  have h := congrArg (fun z => ⟪e, z⟫) (mem_iff.mp hx).2
  simp only [field, inner_sum, real_inner_smul_right, inner_zero_right] at h
  rw [← sub_eq_zero, sum_mul, ← sum_sub_distrib, ← h]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sub, ← inner_sub_right, sub_sub_sub_cancel_right]

/-- At an in-plane crest on the open side of e, the weighted height sum is negative. -/
theorem height_sum_neg (f : Frame p k l v b e)
    (hx : x ∈ above (maxima p q v b) (p k) e) :
    ∑ j, weight p q x j * ⟪e, p j - p k⟫ < 0 := by
  rw [← balance hx.1.1]
  exact mul_neg_of_neg_of_pos (mass_neg f.unit f.level hx.1) hx.2

/-- A crest on the open side of e requires a positive site on the opposite open side. -/
theorem opposite_source (f : Frame p k l v b e) (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j)
    (hx : (above (maxima p q v b) (p k) e).Nonempty) :
    (sources p q (p k) (-e)).Nonempty := by
  obtain ⟨x, h⟩ := hx
  by_contra empty
  apply (height_sum_neg f h).not_ge
  refine sum_nonneg fun j _ => ?_
  by_cases jk : j = k
  · rw [jk, sub_self, inner_zero_right, mul_zero]
  by_cases jl : j = l
  · rw [jl, f.perp, mul_zero]
  have up : 0 ≤ ⟪e, p j - p k⟫ := by
    by_contra! below
    exact empty ⟨j, pos j jk jl, by rw [inner_neg_left]; exact neg_pos.mpr below⟩
  exact mul_nonneg (div_nonneg (pos j jk jl).le (pow_nonneg dist_nonneg _)) up

/-- An empty opposite side for positive sites forces an empty side for crests. -/
theorem empty_above (f : Frame p k l v b e) (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j)
    (empty : sources p q (p k) (-e) = ∅) : above (maxima p q v b) (p k) e = ∅ := by
  by_contra h
  exact (opposite_source f pos (Set.nonempty_iff_ne_empty.mpr h)).ne_empty empty

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Reduction.Geometry
