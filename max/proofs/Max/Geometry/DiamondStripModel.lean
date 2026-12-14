import Max.Geometry.DiamondStripModelFields
import Max.Remeshing.RemeshingProjectionDiamondOrder

/-! # A Hilbert space for the diamond Gram family

All parameters are doubled coordinates. `Model`, `tail` and `read` are those of
`Max.DiamondStripModelFields`: `Model` is `L²([-1, 1])⁴`, `tail r n` is the class of
`w ↦ 1_{w ≥ r} Λ(w) n` with `Λ(w)ᵀ Λ(w) = m(w)` checked there, and `read` is the class of
`w ↦ (w/3, w/3, -w/6, 0)`. Lean checks the `w` integrals; it does not check the `Y` integrals
behind `m(w)` and the read density, and it does not check the tie from this model to the Whitney
projectors of the physical diamond: the doubling of coordinates, the reduction by the reflection
across the seam, and the identification of `mesh a` with the even part of the Whitney mass
projector at center `a / 2`.

`common` is spanned by the three fields `tail (-1) (Pi.single k 1)`. For every real `a`,
`jumpField a j` is `tail a (jumpColumn a j) - tail (-1) (commonPart a j)`, with `jumpColumn a j`
column `j` of `jump a` and `commonPart a j = momentInverse *ᵥ (moment a *ᵥ jumpColumn a j)`, and
`mesh a` is the orthogonal projection onto `common` plus the span of `jumpField a`.
`⟪jumpField s i, jumpField t j⟫_ℝ = gram s t i j` for all `-1 ≤ s ≤ t ≤ 1` (`realizes`), and
`crossGram s t i j` for all `s, t ∈ [-1, 1]` (`inner_jumpField`). For `a ∈ [-1, 1]`,
`⟪read, jumpField a j⟫_ℝ = load a j` (`read_jumpField`); `read` and every such `jumpField a j`
are orthogonal to `common` (`read_mem_orthogonal`, `jumpField_mem_orthogonal`).

`closed_read_le`: for every word of the projectors `mesh` whose targets have centers in
`[-1/4, 1/4]` (`Visits centers mesh τ w`) and whose last center is `τ w.length = a`, and every input
`x` with `mesh a x = x`, the absolute signed read of `read` is at most the norm of the orthogonal
projection of `read` onto the span of `jumpField a` times the root of twice the loss. No other
hypothesis remains.

For `a ∈ [-1, 1]` the square of that norm is
`activeNormSq a = (1 - a^2) (9 a^4 - 7 a^2 + 34) / (36 (a^6 + 4 a^4 + 3 a^2 + 8))`
(`activeNorm_sq`). By `Max.DiamondStripModelFields`, `activeNormSq 0 = 17/144`,
`activeNormSq b < activeNormSq a` whenever `|a| < |b| ≤ 1`, and `activeNormSq a ≤ 17/144` for every
real `a`. So for `a ∈ [-1, 1]` the squared constant is at most `17/144`, below
`‖read‖ ^ 2 = 1/6` (`activeNorm_sq_lt_read`). Remark, not checked by Lean: in the physical
normalization Grams carry a factor `1/2` and loads a factor `1/4`, so squared read norms are `1/8`
of these doubled values, and `17/1152` at `a = 0`.
-/

namespace Max.DiamondStripModel

open MeasureTheory Set Matrix RemeshingProjectionCycle RemeshingProjectionGramOrder
  RemeshingProjectionDiamondOrder SimplexBernsteinDiamond
open scoped InnerProductSpace

set_option autoImplicit false
set_option Elab.async false

section Spaces

/-- The span of the three fields `tail (-1) (Pi.single k 1)`. -/
noncomputable def common : Submodule ℝ Model :=
  Submodule.span ℝ (Set.range fun k : Fin 3 => tail (-1) (Pi.single k 1))

/-- `momentInverse *ᵥ (moment a *ᵥ jumpColumn a j)`, for every real `a`. -/
noncomputable def commonPart (a : ℝ) (j : Fin 2) : Fin 3 → ℝ :=
  momentInverse *ᵥ (moment a *ᵥ jumpColumn a j)

/-- `tail a (jumpColumn a j) - tail (-1) (commonPart a j)`, for every real `a`; for
`a ∈ [-1, 1]` it is orthogonal to `common` (`jumpField_mem_orthogonal`). -/
noncomputable def jumpField (a : ℝ) (j : Fin 2) : Model :=
  tail a (jumpColumn a j) - tail (-1) (commonPart a j)

/-- `common` plus the span of `jumpField a`, for every real `a`. -/
noncomputable def meshSpace (a : ℝ) : Submodule ℝ Model :=
  common ⊔ Submodule.span ℝ (Set.range (jumpField a))

/-- `common` is finite-dimensional. -/
instance common_finiteDimensional : FiniteDimensional ℝ common :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- `meshSpace a` is finite-dimensional, for every real `a`. -/
instance meshSpace_finiteDimensional (a : ℝ) : FiniteDimensional ℝ (meshSpace a) := by
  haveI : FiniteDimensional ℝ (Submodule.span ℝ (Set.range (jumpField a))) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  unfold meshSpace
  infer_instance

/-- `meshSpace a` has an orthogonal projection, for every real `a`. -/
instance meshSpace_hasOrthogonalProjection (a : ℝ) : (meshSpace a).HasOrthogonalProjection :=
  inferInstance

/-- The orthogonal projection onto `meshSpace a`, for every real `a`. -/
noncomputable def mesh (a : ℝ) : Projection Model := Projection.ofSubmodule (meshSpace a)

/-- The orthogonal projection onto the orthogonal complement of `common`. -/
noncomputable def uncommon : Projection Model := Projection.ofSubmodule commonᗮ

private theorem mem_orthogonal_common {y : Model}
    (h : ∀ k : Fin 3, ⟪tail (-1) (Pi.single k 1), y⟫_ℝ = 0) : y ∈ commonᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  refine Submodule.span_induction (fun z hz => ?_) (by simp) (fun u v _ _ hu hv => by
    rw [inner_add_left, hu, hv, add_zero]) (fun r u _ hu => by
    rw [real_inner_smul_left, hu, mul_zero]) hu
  obtain ⟨k, rfl⟩ := hz
  exact h k

/-- For `a ∈ [-1, 1]`, every `jumpField a j` is orthogonal to `common`. -/
theorem jumpField_mem_orthogonal {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) (j : Fin 2) :
    jumpField a j ∈ commonᗮ := by
  refine mem_orthogonal_common fun k => ?_
  rw [jumpField, inner_sub_right, inner_tail neg_one_mem ha, inner_tail neg_one_mem neg_one_mem,
    max_eq_right ha.1, max_self, commonPart, moment_neg_one_inverse, sub_self]

/-- `read` is orthogonal to `common`. -/
theorem read_mem_orthogonal : read ∈ commonᗮ := by
  refine mem_orthogonal_common fun k => ?_
  have zero : readMoment (-1) = 0 := by
    funext i
    fin_cases i <;> simp [readMoment]
  rw [real_inner_comm, inner_read_tail neg_one_mem, zero, zero_dotProduct]

private theorem span_le_orthogonal {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    Submodule.span ℝ (Set.range (jumpField a)) ≤ commonᗮ :=
  Submodule.span_le.mpr (Set.range_subset_iff.mpr (jumpField_mem_orthogonal ha))

/-- For `a ∈ [-1, 1]` and `y` orthogonal to `common`, `mesh a y` is the orthogonal projection of
`y` onto the span of `jumpField a`. -/
theorem mesh_eq_of_mem_orthogonal {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) {y : Model}
    (hy : y ∈ commonᗮ) :
    mesh a y = (Submodule.span ℝ (Set.range (jumpField a))).starProjection y := by
  set B := Submodule.span ℝ (Set.range (jumpField a))
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.mem_sup_right (Submodule.starProjection_apply_mem B y)) fun v hv => ?_
  obtain ⟨c, hc, β, hβ, rfl⟩ := Submodule.mem_sup.mp hv
  rw [inner_add_right, B.starProjection_inner_eq_zero y β hβ, add_zero, inner_sub_left,
    Submodule.inner_left_of_mem_orthogonal hc hy,
    Submodule.inner_left_of_mem_orthogonal hc
      (span_le_orthogonal ha (Submodule.starProjection_apply_mem B y)), sub_zero]

end Spaces

section Gram

/-- `⟪jumpField s i, jumpField t j⟫_ℝ = gram s t i j` for all `-1 ≤ s ≤ t ≤ 1`. -/
theorem realizes : Realizes (Icc (-1 : ℝ) 1) jumpField gram := by
  intro s hs t ht hst i j
  rw [jumpField, jumpField, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_tail hs ht, inner_tail hs neg_one_mem, inner_tail neg_one_mem ht,
    inner_tail neg_one_mem neg_one_mem, max_eq_right hst, max_eq_left hs.1, max_eq_right ht.1,
    max_self, gram_eq, jump_entry, commonPart, commonPart]
  exact moment_bridge s t _ _

private theorem centers_subset : centers ⊆ Icc (-1 : ℝ) 1 :=
  fun _ h => ⟨by linarith [h.1], by linarith [h.2]⟩

/-- `realizes` restricted to `centers = [-1/4, 1/4]`. -/
theorem realizes_centers : Realizes centers jumpField gram :=
  fun s hs t ht hst => realizes s (centers_subset hs) t (centers_subset ht) hst

/-- For all `s, t ∈ [-1, 1]`, `⟪jumpField s i, jumpField t j⟫_ℝ = crossGram s t i j`. -/
theorem inner_jumpField {s t : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Icc (-1 : ℝ) 1)
    (i j : Fin 2) : ⟪jumpField s i, jumpField t j⟫_ℝ = crossGram s t i j := by
  rcases le_or_gt s t with hst | hst
  · rw [crossGram_of_le hst, realizes s hs t ht hst]
  · rw [crossGram_of_lt hst, transpose_apply, ← realizes t ht s hs hst.le, real_inner_comm]

/-- `⟪read, jumpField a j⟫_ℝ = load a j` for `a ∈ [-1, 1]`. -/
theorem read_jumpField {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) (j : Fin 2) :
    ⟪read, jumpField a j⟫_ℝ = load a j := by
  rw [jumpField, inner_sub_right, inner_read_tail ha, inner_read_tail neg_one_mem, load_eq]
  fin_cases j <;> simp [readMoment, jumpColumn, jump, dotProduct, Fin.sum_univ_three]

end Gram

section Words

private theorem mesh_apply (a : ℝ) (y : Model) : mesh a y = (meshSpace a).starProjection y := rfl

private theorem uncommon_apply (y : Model) : uncommon y = y - common.starProjection y := by
  change commonᗮ.starProjection y = _
  exact Submodule.starProjection_orthogonal_val y

/-- `mesh t` fixes every `jumpField t j`, for every real `t`. -/
theorem mesh_jumpField (t : ℝ) (j : Fin 2) : mesh t (jumpField t j) = jumpField t j :=
  Submodule.starProjection_eq_self_iff.mpr
    (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩))

/-- `uncommon` commutes with `mesh t`, for every real `t`. -/
theorem uncommon_mesh (t : ℝ) (y : Model) : uncommon (mesh t y) = mesh t (uncommon y) := by
  have le : common ≤ meshSpace t := le_sup_left
  have fix : (meshSpace t).starProjection (common.starProjection y) = common.starProjection y :=
    Submodule.starProjection_eq_self_iff.mpr (le (Submodule.starProjection_apply_mem common y))
  have down : common.starProjection ((meshSpace t).starProjection y) = common.starProjection y := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.starProjection_apply_mem common y) fun v hv => ?_
    have h1 := (meshSpace t).starProjection_inner_eq_zero y v (le hv)
    have h2 := common.starProjection_inner_eq_zero y v hv
    rw [inner_sub_left] at h1 h2 ⊢
    linarith
  rw [uncommon_apply, uncommon_apply, mesh_apply, mesh_apply, map_sub, fix, down]

/-- For `t ∈ [-1, 1]`, a field fixed by `mesh t` and by `uncommon` lies in the span of
`jumpField t`. -/
theorem mem_span_of_fixed {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) {y : Model} (hm : mesh t y = y)
    (hq : uncommon y = y) : y ∈ Submodule.span ℝ (Set.range (jumpField t)) := by
  have hV : y ∈ meshSpace t := Submodule.starProjection_eq_self_iff.mp hm
  have hO : y ∈ commonᗮ := Submodule.starProjection_eq_self_iff.mp hq
  obtain ⟨c, hc, β, hβ, rfl⟩ := Submodule.mem_sup.mp hV
  have hc' : c ∈ commonᗮ := by
    have h := commonᗮ.sub_mem hO (span_le_orthogonal ht hβ)
    rwa [add_sub_cancel_right] at h
  have zero : c = 0 := inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hc hc')
  rwa [zero, zero_add]

/-- For `t ∈ [-1, 1]` and `k` with `gram t t *ᵥ k = load t`,
`mesh t read = ∑ j, k j • jumpField t j`. -/
theorem mesh_read {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (k : Fin 2 → ℝ)
    (h : gram t t *ᵥ k = load t) : mesh t read = ∑ j, k j • jumpField t j := by
  rw [mesh_eq_of_mem_orthogonal ht read_mem_orthogonal,
    starProjection_eq realizes ht (fun _ => k) 1 read
      (fun j => by rw [read_jumpField ht, h, one_mul]), one_smul]

/-- For `s, t ∈ [-1, 1]` and `A` with `gram t t * A = (crossGram s t)ᵀ`, `mesh t` sends
`∑ l, c l • jumpField s l` to `∑ j, (A *ᵥ c) j • jumpField t j`, for every `c`. -/
theorem mesh_sum {s t : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Icc (-1 : ℝ) 1)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : gram t t * A = (crossGram s t)ᵀ) (c : Fin 2 → ℝ) :
    mesh t (∑ l, c l • jumpField s l) = ∑ j, (A *ᵥ c) j • jumpField t j := by
  have mem : ∑ l, c l • jumpField s l ∈ commonᗮ :=
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (jumpField_mem_orthogonal hs l)
  rw [mesh_eq_of_mem_orthogonal ht mem,
    starProjection_eq realizes ht (fun _ => A *ᵥ c) 1 _ (fun j => ?_), one_smul]
  beta_reduce
  rw [one_mul, mulVec_mulVec, hA, sum_inner]
  simp only [real_inner_smul_left, inner_jumpField hs ht, mulVec, dotProduct, transpose_apply]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- For `t ∈ [-1, 1]`, `⟪∑ l, u l • jumpField t l, ∑ m, v m • jumpField t m⟫_ℝ` is
`u ⬝ᵥ (gram t t *ᵥ v)`, for all `u`, `v`. -/
theorem inner_sum_jumpField {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (u v : Fin 2 → ℝ) :
    ⟪∑ l, u l • jumpField t l, ∑ m, v m • jumpField t m⟫_ℝ = u ⬝ᵥ (gram t t *ᵥ v) :=
  inner_sum_sum _ _ _ (realizes t ht t ht le_rfl) u v

/-- For `t ∈ [-1, 1]`, `⟪read, ∑ m, v m • jumpField t m⟫_ℝ = load t ⬝ᵥ v`, for every `v`. -/
theorem inner_read_sum {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (v : Fin 2 → ℝ) :
    ⟪read, ∑ m, v m • jumpField t m⟫_ℝ = load t ⬝ᵥ v := by
  simp only [inner_sum, real_inner_smul_right, read_jumpField ht, dotProduct]
  exact Finset.sum_congr rfl fun m _ => mul_comm _ _

/-- For every word of the projectors `mesh` whose targets have centers in `[-1/4, 1/4]`
(`Visits centers mesh τ w`) and whose last center is `τ w.length = a`, and for every input `x`
with `mesh a x = x`, the absolute signed read of `read` is at most the norm of the orthogonal
projection of `read` onto the span of `jumpField a` times the root of twice the loss. -/
theorem closed_read_le (w : List (Projection Model)) (τ : ℕ → ℝ) (a : ℝ) (x : Model)
    (visits : Visits centers mesh τ w) (closed : τ w.length = a) (base : mesh a x = x) :
    |⟪read, wordMap w x - x⟫_ℝ| ≤
      ‖(Submodule.span ℝ (Set.range (jumpField a))).starProjection read‖ *
        Real.sqrt (2 * loss w x) := by
  rcases Nat.eq_zero_or_pos w.length with h | h
  · rw [List.length_eq_zero_iff.mp h, wordMap_nil, sub_self, inner_zero_right, abs_zero]
    positivity
  have ha : a ∈ centers := by
    have mem := (visits (w.length - 1) (by omega)).1
    rwa [Nat.sub_add_cancel h, closed] at mem
  exact diamond_closed_read_le_odd mesh jumpField realizes_centers
    (fun t _ j => mesh_jumpField t j) uncommon (fun t _ y => uncommon_mesh t y)
    (fun s hs j => Submodule.starProjection_eq_self_iff.mpr
      (jumpField_mem_orthogonal (centers_subset hs) j))
    (fun t ht y hm hq => mem_span_of_fixed (centers_subset ht) hm hq) w τ a 1 read x visits
    closed (fun j => by rw [one_mul, read_jumpField (centers_subset ha) j])
    (Submodule.starProjection_eq_self_iff.mpr read_mem_orthogonal) base

end Words

section Constant

/-- For `a ∈ [-1, 1]`, the squared norm of the orthogonal projection of `read` onto the span of
`jumpField a` is `activeNormSq a`. -/
theorem activeNorm_sq {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    ‖(Submodule.span ℝ (Set.range (jumpField a))).starProjection read‖ ^ 2 = activeNormSq a := by
  set d := a ^ 6 + 4 * a ^ 4 + 3 * a ^ 2 + 8 with hd
  have dpos : 0 < d := loadScale_pos a
  set v : Fin 2 → ℝ := ![4 * (1 - a ^ 2) * (9 * a ^ 2 + 8), -24 * (3 * a ^ 4 - a ^ 2 + 2)]
  set k : Fin 2 → ℝ := (1 / (12 * d)) • v with hk
  have hload : load a = gram a a *ᵥ k := by
    have h := load_identity a
    have e : 1 / (12 * d) * (a ^ 6 + 4 * a ^ 4 + 3 * a ^ 2 + 8) * 12 = 1 := by
      rw [← hd]
      field_simp
    rw [hk, mulVec_smul, ← h, smul_smul, smul_smul, e, one_smul]
  have proj := starProjection_eq realizes ha (fun _ => k) 1 read
    (fun j => by rw [read_jumpField ha, one_mul, hload])
  rw [proj, one_smul, norm_field_sq realizes ha (fun _ => k), ← hload, load_eq, hk]
  simp only [v, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, activeNormSq]
  field_simp
  ring

/-- For `a ∈ [-1, 1]`, the squared constant of `closed_read_le` is at most `17/144`, which is
less than `‖read‖ ^ 2 = 1/6`. -/
theorem activeNorm_sq_lt_read {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    ‖(Submodule.span ℝ (Set.range (jumpField a))).starProjection read‖ ^ 2 ≤ 17 / 144 ∧
      (17 / 144 : ℝ) < ‖read‖ ^ 2 := by
  rw [activeNorm_sq ha, read_norm_sq]
  exact ⟨activeNormSq_le a, by norm_num⟩

end Constant

end Max.DiamondStripModel

/-- info: 'Max.DiamondStripModel.closed_read_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.DiamondStripModel.closed_read_le

/-- info: 'Max.DiamondStripModel.realizes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.DiamondStripModel.realizes

/-- info: 'Max.DiamondStripModel.read_jumpField' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.DiamondStripModel.read_jumpField

/-- info: 'Max.DiamondStripModel.activeNorm_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.DiamondStripModel.activeNorm_sq
