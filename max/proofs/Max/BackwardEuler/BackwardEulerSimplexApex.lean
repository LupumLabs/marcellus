import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Geometry.Euclidean.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # One-apex extension of a finite Euclidean pool

, Lemma 1. The centered target is zero. A ball in the pool hull and one
apex separated from each independent codimension-one pool span give a simplex
with a quantitative closed ball in the original Euclidean metric.

The proof of `ridge_distance_product` projects off the common ridge direction.
The remaining pair of normal offsets gives a symmetric Gram determinant.
`exists_conditioned_simplex` selects a supporting base on the opposite ray and
uses the product identity to bound the distance to each side facet.
-/

namespace Max.BackwardEulerSimplexApex

open EuclideanGeometry
open scoped InnerProductSpace RealInnerProductSpace Topology BigOperators

set_option autoImplicit false

section Ridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The square of the altitude times the base length is the Gram determinant. -/
private theorem altitude_mul_norm_sq (u v : E) :
    (‖u - (ℝ ∙ v).starProjection u‖ * ‖v‖) ^ 2 =
      ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪v, u⟫_ℝ ^ 2 := by
  by_cases hv : v = 0
  · simp [hv]
  rw [mul_pow, Submodule.starProjection_singleton, norm_sub_sq_real, real_inner_smul_right,
    real_inner_comm u v, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  field_simp [norm_ne_zero_iff.mpr hv]
  ring

variable [FiniteDimensional ℝ E] {P : Type*} [MetricSpace P] [NormedAddTorsor E P]

private noncomputable def normalOffset (T : AffineSubspace ℝ P) [Nonempty T] (x : P) : E :=
  x -ᵥ (orthogonalProjection T x : P)

private theorem norm_normalOffset (T : AffineSubspace ℝ P) [Nonempty T] (x : P) :
    ‖normalOffset T x‖ = Metric.infDist x T := by
  rw [← dist_orthogonalProjection_eq_infDist T x, dist_eq_norm_vsub E]
  rfl

/-- Projecting away the ridge direction reduces distance to the enlarged flat to
distance from one normal offset to the line spanned by the other. -/
private theorem infDist_affineSpan_insert (T : AffineSubspace ℝ P) [Nonempty T] (x z : P) :
    Metric.infDist x (affineSpan ℝ (insert z (T : Set P))) =
      ‖normalOffset T x - (ℝ ∙ normalOffset T z).starProjection (normalOffset T x)‖ := by
  let L := ℝ ∙ normalOffset T z
  let v := L.starProjection (normalOffset T x)
  have hv : v ∈ L := L.starProjection_apply_mem _
  have hL : L ≤ T.directionᗮ :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr
      (vsub_orthogonalProjection_mem_direction_orthogonal T z)
  let q : P := v +ᵥ (orthogonalProjection T x : P)
  have hq : (orthogonalProjection (affineSpan ℝ (insert z (T : Set P))) x : P) = q := by
    apply coe_orthogonalProjection_eq_iff_mem.mpr
    constructor
    · apply (AffineSubspace.mem_affineSpan_insert_iff (orthogonalProjection_mem (s := T) z) z q).mpr
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hv
      exact ⟨r, _, orthogonalProjection_mem x, congrArg (· +ᵥ (orthogonalProjection T x : P)) hr.symm⟩
    · rw [AffineSubspace.direction_affineSpan_insert (orthogonalProjection_mem (s := T) z),
        ← Submodule.inf_orthogonal]
      change x -ᵥ (v +ᵥ (orthogonalProjection T x : P)) ∈ Lᗮ ⊓ T.directionᗮ
      rw [vsub_vadd_eq_vsub_sub]
      exact ⟨L.sub_starProjection_mem_orthogonal _, T.directionᗮ.sub_mem
        (vsub_orthogonalProjection_mem_direction_orthogonal T x) (hL hv)⟩
  rw [← dist_orthogonalProjection_eq_infDist, hq, dist_eq_norm_vsub E]
  change ‖x -ᵥ (v +ᵥ (orthogonalProjection T x : P))‖ = _
  rw [vsub_vadd_eq_vsub_sub]
  rfl

/-- The two altitudes obtained by adjoining either of two points to a common
ridge give the same product with the other point's distance to the ridge. -/
theorem ridge_distance_product (T : AffineSubspace ℝ P) [Nonempty T] (x z : P) :
    Metric.infDist x (affineSpan ℝ (insert z (T : Set P))) * Metric.infDist z T =
      Metric.infDist z (affineSpan ℝ (insert x (T : Set P))) * Metric.infDist x T := by
  rw [infDist_affineSpan_insert, infDist_affineSpan_insert,
    ← norm_normalOffset T z, ← norm_normalOffset T x]
  apply (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [altitude_mul_norm_sq, altitude_mul_norm_sq, real_inner_comm (normalOffset T z),
    mul_comm (‖normalOffset T x‖ ^ 2)]

/-- The distance from the centered target to a side flat, as a ratio of
distances to the affine and linear spans of its base ridge. -/
theorem side_distance (s : Set E) (hs : s.Nonempty) (z : E) (hz : z ∉ affineSpan ℝ s) :
    Metric.infDist (0 : E) (affineSpan ℝ (insert z s)) =
      Metric.infDist (0 : E) (affineSpan ℝ s) * Metric.infDist z (Submodule.span ℝ s) /
        Metric.infDist z (affineSpan ℝ s) := by
  haveI : Nonempty s := hs.to_subtype
  have h := ridge_distance_product (affineSpan ℝ s) (0 : E) z
  rw [affineSpan_insert_affineSpan, affineSpan_insert_affineSpan, affineSpan_insert_zero] at h
  apply (eq_div_iff ?_).mpr (h.trans (mul_comm _ _))
  rw [← dist_orthogonalProjection_eq_infDist]
  exact dist_orthogonalProjection_ne_zero_of_notMem hz

/-- A ridge at distance at least `α`, apex clearance greater than `δ` from its
linear span, and one ridge point within `R` give the strict side-facet margin. -/
theorem side_distance_gt_of_clearance {s : Set E} {z v : E} {α δ R : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (hv : v ∈ s)
    (hbase : α ≤ Metric.infDist (0 : E) (affineSpan ℝ s))
    (hclear : δ < Metric.infDist z (Submodule.span ℝ s)) (hdiam : dist z v ≤ R) :
    α * δ / R < Metric.infDist (0 : E) (affineSpan ℝ (insert z s)) := by
  have hpos := hδ.trans hclear
  have hR := hpos.trans_le ((Metric.infDist_le_dist_of_mem (Submodule.subset_span hv)).trans hdiam)
  have hz : z ∉ affineSpan ℝ s := fun hz ↦
    hpos.ne' (Metric.infDist_zero_of_mem (affineSpan_subset_span hz))
  have hnear := (Metric.infDist_le_dist_of_mem (mem_affineSpan ℝ hv)).trans hdiam
  haveI : Nonempty s := ⟨v, hv⟩
  have hden : 0 < Metric.infDist z (affineSpan ℝ s) := by
    rw [← dist_orthogonalProjection_eq_infDist]
    exact lt_of_le_of_ne dist_nonneg (dist_orthogonalProjection_ne_zero_of_notMem hz).symm
  rw [side_distance s ⟨v, hv⟩ z hz]
  exact lt_of_lt_of_le (div_lt_div_of_pos_right
    ((mul_lt_mul_of_pos_left hclear hα).trans_le (mul_le_mul_of_nonneg_right hbase hpos.le)) hR)
    (div_le_div_of_nonneg_left (mul_nonneg (hα.le.trans hbase) hpos.le) hden hnear)

end Ridge

section Base

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The opposite ray hits a supporting level of a compact convex neighborhood
of the origin. The separating functional is strict throughout the interior. -/
private theorem exists_supporting_ray {K : Set E} (hc : Convex ℝ K) (hk : IsCompact K)
    (ho : K ∈ 𝓝 (0 : E)) {z : E} (hz : z ≠ 0) :
    ∃ (t : ℝ) (f : E →L[ℝ] ℝ), 0 < t ∧ t • (-z) ∈ K ∧
      (∀ y ∈ K, f y ≤ f (t • (-z))) ∧ (∀ y ∈ interior K, f y < f (t • (-z))) := by
  have hg := (gauge_pos (absorbent_nhds_zero ho) (hk.isVonNBounded ℝ)).mpr (neg_ne_zero.mpr hz)
  let t := (gauge K (-z))⁻¹
  have ht : 0 < t := inv_pos.mpr hg
  have he : t • (-z) ∈ frontier K := (gauge_eq_one_iff_mem_frontier hc ho).mp <| by
    rw [gauge_smul_of_nonneg ht.le, smul_eq_mul]
    exact inv_mul_cancel₀ hg.ne'
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hc.interior isOpen_interior he.2
  refine ⟨t, f, ht, hk.isClosed.closure_eq ▸ he.1, fun y hy ↦ ?_, hf⟩
  apply le_on_closure (fun y hy ↦ (hf y hy).le) f.continuous.continuousOn continuousOn_const
  rw [hc.closure_interior_eq_closure_of_nonempty_interior ⟨0, mem_interior_iff_mem_nhds.mpr ho⟩]
  exact subset_closure hy

/-- Select a finite affinely independent positive support in the original pool. -/
private theorem exists_positive_support {pool : Finset E} {p : E} (hp : p ∈ convexHull ℝ (pool : Set E)) :
    ∃ (b : Finset E) (w : E → ℝ), b ⊆ pool ∧ AffineIndependent ℝ ((↑) : b → E) ∧
      (∀ v ∈ b, 0 < w v) ∧ ∑ v ∈ b, w v = 1 ∧ ∑ v ∈ b, w v • v = p := by
  classical
  rw [convexHull_eq_union] at hp
  simp only [Set.mem_iUnion, exists_prop] at hp
  obtain ⟨a, ha, hi, hp⟩ := hp
  obtain ⟨w, hw, hw1, hwp⟩ := Finset.mem_convexHull'.mp hp
  let b := a.filter fun v ↦ w v ≠ 0
  have hba : b ⊆ a := Finset.filter_subset _ _
  refine ⟨b, w, fun _ h ↦ ha (hba h),
    hi.comp_embedding ⟨Set.inclusion (show (b : Set E) ⊆ a from hba), Set.inclusion_injective _⟩,
    fun _ h ↦ (hw _ (hba h)).lt_of_ne (Finset.mem_filter.mp h).2.symm, ?_, ?_⟩
  · simpa [b, Finset.sum_filter_ne_zero] using hw1
  · change ∑ v ∈ a.filter _, w v • v = p
    rw [Finset.sum_filter_of_ne]
    · exact hwp
    · exact fun _ _ h hs ↦ h (by simp [hs])

private theorem supporting_value {b : Finset E} {w : E → ℝ} {p : E} (f : E →L[ℝ] ℝ)
    (hw : ∀ v ∈ b, 0 < w v) (hw1 : ∑ v ∈ b, w v = 1) (hwp : ∑ v ∈ b, w v • v = p)
    (hmax : ∀ v ∈ b, f v ≤ f p) : ∀ v ∈ b, f v = f p := by
  have hsum : ∑ v ∈ b, w v * (f p - f v) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
    simp [← hwp, map_sum, map_smul]
  intro v hv
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun v hv ↦
    mul_nonneg (hw v hv).le (sub_nonneg.mpr (hmax v hv)))).mp hsum v hv
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (hw v hv).ne')).symm

private theorem value_on_affineSpan {b : Set E} {s : ℝ} (f : E →L[ℝ] ℝ)
    (h : ∀ v ∈ b, f v = s) {y : E} (hy : y ∈ affineSpan ℝ b) : f y = s := by
  let H := (affineSpan ℝ ({s} : Set ℝ)).comap f.toAffineMap
  have hin : affineSpan ℝ b ≤ H := affineSpan_le.mpr (fun v hv ↦ by
    change f v ∈ affineSpan ℝ ({s} : Set ℝ)
    exact (AffineSubspace.mem_affineSpan_singleton ℝ ℝ).mpr (h v hv))
  exact (AffineSubspace.mem_affineSpan_singleton ℝ ℝ).mp (hin hy)

/-- A positively represented point on the opposite ray selects affinely
independent pool vertices on a supporting plane. -/
theorem exists_supporting_base {pool : Finset E} {z : E} {α : ℝ} (hz : z ≠ 0) (hα : 0 < α)
    (hball : Metric.ball (0 : E) α ⊆ convexHull ℝ (pool : Set E)) :
    ∃ (t : ℝ) (f : E →L[ℝ] ℝ) (b : Finset E) (w : E → ℝ),
      0 < t ∧ b ⊆ pool ∧ LinearIndepOn ℝ id (b : Set E) ∧ (∀ v ∈ b, 0 < w v) ∧
      ∑ v ∈ b, w v = 1 ∧ ∑ v ∈ b, w v • v = t • (-z) ∧
      0 < f (t • (-z)) ∧ (∀ v ∈ pool, f v ≤ f (t • (-z))) ∧ (∀ v ∈ b, f v = f (t • (-z))) ∧
      α ≤ Metric.infDist (0 : E) (affineSpan ℝ (b : Set E)) := by
  have ho := Filter.mem_of_superset (Metric.ball_mem_nhds (0 : E) hα) hball
  obtain ⟨t, f, ht, hp, hsupp, hstrict⟩ := exists_supporting_ray (convex_convexHull ℝ _)
    (pool.finite_toSet.isCompact_convexHull ℝ) ho hz
  let p := t • (-z)
  have hpos : 0 < f p := by simpa only [map_zero] using hstrict 0 (mem_interior_iff_mem_nhds.mpr ho)
  obtain ⟨b, w, hb, hi, hw, hw1, hwp⟩ := exists_positive_support hp
  have hpool (v : E) (hv : v ∈ pool) : f v ≤ f p := hsupp v (subset_convexHull ℝ _ hv)
  have heq : ∀ v ∈ b, f v = f p := supporting_value f hw hw1 hwp (fun v hv ↦ hpool v (hb hv))
  have hlin : LinearIndepOn ℝ id (b : Set E) := by
    apply linearIndependent_iff'.mpr
    intro s g h
    apply hi.eq_zero_of_sum_eq_zero _ h
    have hf := congrArg f h
    simp only [map_sum, map_smul, id_eq, heq _ (Subtype.prop _), smul_eq_mul, ← Finset.sum_mul,
      map_zero] at hf
    exact (mul_eq_zero.mp hf).resolve_right hpos.ne'
  refine ⟨t, f, b, w, ht, hb, hlin, hw, hw1, hwp, hpos, hpool, heq, ?_⟩
  have hbn : b.Nonempty := by
    by_contra! hn
    simp [hn] at hw1
  apply (Metric.le_infDist ((Finset.coe_nonempty.mpr hbn).affineSpan ℝ)).mpr
  intro y hy
  have hfy := value_on_affineSpan f heq hy
  by_contra! hsmall
  have hyball : y ∈ Metric.ball (0 : E) α := by simpa [dist_comm] using hsmall
  exact hfy.not_lt (hstrict y ((Metric.isOpen_ball.subset_interior_iff.mpr hball) hyball))

/-- Distances to the affine spans obtained by deleting one vertex bound the
radius of a ball about any centered point in the full-dimensional hull. -/
private theorem closedBall_subset_of_facet_distances [FiniteDimensional ℝ E] [DecidableEq E] {v : Finset E}
    {r : ℝ} (hspan : affineSpan ℝ (v : Set E) = ⊤)
    (hzero : (0 : E) ∈ convexHull ℝ (v : Set E))
    (hfacets : ∀ a ∈ v, r ≤ Metric.infDist (0 : E) (affineSpan ℝ (v.erase a : Set E))) :
    Metric.closedBall (0 : E) r ⊆ convexHull ℝ (v : Set E) := by
  classical
  let K := convexHull ℝ (v : Set E)
  have hk : IsClosed K := v.finite_toSet.isClosed_convexHull ℝ
  by_cases hall : K = Set.univ
  · change Metric.closedBall (0 : E) r ⊆ K
    rw [hall]
    exact Set.subset_univ _
  obtain ⟨p, hp, heq⟩ := exists_mem_frontier_infDist_compl_eq_dist hzero hall
  obtain ⟨f, hfn, hf⟩ := geometric_hahn_banach_of_nonempty_interior_point (convex_convexHull ℝ _)
    hp.2 (interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hspan)
  obtain ⟨b, w, hb, _, hw, hw1, hwp⟩ := exists_positive_support (hk.closure_eq ▸ hp.1)
  have hlevel := supporting_value f hw hw1 hwp fun x hx ↦ hf x (subset_convexHull ℝ _ (hb hx))
  obtain ⟨a, hav, hab⟩ : ∃ a ∈ v, a ∉ b := by
    by_contra! h
    have hconst (x : E) : f x = f p := value_on_affineSpan f (fun v hv ↦ hlevel v (h v hv))
      (hspan ▸ AffineSubspace.mem_top ℝ E x)
    exact hfn (ContinuousLinearMap.ext fun x ↦ (hconst x).trans <| by simpa using (hconst 0).symm)
  have hin : p ∈ convexHull ℝ (b : Set E) := Finset.mem_convexHull'.mpr
    ⟨w, fun x hx ↦ (hw x hx).le, hw1, hwp⟩
  have hbev : b ⊆ v.erase a := Finset.subset_erase.mpr ⟨hb, hab⟩
  have hpd := convexHull_subset_affineSpan (𝕜 := ℝ) (v.erase a : Set E) (convexHull_mono hbev hin)
  have hr := (hfacets a hav).trans (Metric.infDist_le_dist_of_mem hpd)
  rw [← heq] at hr
  exact (Metric.closedBall_subset_closedBall hr).trans
    ((Metric.closedBall_infDist_compl_subset_closure (show (0 : E) ∈ K from hzero)).trans hk.closure_eq.subset)

end Base

section Simplex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem exists_pool_extension {pool b : Finset E} (hbp : b ⊆ pool)
    (hi : LinearIndepOn ℝ id (b : Set E)) (hspan : Submodule.span ℝ (pool : Set E) = ⊤)
    {k : ℕ} (hb : b.card ≤ k) (hk : k ≤ Module.finrank ℝ E) :
    ∃ e : Finset E, b ⊆ e ∧ e ⊆ pool ∧ e.card = k ∧ LinearIndepOn ℝ id (e : Set E) := by
  classical
  obtain ⟨u, hup, hbu, hus, hui⟩ :=
    exists_linearIndepOn_id_extension hi (show (b : Set E) ⊆ pool from hbp)
  let huf := pool.finite_toSet.subset hup
  let s := huf.toFinset
  have hs : (s : Set E) = u := huf.coe_toFinset
  have hsu : Submodule.span ℝ (s : Set E) = ⊤ := by
    rw [hs, eq_top_iff, ← hspan]
    exact Submodule.span_le.mpr hus
  have hsi : LinearIndepOn ℝ id (s : Set E) := hs ▸ hui
  have hsc : s.card = Module.finrank ℝ E := by rw [← finrank_span_finset_eq_card hsi, hsu, finrank_top]
  obtain ⟨e, hbe, hes, hek⟩ := Finset.exists_subsuperset_card_eq
    (show b ⊆ s from fun x hx ↦ huf.mem_toFinset.mpr (hbu hx)) hb (hsc ▸ hk)
  exact ⟨e, hbe, fun x hx ↦ hup (huf.mem_toFinset.mp (hes hx)), hek, hsi.mono hes⟩

/-- One apex avoiding the spans of all independent codimension-one pool subsets
extends a full supporting base to a simplex containing the stated closed ball. -/
theorem exists_conditioned_simplex {pool : Finset E} {z : E} {α δ R : ℝ}
    (hm : 2 ≤ Module.finrank ℝ E) (hα : 0 < α) (hδ : 0 < δ)
    (hball : Metric.ball (0 : E) α ⊆ convexHull ℝ (pool : Set E))
    (hdiam : ∀ v ∈ pool, dist z v ≤ R)
    (hclear : ∀ s : Finset E, s ⊆ pool → s.card = Module.finrank ℝ E - 1 →
      LinearIndepOn ℝ id (s : Set E) → δ < Metric.infDist z (Submodule.span ℝ (s : Set E))) :
    ∃ b : Finset E, b ⊆ pool ∧ b.card = Module.finrank ℝ E ∧ z ∉ b ∧
      Metric.closedBall (0 : E) (min α (α * δ / R)) ⊆ convexHull ℝ (insert z (b : Set E)) := by
  classical
  have hspan : Submodule.span ℝ (pool : Set E) = ⊤ := by
    apply Submodule.eq_top_of_nonempty_interior'
    have hin := hball.trans ((convexHull_subset_affineSpan (𝕜 := ℝ) _).trans affineSpan_subset_span)
    exact ⟨0, (Metric.isOpen_ball.subset_interior_iff.mpr hin) (Metric.mem_ball_self hα)⟩
  have hcard {b : Finset E} (hbp : b ⊆ pool) (hi : LinearIndepOn ℝ id (b : Set E))
      (hzmem : z ∈ Submodule.span ℝ (b : Set E)) : b.card = Module.finrank ℝ E := by
    apply (show b.card ≤ Module.finrank ℝ E from hi.finset_card_le_finrank).antisymm
    by_contra! hs
    obtain ⟨s, hbs, hsp, hsc, hsi⟩ := exists_pool_extension hbp hi hspan (by omega :
      b.card ≤ Module.finrank ℝ E - 1) (Nat.sub_le _ _)
    exact (hδ.trans (hclear s hsp hsc hsi)).ne'
      (Metric.infDist_zero_of_mem (Submodule.span_mono hbs hzmem))
  have hz : z ≠ 0 := by
    intro hz
    have hc := hcard (Finset.empty_subset pool) (by simp) (hz ▸ Submodule.zero_mem _)
    simp at hc
    omega
  obtain ⟨t, _, b, w, ht, hb, hi, hw, hw1, hwp, _, _, _, hbase⟩ :=
    exists_supporting_base hz hα hball
  have hzspan : z ∈ Submodule.span ℝ (b : Set E) := by
    apply (Submodule.neg_mem_iff _).mp
    apply ((Submodule.span ℝ (b : Set E)).smul_mem_iff ht.ne').mp
    rw [← hwp]
    exact Submodule.sum_mem _ fun v hv ↦ Submodule.smul_mem _ _ (Submodule.subset_span hv)
  have hc := hcard hb hi hzspan
  have hp : t • (-z) ∈ convexHull ℝ (b : Set E) := Finset.mem_convexHull'.mpr
    ⟨w, fun x hx ↦ (hw x hx).le, hw1, hwp⟩
  let verts := insert z b
  have hverts : (verts : Set E) = insert z (b : Set E) := Finset.coe_insert _ _
  have hzero : (0 : E) ∈ convexHull ℝ (verts : Set E) := by
    rw [hverts]
    have hzv := subset_convexHull ℝ _ (Set.mem_insert z (b : Set E))
    have hpv := convexHull_mono (Set.subset_insert z (b : Set E)) hp
    have hab : t / (t + 1) + 1 / (t + 1) = 1 := by field_simp
    have h := (convex_convexHull ℝ _) hzv hpv (by positivity) (by positivity) hab
    convert h using 1
    rw [smul_neg, smul_neg, smul_smul, ← sub_eq_add_neg, mul_comm, ← mul_div_assoc, mul_one, sub_self]
  have hznew : z ∉ b := by
    intro hzb
    have hzeroB : (0 : E) ∈ affineSpan ℝ (b : Set E) := by
      have he : verts = b := Finset.insert_eq_of_mem hzb
      exact convexHull_subset_affineSpan _ (he ▸ hzero)
    exact (hα.trans_le hbase).ne' (Metric.infDist_zero_of_mem hzeroB)
  have hfull : affineSpan ℝ (verts : Set E) = ⊤ := by
    have hsb : Submodule.span ℝ (b : Set E) = ⊤ := Submodule.eq_top_of_finrank_eq <| by
      rw [finrank_span_finset_eq_card hi, hc]
    have h0 := convexHull_subset_affineSpan (𝕜 := ℝ) _ hzero
    apply top_unique
    intro x _
    have hx : x ∈ affineSpan ℝ (insert (0 : E) (b : Set E)) := by
      rw [← SetLike.mem_coe, affineSpan_insert_zero, hsb]
      trivial
    exact (affineSpan_le.mpr (Set.insert_subset h0 (fun y hy ↦
      mem_affineSpan ℝ (hverts ▸ Set.mem_insert_of_mem _ hy)))) hx
  refine ⟨b, hb, hc, hznew, hverts ▸ closedBall_subset_of_facet_distances hfull hzero ?_⟩
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | hab
  · simpa [verts, hznew] using (min_le_left α (α * δ / R)).trans hbase
  have he : (b.erase a).card = Module.finrank ℝ E - 1 := by rw [Finset.card_erase_of_mem hab, hc]
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (b.erase a).card by omega)
  have hsub := Finset.erase_subset a b
  have hbase' := hbase.trans (Metric.infDist_le_infDist_of_subset (affineSpan_mono ℝ hsub)
    ((Finset.coe_nonempty.mpr ⟨v, hv⟩).affineSpan ℝ))
  have hside := side_distance_gt_of_clearance hα hδ hv hbase'
    (hclear _ (hsub.trans hb) he (hi.mono hsub)) (hdiam v (hb (hsub hv)))
  have haz : a ≠ z := fun e ↦ hznew (e ▸ hab)
  simpa only [verts, Finset.erase_insert_of_ne haz.symm, Finset.coe_insert] using (min_le_right α (α * δ / R)).trans hside.le

end Simplex

end Max.BackwardEulerSimplexApex
