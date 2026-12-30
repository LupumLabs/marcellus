import Max.Hypotheses.PolyMax.Basic
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Tactic.FieldSimp

/-! # Inverting the geometry of a site plane

The inverted sites are in a plane or on a sphere through zero. A line
of inverted sites through zero comes from a line through the center.
A line missing zero comes from a circle through the center.
-/

namespace Max.Hypotheses.PolyMax.Planar

open EuclideanGeometry NormedSpace
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def invSite (x a : Space) := inversion 0 1 (x - a)

variable {ι : Type*} {p : ι → Space} {x : Space}

theorem invSite_eq {a : Space} (ha : x ≠ a) : dist x a ^ 2 • invSite x a = x - a := by
  simp [invSite, inversion, ← dist_eq_norm, smul_smul, dist_ne_zero.mpr ha]

theorem normal {s : Set Space} (plane : Coplanar ℝ s) :
    ∃ v : Space, ‖v‖ = 1 ∧ ∃ b : ℝ, ∀ y ∈ s, ⟪v, y⟫ = b := by
  let U := vectorSpan ℝ s
  have hn : Uᗮ ≠ ⊥ := by
    have eq := U.finrank_add_finrank_orthogonal
    have le : Module.finrank ℝ U ≤ 2 := plane.finrank_le_two
    rw [show Module.finrank ℝ Space = 3 by simp [Space]] at eq
    rw [Ne, ← Submodule.finrank_eq_zero]
    omega
  obtain ⟨u, hu, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  let v := NormedSpace.normalize u
  refine ⟨v, norm_normalize hne, ?_⟩
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨a, ha⟩
  · exact ⟨0, by simp⟩
  have hv : v ∈ Uᗮ := Uᗮ.smul_mem _ hu
  refine ⟨⟪v, a⟫, fun y hy => ?_⟩
  rw [← sub_eq_zero, ← inner_sub_right]
  exact (Submodule.mem_orthogonal' U v).mp hv _ (vsub_mem_vectorSpan ℝ hy ha)

theorem coplanar_of_level {s : Set Space} {v : Space} (hv : ‖v‖ = 1)
    {b : ℝ} (eq : ∀ y ∈ s, ⟪v, y⟫ = b) : Coplanar ℝ s := by
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨a, ha⟩
  · exact coplanar_empty _ _
  have ne : vectorSpan ℝ s ≠ ⊤ := by
    intro top
    have sub : vectorSpan ℝ s ≤ (ℝ ∙ v)ᗮ := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ ha, Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        (by simp only [vsub_eq_sub, inner_sub_right, eq y hy, eq a ha, sub_self])
    have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (sub (show v ∈ vectorSpan ℝ s by rw [top]; trivial))
    simp [hv] at h
  have h := Submodule.finrank_lt ne
  rw [show Module.finrank ℝ Space = 3 by simp [Space]] at h
  exact coplanar_iff_finrank_le_two.mpr (by omega)

theorem surface (plane : Coplanar ℝ (Set.range p)) (away : ∀ i, x ≠ p i) :
    ∃ v : Space, ‖v‖ = 1 ∧ ∃ h : ℝ, ∀ i, ⟪v, invSite x (p i)⟫ = h * ‖invSite x (p i)‖ ^ 2 := by
  obtain ⟨v, hv, b, hb⟩ := normal plane
  refine ⟨v, hv, ⟪v, x⟫ - b, fun i => ?_⟩
  have e : ⟪v, x - p i⟫ = ⟪v, x⟫ - b := by
    rw [inner_sub_right, hb _ (Set.mem_range_self i)]
  have hd := dist_ne_zero.mpr (away i)
  have hw : ‖invSite x (p i)‖ = 1 / dist x (p i) := by
    rw [← dist_zero_right, invSite, dist_inversion_center, dist_zero_right, ← dist_eq_norm, one_pow]
  rw [← invSite_eq (away i), real_inner_smul_right] at e
  rw [← e, hw]
  field_simp

theorem span_le (away : ∀ i, x ≠ p i) :
    vectorSpan ℝ (insert x (Set.range p)) ≤
      vectorSpan ℝ (insert 0 (Set.range (invSite x ∘ p))) := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert x _), Submodule.span_le]
  rintro _ ⟨y, hy, rfl⟩
  rcases hy with rfl | ⟨i, rfl⟩
  · simp
  have mem := vsub_mem_vectorSpan ℝ
    (Set.mem_insert (0 : Space) (Set.range (invSite x ∘ p)))
    (Set.mem_insert_of_mem _ (Set.mem_range_self i))
  have hm := (vectorSpan ℝ (insert 0 (Set.range (invSite x ∘ p)))).smul_mem (dist x (p i) ^ 2) mem
  simpa only [vsub_eq_sub, Function.comp_apply, zero_sub, smul_neg, invSite_eq (away i),
    neg_sub] using! hm

theorem line_of_line (away : ∀ i, x ≠ p i)
    (line : Collinear ℝ (insert 0 (Set.range (invSite x ∘ p)))) :
    Collinear ℝ (insert x (Set.range p)) :=
  collinear_iff_finrank_le_one.mpr ((Submodule.finrank_mono (span_le away)).trans line.finrank_le_one)

private theorem sphere_of_level (away : ∀ i, x ≠ p i) {u : Space} {r : ℝ} (ne : r ≠ 0)
    (he : ∀ i, ⟪u, invSite x (p i)⟫ = r) : Cospherical (insert x (Set.range p)) := by
  let b := (2 * r)⁻¹ • u
  have eq (i) : 2 * ⟪b, x - p i⟫ = dist x (p i) ^ 2 := by
    unfold b
    rw [← invSite_eq (away i), real_inner_smul_left, real_inner_smul_right, he]
    field_simp
  refine ⟨x - b, ‖b‖, ?_⟩
  rintro y (rfl | ⟨i, rfl⟩)
  · simp
  rw [dist_eq_norm, show p i - (x - b) = b - (x - p i) by abel]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, eq i, dist_eq_norm]
  ring

theorem inverted_nonplane (away : ∀ i, x ≠ p i) (off : ¬Coplanar ℝ (insert x (Set.range p))) :
    ¬Coplanar ℝ (insert 0 (Set.range (invSite x ∘ p))) :=
  fun h => off (coplanar_iff_finrank_le_two.mpr
    ((Submodule.finrank_mono (span_le away)).trans h.finrank_le_two))

theorem circle_of_plane (away : ∀ i, x ≠ p i) (off : ¬Coplanar ℝ (insert x (Set.range p)))
    (plane : Coplanar ℝ (Set.range p)) (flat : Coplanar ℝ (Set.range (invSite x ∘ p))) :
    Concyclic (Set.range p) := by
  obtain ⟨u, hu, b, hb⟩ := normal flat
  have ne : b ≠ 0 := by
    rintro rfl
    apply inverted_nonplane away off
    apply coplanar_of_level hu (b := 0)
    rintro y (rfl | hy)
    · exact inner_zero_right _
    · exact hb y hy
  have sphere := sphere_of_level away ne (u := u) (fun i => hb _ (Set.mem_range_self i))
  exact ⟨sphere.subset (Set.subset_insert _ _), plane⟩

theorem inverted_sphere (away : ∀ i, x ≠ p i) (off : ¬Coplanar ℝ (insert x (Set.range p)))
    (plane : Coplanar ℝ (Set.range p)) :
    Cospherical (insert 0 (Set.range (invSite x ∘ p))) := by
  obtain ⟨v, hv, h, hs⟩ := surface plane away
  have ne : h ≠ 0 := by
    rintro rfl
    apply inverted_nonplane away off
    apply coplanar_of_level hv (b := 0)
    rintro y (rfl | ⟨i, rfl⟩)
    · exact inner_zero_right _
    · simpa using hs i
  let b := (2 * h)⁻¹ • v
  refine ⟨b, ‖b‖, ?_⟩
  rintro y (rfl | ⟨i, rfl⟩)
  · simp
  change dist (invSite x (p i)) b = _
  rw [dist_comm, dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, show ⟪b, invSite x (p i)⟫ = _ from
    real_inner_smul_left _ _ ((2*h)⁻¹), hs]
  field_simp
  ring

theorem circle_of_line (away : ∀ i, x ≠ p i)
    (nl : ¬Collinear ℝ (insert x (Set.range p)))
    (line : Collinear ℝ (Set.range (invSite x ∘ p))) : Concyclic (insert x (Set.range p)) := by
  refine ⟨?_, coplanar_iff_finrank_le_two.mpr
    ((Submodule.finrank_mono (span_le away)).trans (line.coplanar_insert 0).finrank_le_two)⟩
  obtain ⟨a, v, ha⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp line
  have hn : a ∉ ℝ ∙ v := by
    intro h
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp h
    apply nl
    apply line_of_line away
    rw [collinear_iff_of_mem (Set.mem_insert (0 : Space) _)]
    refine ⟨v, ?_⟩
    rintro y (rfl | hy)
    · exact ⟨0, by simp⟩
    obtain ⟨r, hr⟩ := ha y hy
    exact ⟨r+s, by rw [hr, vadd_eq_add, vadd_eq_add, add_smul, hs, add_zero]⟩
  rw [← Submodule.orthogonal_orthogonal (ℝ ∙ v), Submodule.mem_orthogonal] at hn
  push Not at hn
  obtain ⟨u, hu, ne⟩ := hn
  apply sphere_of_level away ne (u := u)
  intro i
  obtain ⟨r, hr⟩ := ha _ (Set.mem_range_self i)
  change invSite x (p i) = _ at hr
  rw [hr, vadd_eq_add, inner_add_right, real_inner_smul_right,
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp hu, mul_zero, zero_add]

end
end Max.Hypotheses.PolyMax.Planar
