import Max.Hypotheses.PolyMax.Spatial.Pencil
import Max.Hypotheses.PolyMax.Spatial.Weights
import Max.Hypotheses.PolyMax.Planar.Geometry

/-! # Affine multiples of a relation on a sphere -/

namespace Max.Hypotheses.PolyMax.Spatial

open Planar Finset Module Submodule NormedSpace EuclideanGeometry
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι : Type*} {w : ι → Space} {s : Finset ι}

/-- No four of the indexed points lie in a common plane. -/
def General (w : ι → Space) (s : Finset ι) : Prop :=
  ∀ u : Finset ι, u ⊆ s → 4 ≤ u.card → ¬Coplanar ℝ (w '' (u : Set ι))

theorem General.subset {u : Finset ι} (gen : General w s) (sub : u ⊆ s) : General w u :=
  fun r hr => gen r (hr.trans sub)

private def forms (w : ι → Space) (c : ι → ℝ) : Space × ℝ →ₗ[ℝ] (ι → ℝ) where
  toFun p i := c i * (⟪p.1, w i⟫ - p.2)
  map_add' := by intros; ext; simp [inner_add_left]; ring
  map_smul' := by intros; ext; simp [real_inner_smul_left]; ring

private theorem zero_form {u : Space} {b : ℝ} (np : ¬Coplanar ℝ (w '' (s : Set ι)))
    (eq : ∀ i ∈ s, ⟪u, w i⟫ = b) : (u, b) = (0 : Space × ℝ) := by
  by_cases h : u = 0
  · obtain ⟨i, hi⟩ : s.Nonempty := by
      by_contra e
      apply np
      rw [not_nonempty_iff_eq_empty.mp e, coe_empty, Set.image_empty]
      exact coplanar_empty _ _
    exact Prod.ext h (by simpa [h] using (eq i hi).symm)
  apply (np _).elim
  apply coplanar_of_level (norm_normalize h) (b := ‖u‖⁻¹ * b)
  rintro _ ⟨i, hi, rfl⟩
  rw [NormedSpace.normalize, real_inner_smul_left, eq i hi]

variable [Fintype ι] {c : ι → ℝ} {d : ℕ}

private theorem rank (np : ¬Coplanar ℝ (w '' (support c : Set ι))) :
    finrank ℝ (forms w c).range = 4 := by
  have inj : Function.Injective (forms w c) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u, b⟩ he
    apply zero_form np
    intro i hi
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show c i * (⟪u, w i⟫ - b) = 0 from
      congrFun he i)).resolve_left (mem_support.mp hi))
  rw [LinearMap.finrank_range_of_inj inj]
  simp [Space]

private theorem cut_le (h : c ∈ relations w s (d+1)) :
    (forms w c).range ≤ relations w s d := by
  obtain ⟨sub, cancel⟩ := mem_relations.mp h
  rw [Cancels] at cancel
  rintro _ ⟨⟨u, b⟩, rfl⟩
  refine mem_relations.mpr ⟨?_, ?_⟩
  · intro i hi
    exact sub (mem_support.mpr (fun he => mem_support.mp hi (by simp [forms, he])))
  · convert cancel.2 u b using 1
    ext i
    simp [forms, cut]

theorem four_relations (h : c ∈ relations w s (d+1))
    (np : ¬Coplanar ℝ (w '' (support c : Set ι))) :
    4 ≤ finrank ℝ (relations w s d) :=
  (rank np).symm.trans_le (finrank_mono (cut_le h))

private theorem large (gen : General w s) (size : 7 ≤ s.card) (full : support c = s)
    (f : ι → ℝ) (hf : f ∈ (forms w c).range) (ne : f ≠ 0) :
    ∃ u : Finset ι, u ⊆ s ∧ 4 ≤ u.card ∧ ∀ i ∈ u, f i ≠ 0 := by
  classical
  obtain ⟨⟨a, b⟩, rfl⟩ := hf
  let u := support (forms w c (a, b))
  have sub : u ⊆ s := by
    intro i hi
    rw [← full]
    exact mem_support.mpr (fun he => mem_support.mp hi (by simp [forms, he]))
  refine ⟨u, sub, ?_, fun _ hi => mem_support.mp hi⟩
  by_contra! hn
  have np := gen (s \ u) sdiff_subset (by rw [card_sdiff_of_subset sub]; omega)
  have eq : (a, b) = (0 : Space × ℝ) := zero_form np (by
    intro i hi
    obtain ⟨hs, hu⟩ := mem_sdiff.mp hi
    have hc := mem_support.mp (show i ∈ support c from full.symm ▸ hs)
    have hz := not_ne_iff.mp (fun bad => hu (mem_support.mpr bad))
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show c i * (⟪a, w i⟫ - b) = 0 from hz)).resolve_left hc))
  exact ne (by rw [eq, map_zero])

theorem six_relations (gen : General w s) (sphere : Cospherical (Set.range w))
    (size : 7 ≤ s.card) (h : c ∈ relations w s (d+1)) (full : support c = s)
    {t : ι → ℝ} (inj : Set.InjOn t s) (nz : ∀ i, t i ≠ 0)
    (h' : t * c ∈ relations w s (d+1)) : 6 ≤ finrank ℝ (relations w s d) := by
  obtain ⟨z, r, hr⟩ := sphere
  let v : Fin 4 → ι → ℝ := ![c, fun i => c i * (w i - z) 0,
    fun i => c i * (w i - z) 1, fun i => c i * (w i - z) 2]
  have rank4 : finrank ℝ (forms w c).range = 4 :=
    rank (by rw [full]; exact gen s Subset.rfl (by omega))
  have sub : (forms w c).range.map (LinearMap.mulLeft ℝ t) ≤ relations w s d := by
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    apply cut_le h'
    refine ⟨p, ?_⟩
    ext i
    simp [forms, mul_assoc]
  refine le_trans ?_ (finrank_mono (sup_le (cut_le h) sub))
  refine pencil _ rank4 size inj nz (large gen size full) v ?_ ?_ r ?_ ?_
  · have coord (l : Fin 3) : (fun i => c i * (w i - z) l) ∈ (forms w c).range := by
      refine ⟨(EuclideanSpace.single l 1, z l), ?_⟩
      ext i
      simp [forms, EuclideanSpace.inner_single_left]
    intro j
    fin_cases j
    · refine ⟨(0, -1), ?_⟩
      ext i
      simp [forms, v]
    · exact coord 0
    · exact coord 1
    · exact coord 2
  · rintro _ ⟨⟨u, b⟩, rfl⟩
    refine ⟨![⟪u, z⟫ - b, u 0, u 1, u 2], ?_⟩
    rw [Fin.sum_univ_four]
    ext i
    simp [forms, v, Matrix.cons_val_two, Matrix.cons_val_three, PiLp.inner_apply,
      Fin.sum_univ_three]
    ring
  · intro i _
    have eq := hr _ (Set.mem_range_self i)
    have hs := real_inner_self_eq_norm_sq (w i - z)
    rw [← dist_eq_norm, eq, PiLp.inner_apply, Fin.sum_univ_three] at hs
    change sphereEq r (fun j => v j i)
    have base : sphereEq r ![1, (w i - z) 0, (w i - z) 1, (w i - z) 2] := by
      simpa [sphereEq, Matrix.cons_val_two, Matrix.cons_val_three, sq] using hs
    simpa [sphereEq, v, Matrix.cons_val_two, Matrix.cons_val_three] using base.smul (c i)
  · exact fun i hi => mem_support.mp (show i ∈ support c from full.symm ▸ hi)

end
end Max.Hypotheses.PolyMax.Spatial
