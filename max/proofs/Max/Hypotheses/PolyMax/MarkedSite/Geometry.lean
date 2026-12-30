import Max.Hypotheses.PolyMax.Basic
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # A marked site on a sphere or hyperplane

In dimension d, assume affine independence of the sets of at most d+1
sites containing j. Also assume that no d+2 sites including j lie on
a sphere. A real quadratic of the form a ‖p‖² + t − 2 ⟪v,p⟫ vanishing
on an affinely dependent set that includes j must then vanish identically.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite

open Module EuclideanGeometry Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {p : ι → V} {j : ι}

/-- General position is required only for sets containing the marked site. -/
structure General (p : ι → V) (j : ι) : Prop where
  independent : ∀ A : Finset ι, j ∈ A → A.card ≤ finrank ℝ V + 1 →
    AffineIndependent ℝ (fun i : A => p i)
  sphere : ∀ A : Finset ι, j ∈ A → A.card = finrank ℝ V + 2 →
    ¬ Cospherical (p '' (A : Set ι))

theorem General.rigid (h : General p j) {A : Finset ι} (mark : j ∈ A)
    (dep : ¬ AffineIndependent ℝ (fun i : A => p i)) {a t : ℝ} {v : V}
    (zero : ∀ i ∈ A, a * ‖p i‖^2 + t - 2 * ⟪v,p i⟫ = 0) :
    a = 0 ∧ t = 0 ∧ v = 0 := by
  classical
  have large : finrank ℝ V + 1 < A.card :=
    lt_of_not_ge fun small => dep (h.independent A mark small)
  have sub : ({j} : Finset ι) ⊆ A := Finset.singleton_subset_iff.mpr mark
  have linear : a = 0 := by
    by_contra ne
    obtain ⟨B,inc,part,size⟩ := Finset.exists_subsuperset_card_eq sub
      (show ({j} : Finset ι).card ≤ finrank ℝ V + 2 by simp) large
    let c := a⁻¹ • v
    have rad (i) (hi : i ∈ A) : dist (p i) c ^ 2 = ‖c‖^2 - t/a := by
      rw [dist_comm,dist_eq_norm,norm_sub_sq_real,show ⟪c,p i⟫ =
        a⁻¹ * ⟪v,p i⟫ from real_inner_smul_left ..]
      field_simp
      linear_combination zero i hi
    apply h.sphere B (Finset.singleton_subset_iff.mp inc) size
    refine ⟨c,dist (p j) c,?_⟩
    rintro _ ⟨i,hi,rfl⟩
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((rad i (part hi)).trans (rad j mark).symm)
  subst a
  simp only [zero_mul,zero_add] at zero
  obtain ⟨B,inc,part,size⟩ := Finset.exists_subsuperset_card_eq sub
    (show ({j} : Finset ι).card ≤ finrank ℝ V + 1 by simp) large.le
  have full := (h.independent B (Finset.singleton_subset_iff.mp inc) size.le
    ).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simpa using size)
  have all (x : V) : t - 2 * ⟪v,x⟫ = 0 := by
    have hx : x ∈ affineSpan ℝ (range (fun i : B => p i)) := by rw [full]; trivial
    refine affineSpan_induction (p := fun y => t - 2 * ⟪v,y⟫ = 0) hx ?_ ?_
    · rintro _ ⟨i,rfl⟩
      exact zero _ (part i.property)
    · intro r u w z hu hw hz
      simp only [vsub_eq_sub,vadd_eq_add,inner_add_right,real_inner_smul_right,inner_sub_right]
      linear_combination r * hu - r * hw + hz
  have ht : t = 0 := by simpa using all 0
  exact ⟨rfl,ht,inner_self_eq_zero.mp (by linarith [all v] : ⟪v,v⟫ = 0)⟩

end
end Max.Hypotheses.PolyMax.MarkedSite
