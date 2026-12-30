import Max.Hypotheses.PolyMax.MarkedSite.Physical
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # Passing from a hyperplane of sites to the whole space

The projected point and squared distance to a fixed origin in the
hyperplane determine at most two spatial points. This allows the
marked-site condition to be used in the intrinsic dimension.
-/

namespace Max.Hypotheses.PolyMax.MarkedSite

open Electrostatics EuclideanGeometry Module Set
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

private theorem normal_eq {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (dim : finrank ℝ W = 1) {x y : W} (sq : ‖x‖^2 = ‖y‖^2) : x = y ∨ x = -y := by
  have e := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp sq
  by_cases h : y = 0
  · exact .inl (by simpa [h] using e)
  obtain ⟨c,rfl⟩ := (finrank_eq_one_iff_of_nonzero' y h).mp dim x
  rw [norm_smul,Real.norm_eq_abs] at e
  have hc := mul_right_cancel₀ (norm_ne_zero_iff.mpr h) (e.trans (one_mul _).symm)
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hc with rfl|rfl <;> simp

private def project (E : Submodule ℝ V) (o x : V) : E × ℝ :=
  (E.orthogonalProjectionOnto (x-o),‖x-o‖^2)

private theorem project_finite {E : Submodule ℝ V}
    (dim : finrank ℝ E + 1 = finrank ℝ V) (o : V) (z : E × ℝ) :
    (project E o ⁻¹' {z}).Finite := by
  rcases (project E o ⁻¹' {z}).eq_empty_or_nonempty with h|⟨y,hy⟩
  · rw [h]; exact finite_empty
  change project E o y = z at hy
  let n (x : V) := Eᗮ.orthogonalProjectionOnto (x-o)
  let lift (w : Eᗮ) : V := z.1.val + w.val + o
  have recover (x) (hx : project E o x = z) : lift (n x) = x := by
    have p : E.orthogonalProjectionOnto (x-o) = z.1 := congrArg Prod.fst hx
    unfold lift n
    rw [← p,← Submodule.starProjection_apply,← Submodule.starProjection_apply,
      Submodule.starProjection_orthogonal]
    simp
  have norm (x) (hx : project E o x = z) : ‖n x‖^2 = z.2 - ‖z.1‖^2 := by
    have p : E.orthogonalProjectionOnto (x-o) = z.1 := congrArg Prod.fst hx
    have t : ‖x-o‖^2 = z.2 := congrArg Prod.snd hx
    rw [Submodule.norm_sq_eq_add_norm_sq_projection (x-o) E,p] at t
    exact eq_sub_of_add_eq' t
  refine ((finite_singleton (lift (n y))).insert (lift (-n y))).subset ?_
  intro x hx
  change project E o x = z at hx
  have e := recover x hx
  rcases normal_eq (Submodule.finrank_add_finrank_orthogonal' dim)
      ((norm x hx).trans (norm y hy).symm) with k|k
  · exact .inr (e.symm.trans (congrArg lift k))
  · exact .inl (e.symm.trans (congrArg lift k))

variable {ι : Type*} {p : ι → V} {q : ι → ℝ} {j : ι}
  {E : Submodule ℝ V} {o : V}

private def localSites (mem : ∀ i, p i - o ∈ E) (i : ι) : E := ⟨p i-o,mem i⟩

omit [FiniteDimensional ℝ V] in
private theorem general_local (mem : ∀ i, p i - o ∈ E)
    (ind : ∀ A : Finset ι, j ∈ A → A.card ≤ finrank ℝ E + 1 →
      AffineIndependent ℝ (fun i : A => p i))
    (sph : ∀ A : Finset ι, j ∈ A → A.card = finrank ℝ E + 2 →
      ¬ Cospherical (p '' (A : Set ι))) :
    General (localSites mem) j := by
  constructor
  · intro A hj card
    rw [affineIndependent_iff]
    intro B w sum mom
    have eq := congrArg (fun v : E => v.val) mom
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,
      Submodule.coe_zero,localSites,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,
      sum,zero_smul,sub_zero] at eq
    exact affineIndependent_iff.mp (ind A hj card) B w sum eq
  · rintro A hj card ⟨c,r,h⟩
    apply sph A hj card
    refine ⟨c.val+o,r,?_⟩
    rintro _ ⟨i,hi,rfl⟩
    rw [← dist_sub_right _ _ o,add_sub_cancel_right]
    exact h _ ⟨i,hi,rfl⟩

private theorem profile_project (mem : ∀ i, p i - o ∈ E) (x : V) (i : ι) :
    profile (localSites mem) (project E o x) i = dist x (p i)^2 := by
  simp only [profile,project,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  rw [← dist_sub_right _ _ o,dist_eq_norm,norm_sub_sq_real (x-o) (p i-o)]
  change ‖p i-o‖^2 + ‖x-o‖^2 - 2 * ⟪x-o,p i-o⟫ = _
  ring

variable [Fintype ι]

/-- In codimension one the marked condition is imposed in the dimension
of the hyperplane. The finite set includes all roots, both on and off it. -/
theorem finite_hyperplane (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (mem : ∀ i, p i - o ∈ E) (dim : finrank ℝ E + 1 = finrank ℝ V)
    (ind : ∀ A : Finset ι, j ∈ A → A.card ≤ finrank ℝ E + 1 →
      AffineIndependent ℝ (fun i : A => p i))
    (sph : ∀ A : Finset ι, j ∈ A → A.card = finrank ℝ E + 2 →
      ¬ Cospherical (p '' (A : Set ι))) : {x | Equilibrium p q x}.Finite := by
  have f := (finite_coulomb (general_local mem ind sph) (hq j)).preimage'
    (f := project E o) (fun z _ => project_finite dim o z)
  refine ((finite_nonexceptional hp hq).union f).subset ?_
  intro x hx
  by_cases nz : ∑ i, weight p q x i ≠ 0
  · exact .inl ⟨hx,nz⟩
  obtain ⟨off,sum,mom⟩ := (exceptional_iff p q x).mp ⟨hx,not_ne_iff.mp nz⟩
  refine .inr ⟨weight p q x,⟨sum,?_⟩,fun i => ?_⟩
  · apply Subtype.ext
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Submodule.coe_zero,localSites,
      smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,sum,mom,zero_smul,sub_zero]
  · rw [profile_project,weight_sq (off i)]

end
end Max.Hypotheses.PolyMax.MarkedSite
