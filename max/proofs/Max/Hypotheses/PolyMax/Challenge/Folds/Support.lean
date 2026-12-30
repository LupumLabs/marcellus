import Max.Hypotheses.PolyMax.Challenge.Folds.Dipole
import Max.Hypotheses.PolyMax.Challenge.Path.Basic
import Max.Hypotheses.PolyMax.Splitting.Coulomb

/-! # Affine rank at an equilibrium -/

namespace Max.Hypotheses.PolyMax.Challenge.Folds

open Electrostatics Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

open Path

variable {n : ℕ} {z : P n} {x v a : Space}

theorem some_site (good : Good z) : Nonempty (Fin n) := by
  by_contra! h
  exact good.mass (by simp)

theorem second_site (good : Good z) (root : Equilibrium z.1 z.2 x)
    (i : Fin n) : ∃ j, j ≠ i := by
  by_contra! hs
  have hf := root.2
  rw [field,Finset.sum_eq_single i (fun j _ h => (h (hs j)).elim) (by simp)] at hf
  exact smul_ne_zero (div_ne_zero (good.active i)
    (pow_ne_zero _ (dist_ne_zero.mpr (root.1 i)))) (sub_ne_zero.mpr (root.1 i)) hf

private theorem full (span : affineSpan ℝ (Set.range z.1) = ⊤)
    {d : ℝ} (ha : ∀ i, ⟪x - z.1 i,a⟫ = d) : a = 0 := by
  have incl : vectorSpan ℝ (Set.range z.1) ≤ LinearMap.ker (innerSL ℝ a).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    apply LinearMap.mem_ker.mpr
    change ⟪a,z.1 i - z.1 j⟫ = 0
    rw [real_inner_comm, show z.1 i - z.1 j = (x - z.1 j) - (x - z.1 i) by abel,
      inner_sub_left,ha,ha,sub_self]
  rw [← direction_affineSpan,span,AffineSubspace.direction_top] at incl
  exact inner_self_eq_zero.mp (LinearMap.mem_ker.mp (incl (show a ∈ (⊤ : Submodule ℝ Space) from Submodule.mem_top)))

private theorem span_or_sum (good : Good z) (root : Equilibrium z.1 z.2 x) :
    affineSpan ℝ (Set.range z.1) = ⊤ ∨ ∑ i, weight z.1 z.2 x i ≠ 0 := by
  refine good.span.imp_right fun aff hs => ?_
  obtain ⟨i⟩ := some_site good
  have eq := root.2
  simp only [field,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hs,zero_smul,
    zero_sub,neg_eq_zero] at eq
  exact div_ne_zero (good.active i) (pow_ne_zero 3 (dist_ne_zero.mpr (root.1 i)))
    (aff.eq_zero_of_sum_eq_zero hs eq i (Finset.mem_univ i))

/-- A constant projection of all relative site vectors must vanish. -/
theorem projection_zero (good : Good z) (root : Equilibrium z.1 z.2 x)
    {d : ℝ} (ha : ∀ i, ⟪x-z.1 i,a⟫ = d) : d = 0 := by
  rcases span_or_sum good root with span|hs
  · obtain ⟨i⟩ := some_site good
    rw [← ha i,full span ha,inner_zero_right]
  have eq := congrArg (fun w : Space => ⟪w,a⟫) root.2
  simp only [field,sum_inner,real_inner_smul_left,ha,← Finset.sum_mul,inner_zero_left] at eq
  exact (mul_eq_zero.mp eq).resolve_left hs

/-- Every kernel vector belongs to the span of the relative site vectors,
as tested by arbitrary linear functionals. -/
theorem kernel_perp (good : Good z) (root : Equilibrium z.1 z.2 x)
    (kv : jacobian z.1 z.2 x v = 0) (ha : ∀ i, ⟪x-z.1 i,a⟫ = 0) : ⟪v,a⟫ = 0 := by
  rcases span_or_sum good root with span|hs
  · rw [full span ha,inner_zero_right]
  have eq := congrArg (fun w : Space => ⟪w,a⟫) kv
  simp only [jacobian_apply,sum_inner,inner_sub_left,real_inner_smul_left,ha,mul_zero,
    sub_zero,← Finset.sum_mul,inner_zero_left] at eq
  exact (mul_eq_zero.mp eq).resolve_left hs

theorem jacobian_symm (z : P n) (x : Space) (away : ∀ i, x ≠ z.1 i) (v w : Space) :
    ⟪jacobian z.1 z.2 x v,w⟫ = ⟪v,jacobian z.1 z.2 x w⟫ := by
  simpa only [fderiv_field away] using symmetric_fderiv_field away z.2 v w

end
end Max.Hypotheses.PolyMax.Challenge.Folds
