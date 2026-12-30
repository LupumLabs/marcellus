import Max.Hypotheses.PolyMax.Splitting.Planar.Shear.Chart
import Max.Hypotheses.PolyMax.Splitting.Planar.Shear.Family
import Max.Hypotheses.PolyMax.Splitting.Planar.Germ.Basic

/-! # The physical meaning of the two perturbed components

These identities hold for the totalized field even at the sites. An
application to physical equilibria must separately exclude the sites.
-/

namespace Max.Hypotheses.PolyMax.Shear

open Electrostatics AffineSubspace
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n K : ℕ} {E : Submodule ℝ Space} {a v : Space}

/-- Each stencil entry translates the argument of the old field.
The correction is a field of the original array. -/
theorem field_family (p : Fin n → Space) (q e : Fin n → ℝ)
    (w : Fin (K+1) → ℝ) (m t : ℝ) (v x : Space) :
    field (sites p K t v) (strengths q e w m t) x =
      (∑ j, w j • field p q (x + (t * (j : ℝ)) • v)) + (m*t^(K+1)) • field p e x := by
  unfold field
  rw [← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin (K+1))),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have add : (∑ j : Fin (K+1), if j = 0 then
      (m * t^(K+1)) • weight p e x i • (x-p i) else 0) =
      (m * t^(K+1)) • weight p e x i • (x-p i) := by simp
  rw [← add,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [weight,strengths_apply,sites_apply,dist_eq_norm,sub_sub_eq_add_sub]
  by_cases eq : j = 0
  · subst j
    simp only [if_true,Fin.val_zero,Nat.cast_zero,mul_zero,zero_smul,add_zero,smul_smul,
      ← add_smul]
    congr 1
    ring
  · simp only [if_neg eq,add_zero,smul_smul]
    congr 1
    ring

namespace Chart

variable (C : Chart E a v)

theorem value_field_zero_iff {ι : Type*} [Fintype ι] {A : AffineSubspace ℝ Space}
    {p : ι → Space} (ha : a ∈ A) (dir : E = A.direction)
    (mem : ∀ i, p i ∈ A) (q : ι → ℝ) (z : ℝ × ℝ) :
    C.value (field p q) z = 0 ↔ field p q (C.point z) = 0 := by
  apply C.value_zero_iff
  unfold field
  refine E.sum_mem fun i _ => E.smul_mem _ ?_
  exact (show A.direction ≤ E from dir.ge) (vsub_mem_direction (C.point_mem ha dir z) (mem i))

theorem value_family (p : Fin n → Space) (q e : Fin n → ℝ)
    (w : Fin (K+1) → ℝ) (m t : ℝ) (z : ℝ × ℝ) :
    C.value (field (sites p K t v) (strengths q e w m t)) z =
      (Germ.perturbed (C.first (field p q)) (C.first (field p e)) w m t z,
       Germ.perturbed (C.second (field p q)) (C.second (field p e)) w m t z) := by
  simp only [value,first,second,field_family,inner_add_right,inner_sum,real_inner_smul_right,
    Germ.perturbed,point_add]

end Chart
end
end Max.Hypotheses.PolyMax.Shear
