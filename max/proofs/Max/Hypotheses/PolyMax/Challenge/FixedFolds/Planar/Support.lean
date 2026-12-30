import Max.Hypotheses.PolyMax.Challenge.FixedFolds.Planar.Count

/-! # The span of the relative sites and the kernel -/

namespace Max.Hypotheses.PolyMax.Challenge.FixedFolds.Planar

open Electrostatics Folds Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Sites n} {q : Fin n → ℝ} {x v : Space}

theorem imbalance [NeZero n] (aff : AffineIndependent ℝ p) (hq : ∀ i, q i ≠ 0)
    (root : Equilibrium p q x) : ∑ i, weight p q x i ≠ 0 := by
  intro hs
  have eq := root.2
  simp only [field,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hs,zero_smul,
    zero_sub,neg_eq_zero] at eq
  exact div_ne_zero (hq 0) (pow_ne_zero 3 (dist_ne_zero.mpr (root.1 0)))
    (aff.eq_zero_of_sum_eq_zero hs eq 0 (Finset.mem_univ 0))

theorem supported (crit : Critical (p,q) x v) (hs : ∑ i, weight p q x i ≠ 0) :
    (∀ i, x-p i ∈ vectorSpan ℝ (Set.range p)) ∧ v ∈ vectorSpan ℝ (Set.range p) := by
  let V := vectorSpan ℝ (Set.range p)
  have rel (i : Fin n) : x-p i ∈ V := by
    have h (j : Fin n) : p j-p i ∈ V :=
      Submodule.subset_span ⟨_,⟨j,rfl⟩,_,⟨i,rfl⟩,rfl⟩
    have mem := V.sum_mem (t := Finset.univ)
      (fun j _ => V.smul_mem (weight p q x j) (h j))
    have eq := crit.root.2
    change field p q x = 0 at eq
    simp only [field,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,sub_eq_zero] at eq
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,← eq] at mem
    rw [← smul_sub] at mem
    exact (V.smul_mem_iff hs).mp mem
  refine ⟨rel,(V.smul_mem_iff hs).mp ?_⟩
  have eq := crit.ker
  change jacobian p q x v = 0 at eq
  rw [jacobian_apply,Finset.sum_sub_distrib,← Finset.sum_smul,sub_eq_zero] at eq
  unfold weight
  rw [eq]
  exact V.sum_mem fun i _ => V.smul_mem _ (rel i)

end
end Max.Hypotheses.PolyMax.Challenge.FixedFolds.Planar
