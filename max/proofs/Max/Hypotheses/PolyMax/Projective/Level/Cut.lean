import Max.Hypotheses.PolyMax.Balance.PowerKernel.Cut
import Max.Hypotheses.PolyMax.Projective.Level.Nodes

/-! # Two more nodes than rows

The weights of the solutions then lie in a space with no nonzero vector
vanishing at two nodes, so `PowerKernel.cut` applies to their node
values when the degree is below the number of nodes. A nonzero linear
condition on the node values leaves fewer solutions than nodes.
-/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Level

open Finset Polynomial

set_option autoImplicit false
noncomputable section

variable {n k b : ℕ} {α : ℝ}

/-- The weights that kill the first k powers of the nodes. -/
def relations (t : Fin n → ℝ) (k : ℕ) : Submodule ℝ (Fin n → ℝ) where
  carrier := {w | ∀ m < k, ∑ j, w j * t j ^ m = 0}
  add_mem' := fun hu hv m hm => by
    simp only [Pi.add_apply,add_mul,sum_add_distrib,hu m hm,hv m hm,add_zero]
  zero_mem' := fun m _ => by simp only [Pi.zero_apply,zero_mul,sum_const_zero]
  smul_mem' := fun r _ h m hm => by
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,h m hm,mul_zero]

variable {t c : Fin (k+2) → ℝ}

/-- With two more nodes than rows and degree below the number of nodes, a
nonzero linear condition on the node values leaves fewer solutions than
nodes. -/
theorem cut (inj : Function.Injective t) (nz : ∀ j, c j ≠ 0) (hα : 0 < α) (small : 2*b < k+2)
    {A : Fin (k+2) → ℝ} (ne : A ≠ 0) :
    {Q ∈ Phase.rows t c α b k | ∑ j, A j * Q.eval (t j) = 0}.encard ≤ (k+1 : ℕ) := by
  refine encard_of_samples fun T sub => ?_
  refine PowerKernel.cut (K := relations t k) (y := fun Q j => Q.eval (t j)) ?_ nz hα ne T
    (fun P hP j => (sub P hP).1.2.2.1 (t j)) (fun P hP => ?_) (fun P hP => (sub P hP).2)
    fun P hP P' hP' κ val => ?_
  · intro v hv j l jl zj zl
    refine vanish inj hv (S := (univ.erase j).erase l) ?_ fun i hi => ?_
    · rw [card_erase_of_mem (mem_erase.mpr ⟨jl.symm,mem_univ l⟩),card_erase_of_mem (mem_univ j),
        card_univ,Fintype.card_fin]
      omega
    · have cases : i = l ∨ i = j := by
        by_contra no
        rw [not_or] at no
        exact hi (mem_erase.mpr ⟨no.1,mem_erase.mpr ⟨no.2,mem_univ i⟩⟩)
      rcases cases with rfl | rfl <;> assumption
  · intro m hm
    rw [← (sub P hP).1.2.2.2 m hm]
    exact sum_congr rfl fun j _ => by ring
  · exact eq_of_proportional inj (sub P hP).1.1 (sub P' hP').1.1
      ((sub P hP).1.2.1.trans (sub P' hP').1.2.1.symm) ((sub P' hP').1.2.1 ▸ small) val

end
end Max.Hypotheses.PolyMax.Projective.Moments.Level
