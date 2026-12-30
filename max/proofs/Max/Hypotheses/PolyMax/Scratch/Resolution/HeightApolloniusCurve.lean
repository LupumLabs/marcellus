import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusLine
import Max.Hypotheses.PolyMax.Curve

/-! # One quadratic chart for all nonpivot common zeros

The inverse of an affine line admits a quadratic denominator, the sum
of the squares of its three coordinates. An optional affine numerator
factor allows reciprocal reparametrization to capture the pivot later.
The degree estimates allow constant and degenerate parametrizations.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCurve

open HeightApolloniusForm HeightApolloniusLine Curve Polynomial

set_option autoImplicit false
noncomputable section

variable {A B : Form} {x u w : Space} {t : ℝ} {L : ℝ[X]}

def axis (u w : Space) : Coordinates := fun j => C (u j) + X * C (w j)

def den (u w : Space) : ℝ[X] := ∑ j, (axis u w j)^2

def num (x u w : Space) (L : ℝ[X]) : Coordinates :=
  fun j => C (x j)*den u w + L*axis u w j

theorem axis_degree (u w : Space) (j : Fin 3) : (axis u w j).natDegree ≤ 1 := by
  unfold axis
  exact (natDegree_add_le _ _).trans (max_le (by simp)
    ((natDegree_mul_C_le _ _).trans (by simp)))

theorem den_degree (u w : Space) : (den u w).natDegree ≤ 2 := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  rw [natDegree_pow]
  exact Nat.mul_le_mul_left 2 (axis_degree u w j)

theorem num_degree (x u w : Space) (hl : L.natDegree ≤ 1) (j : Fin 3) :
    (num x u w L j).natDegree ≤ 2 := by
  unfold num
  exact (natDegree_add_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (den_degree u w))
    ((natDegree_mul_le ..).trans (Nat.add_le_add hl (axis_degree u w j))))

theorem den_eval (u w : Space) (t : ℝ) : (den u w).eval t = ‖u+t • w‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [den,axis,eval_finsetSum,- X_mul_C]

theorem member (x : Space) (L : ℝ[X]) (ne : u+t • w ≠ 0) :
    x+L.eval t • inv (u+t • w) ∈ chart (num x u w L) (den u w) := by
  have hn : ‖u+t • w‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr ne)
  refine ⟨t,show (den u w).eval t ≠ 0 by rwa [den_eval],?_⟩
  ext j
  simp only [rational,PiLp.smul_apply,smul_eq_mul,path_apply,num,eval_mul,eval_add,
    eval_C,den_eval,axis,eval_X,PiLp.add_apply,inv_eq]
  field_simp

theorem cover (sep : Distinct A B) (first : value A x = 0) (left : value B x = 0) :
    ∃ (a : Coordinates) (b : ℝ[X]), (∀ j, (a j).natDegree ≤ 2) ∧ b.natDegree ≤ 2 ∧
      ∀ z, value A z = 0 → value B z = 0 → z ≠ x → z ∈ chart a b := by
  obtain ⟨u,w,_,all⟩ := line sep first left
  refine ⟨num x u w 1,den u w,num_degree _ _ _ (by simp),den_degree _ _,
    fun z ha hb ne => ?_⟩
  obtain ⟨s,hs⟩ := all z ha hb ne
  have nz : u+s • w ≠ 0 := by rw [← hs,Ne,inv_zero]; exact sub_ne_zero.mpr ne
  simpa only [← hs,involutive,eval_one,one_smul,add_sub_cancel] using member x 1 nz

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusCurve
