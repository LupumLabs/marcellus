import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeletePlane
import Mathlib.LinearAlgebra.CrossProduct

/-! # Exact triple test in the space of transfer increments

The signed cofactor sum recovers a normal from three specified
projection levels. Its norm can be compared with the determinant
without any division. Both the projections and the levels are real.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCofactor

open NormedSpace
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {v : Fin 3 → Space}

def rows (v : Fin 3 → Space) := Matrix.of fun i j => v i j

def cross (u v : Space) : Space := WithLp.toLp 2 (crossProduct u.ofLp v.ofLp)

def solve (v : Fin 3 → Space) (b : Fin 3 → ℝ) :=
  b 0 • cross (v 1) (v 2) + b 1 • cross (v 2) (v 0) + b 2 • cross (v 0) (v 1)

theorem restore (v : Fin 3 → Space) (w : Space) :
    solve v (fun a => ⟪v a,w⟫) = (rows v).det • w := by
  ext i
  fin_cases i <;>
    simp [solve,cross,cross_apply,rows,Matrix.det_fin_three,PiLp.inner_apply,
      Fin.sum_univ_three] <;> ring

theorem projection (v : Fin 3 → Space) (b : Fin 3 → ℝ) (a : Fin 3) :
    ⟪v a,solve v b⟫ = (rows v).det * b a := by
  fin_cases a <;>
    simp [inner_add_right,solve,cross,cross_apply,rows,
      Matrix.det_fin_three,PiLp.inner_apply,Fin.sum_univ_three] <;> ring

theorem nonsingular (test : ∀ e : Space, ‖e‖ = 1 → ∃ a, 0 < |⟪v a,e⟫|) :
    (rows v).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u w eq
  by_contra ne
  let y : Space := WithLp.toLp 2 (u - w)
  have nz : y ≠ 0 := by
    intro bad
    exact ne (sub_eq_zero.mp (congrArg (fun z : Space => z.ofLp) bad))
  obtain ⟨a,gt⟩ := test _ (norm_normalize nz)
  have zero : ⟪v a,y⟫ = 0 := by
    have h := congrFun eq a
    simp [Matrix.mulVec,dotProduct,rows,Fin.sum_univ_three] at h
    simp [y,PiLp.inner_apply,Fin.sum_univ_three]
    linear_combination h
  simp [NormedSpace.normalize,real_inner_smul_right,zero] at gt

theorem inject (nz : (rows v).det ≠ 0) {e : Space} (h : ∀ a, ⟪v a,e⟫ = 0) : e = 0 := by
  have eq := restore v e
  rw [funext h] at eq
  exact (smul_eq_zero.mp (show (rows v).det • e = 0 by
    rw [← eq]; simp [solve])).resolve_left nz

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCofactor
