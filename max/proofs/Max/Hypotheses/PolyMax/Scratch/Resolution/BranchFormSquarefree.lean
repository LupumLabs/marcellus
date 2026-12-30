import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormEnergy
import Mathlib.Algebra.Squarefree.Basic

/-! # Squarefreeness of real homogeneous harmonic polynomials

If P = R²Q with R nonconstant, then Q has lower degree. The Gaussian
average of P Q is zero by orthogonality, yet it equals the average
of the square (R Q)². No homogeneity of the proposed factors is assumed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormSquarefree

open MvPolynomial BranchFormGaussian BranchFormShift BranchFormEnergy

set_option autoImplicit false
noncomputable section

variable {σ : Type} [Fintype σ] {d : ℕ} {P R Q : Poly σ}

theorem residual (hom : P.IsHomogeneous d) (harm : Harmonic P) (low : Q.totalDegree < d)
    (R : Poly σ) : avg ((R^2*Q-P)*Q) = avg ((R*Q)^2) := by
  rw [sub_mul,map_sub,orthogonal hom harm low,sub_zero]
  congr 1
  ring

theorem squarefree (hom : P.IsHomogeneous d) (harm : Harmonic P) (nz : P ≠ 0) :
    Squarefree P := by
  rintro R ⟨Q,eq⟩
  have r : R ≠ 0 := fun h => nz (by rw [eq,h,zero_mul,zero_mul])
  have q : Q ≠ 0 := fun h => nz (by rw [eq,h,mul_zero])
  have eqd := hom.totalDegree nz
  rw [eq,totalDegree_mul_of_isDomain (mul_ne_zero r r) q,
    totalDegree_mul_of_isDomain r r] at eqd
  by_cases low : Q.totalDegree < d
  · have yes := strict (mul_ne_zero r q)
    rw [← residual hom harm low,eq,sq,sub_self,zero_mul,map_zero] at yes
    exact (lt_irrefl _ yes).elim
  have c := totalDegree_eq_zero_iff_eq_C.mp (show R.totalDegree = 0 by omega)
  have ne : coeff 0 R ≠ 0 := by
    intro h
    exact r (c.trans (by rw [h,map_zero]))
  exact c.symm ▸ (isUnit_iff_ne_zero.mpr ne).map C

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormSquarefree
