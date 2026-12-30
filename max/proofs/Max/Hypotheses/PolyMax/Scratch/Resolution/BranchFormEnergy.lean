import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormShift
import Mathlib.Tactic.Positivity

/-! # A sharp Gaussian energy bound and positivity

On degree at most d, the sum of squared first derivatives has Gaussian
average at most d times the average of the square. The proof also gives
strict positivity for every nonzero real polynomial. It uses only the
degree-lowering shift and does not need an analytic realization of avg.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormEnergy

open MvPolynomial Finset BranchFormGaussian BranchFormShift

set_option autoImplicit false
noncomputable section

variable {σ : Type} [Fintype σ] {d : ℕ} {P : Poly σ}

theorem energy (le : P.totalDegree ≤ d) :
    0 ≤ avg (P * P) ∧ (∑ i, avg (pderiv i P * pderiv i P)) ≤ d * avg (P * P) ∧
    (avg (P * P) = 0 → P = 0) := by
  induction d generalizing P with
  | zero =>
    rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero le)]
    rw [← map_mul,constant]
    refine ⟨mul_self_nonneg _,by simp,fun h => ?_⟩
    rw [mul_self_eq_zero.mp h,map_zero]
  | succ d ih =>
    obtain ⟨Q,hQ,eq⟩ := solve (lower le) (Nat.lt_succ_self d)
    have join : avg (P * shift (d+1) P) = avg (Q * shift (d+1) Q) := by
      rw [← eq,symmetric,eq]
    rw [pair,pair,Nat.cast_succ] at join
    obtain ⟨qpos,qbd,qzero⟩ := ih hQ
    have small : avg (Q * Q) + ∑ i, avg (pderiv i P * pderiv i P) ≤
        (d+1:ℝ) * avg (P * P) := by linarith only [join,qbd]
    have pos (i) (_ : i ∈ @univ σ _) := (ih (derivative i le)).1
    have nn := sum_nonneg pos
    refine ⟨nonneg_of_mul_nonneg_right ((add_nonneg qpos nn).trans small) (by positivity),
      by rw [Nat.cast_succ]; linarith only [small,qpos],fun z => ?_⟩
    rw [z,mul_zero] at small
    have zero : Q = 0 := qzero (by linarith only [small,nn,qpos])
    have flat : ∀ i, pderiv i P = 0 := by
      have all := (sum_eq_zero_iff_of_nonneg pos).mp (by linarith only [small,qpos,nn])
      exact fun i => (ih (derivative i le)).2.2 (all i (mem_univ i))
    rw [zero] at eq
    simp only [shift,number,lap,map_zero,flat,mul_zero,sum_const_zero,sub_zero,smul_zero] at eq
    exact (smul_eq_zero.mp eq.symm).resolve_left (by positivity)

theorem nonnegative (P : Poly σ) : 0 ≤ avg (P^2) := by
  rw [sq]
  exact (energy (le_refl P.totalDegree)).1

theorem strict (nz : P ≠ 0) : 0 < avg (P^2) := by
  apply (nonnegative P).lt_of_ne
  rw [sq]
  exact fun h => nz ((energy (le_refl P.totalDegree)).2.2 h.symm)

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchFormEnergy
