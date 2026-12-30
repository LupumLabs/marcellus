import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionProjective
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # Projective growth on a polynomial circle

The reflected polynomial bounds growth on the outside of any
positive-radius circle. The inner and outer estimates use a common
maximizer. No coefficient size enters the estimate.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionPolynomial

open Polynomial Set Metric

set_option autoImplicit false
noncomputable section

variable {r : ℝ} {P : ℂ[X]} {z : ℂ} {d : ℕ}

theorem maximize (P : ℂ[X]) (rp : 0 < r) :
    ∃ y : ℂ, ‖y‖ = r ∧ ∀ x : ℂ, ‖x‖ ≤ r → ‖P.eval x‖ ≤ ‖P.eval y‖ := by
  obtain ⟨y,hy,h⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    (isBounded_closedBall (x := (0:ℂ)) (r := r))
    ⟨0,mem_closedBall_self rp.le⟩ P.differentiable.diffContOnCl
  rw [frontier_closedBall _ rp.ne',mem_sphere,dist_zero_right] at hy
  exact ⟨y,hy,fun x hx => h (subset_closure (mem_closedBall.mpr (by rwa [dist_zero_right])))⟩

theorem turn (deg : P.natDegree ≤ d) (nz : z ≠ 0) :
    ‖(reflect d P).eval z⁻¹‖ * ‖z‖^d = ‖P.eval z‖ := by
  letI := invertibleOfNonzero nz
  have h := eval₂_reflect_mul_pow (RingHom.id ℂ) z d P deg
  rw [invOf_eq_inv] at h
  rw [← norm_pow,← norm_mul]
  exact congrArg norm h

theorem outside (deg : P.natDegree ≤ d) (rp : 0 < r) {M : ℝ}
    (upper : ∀ x : ℂ, ‖x‖ = r → ‖P.eval x‖ ≤ M) (large : r ≤ ‖z‖) :
    ‖P.eval z‖ * r^d ≤ M * ‖z‖^d := by
  have zp := rp.trans_le large
  obtain ⟨u,eq,top⟩ := maximize (reflect d P) (inv_pos.mpr rp)
  have live : u ≠ 0 := norm_pos_iff.mp (eq.trans_gt (inv_pos.mpr rp))
  have circle : ‖u⁻¹‖ = r := by rw [norm_inv,eq,inv_inv]
  have ctrl := (turn deg (inv_ne_zero live)).trans_le (upper _ circle)
  rw [inv_inv,circle] at ctrl
  have low := top z⁻¹ (by
    rw [norm_inv,← one_div,← one_div]
    exact one_div_le_one_div_of_le rp large)
  rw [← turn deg (norm_pos_iff.mp zp),mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right low (by positivity : 0 ≤ r^d)).trans ctrl) (by positivity)

theorem double (deg : P.natDegree ≤ d) (nz : P ≠ 0) (rp : 0 < r) :
    ∃ y : ℂ, ‖y‖ = r ∧ P.eval y ≠ 0 ∧
      ∀ z : ℂ, ‖z‖ ≤ 2*r → ‖P.eval z‖ ≤ 2^d * ‖P.eval y‖ := by
  obtain ⟨y,eq,cap⟩ := maximize P rp
  have ext (z) (le : r ≤ ‖z‖) := outside deg rp (fun x hx => cap x hx.le) le
  refine ⟨y,eq,?_,?_⟩
  · intro zero
    apply nz
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_univ.mono
    intro x _
    rw [mem_setOf_eq,eval_zero]
    by_cases le : ‖x‖ ≤ r
    · exact norm_le_zero_iff.mp ((cap x le).trans_eq (by rw [zero,norm_zero]))
    have low := ext x (le_of_not_ge le)
    rw [zero,norm_zero,zero_mul] at low
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_left low (by positivity))
  intro z hz
  rcases le_total ‖z‖ r with small|large
  · exact (cap z small).trans
      (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num)))
  apply le_of_mul_le_mul_right _ (pow_pos rp d)
  apply (ext z large).trans
  rw [mul_right_comm,mul_comm _ ‖P.eval y‖,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz d) (norm_nonneg _)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionPolynomial
