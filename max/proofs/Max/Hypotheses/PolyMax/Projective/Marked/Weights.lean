import Max.Hypotheses.PolyMax.Projective.Marked.Completion
import Max.Hypotheses.PolyMax.Projective.Moments.Reconstruct

/-! # One marked conjugate pair increases one slot exponent by two -/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Marked

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Polynomial
open scoped Classical

variable {n a : ℕ} {t c : Fin (n+1) → ℝ} {α : ℝ} {p : ℝ[X] × ℂ}
  {y : Fin a → ℂ} {i : Fin a} {u z : ℂ}

theorem adjusted_nonzero (nz : ∀ j, c j ≠ 0) (hu : 0 < u.im) (j) :
    adjusted t c u j ≠ 0 := by
  have ne (x) := pow_ne_zero 2 (norm_ne_zero_iff.mpr (off_real hu x))
  exact mul_ne_zero (nz _) (div_ne_zero (ne _) (ne _))

theorem mark_exists (h : p ∈ contacts t c α a) (up : Upper y)
    (eq : p.1.map Complex.ofRealHom = reconstruct (t 0) y) :
    ∃ i, root (t 0) (y i) = p.2 := by
  obtain ⟨_,_,_,hu,zero,_⟩ := h
  rw [eq,reconstruct,eval_prod] at zero
  obtain ⟨j,_,hit⟩ := prod_eq_zero_iff.mp zero
  simp only [eval_mul,eval_sub,eval_X,eval_C,mul_eq_zero,sub_eq_zero] at hit
  rcases hit with hit | hit
  · exact ⟨j,hit.symm⟩
  rw [hit,Complex.conj_im] at hu
  exact False.elim ((neg_neg_of_pos (root_im (up j) (t 0))).not_gt hu)

def exponents (i : Fin a) (α : ℝ) (k : Fin a) :=
  if k = i then 2*(α-1)+2 else 2*(α-1)

theorem nonneg (ha : 1 ≤ α) (i k : Fin a) : 0 ≤ exponents i α k := by
  unfold exponents
  split <;> linarith

private theorem ratio (hz : 0 < z.im) {x : ℝ} (eq : root x z = u) (v r : ℝ) :
    factor (v-x) (r+2) z =
      ‖(x : ℂ)-u‖^2 / ‖(v : ℂ)-u‖^2 * factor (v-x) r z := by
  subst u
  have pos := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (form_ne hz (v-x)))
  have nz := norm_ne_zero_iff.mpr (inv_ne_zero (coordinate_ne hz))
  rw [← form_mul_inv (coordinate_ne hz) x v,norm_mul,mul_pow,
    show (x : ℂ) - root x z = z⁻¹ by simp [root]]
  unfold factor
  rw [show -(r+2)/2 = -1 + -r/2 by ring,Real.rpow_add pos,Real.rpow_neg_one]
  rw [mul_comm (‖form (v-x) z‖^2),← div_div,div_self (pow_ne_zero 2 nz),one_div]

theorem weights_at (c : Fin (n+1) → ℝ) (α : ℝ) (up : Upper y)
    (eq : root (t 0) (y i) = u) :
    weights (offsets t) c (exponents i α) y =
      weights (offsets t) (adjusted t c u) (fun _ => 2*(α-1)) y := by
  funext j
  unfold weights offsets
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _
    (fun k => factor (t j-t 0) (2*(α-1)) (y k)) (mem_univ i)]
  have rest : (∏ k ∈ Finset.univ.erase i, factor (t j-t 0) (exponents i α k) (y k)) =
      ∏ k ∈ Finset.univ.erase i, factor (t j-t 0) (2*(α-1)) (y k) := by
    refine prod_congr rfl fun k hk => ?_
    rw [exponents,if_neg (mem_erase.mp hk).1]
  rw [rest,exponents,if_pos rfl,ratio (up i) eq]
  unfold adjusted
  ring

end
end Max.Hypotheses.PolyMax.Projective.Moments.Marked
