import Max.Hypotheses.PolyMax.Projective.Moments.Generic

/-! # Completing two missing moment rows at a nonreal zero -/

namespace Max.Hypotheses.PolyMax.Projective.Moments.Marked

open Filter Topology Set
open scoped ComplexConjugate

set_option autoImplicit false
noncomputable section

open Finset Polynomial
open scoped Classical

variable {n a : ℕ} {t v c : Fin (n+1) → ℝ} {u : ℂ} {α : ℝ} {Q : ℝ[X]}

/-- Q is positive and monic, and the specified upper root is also
a zero of the Cauchy transform. The last two rows are unrestricted. -/
def contacts (t c : Fin (n+1) → ℝ) (α : ℝ) (a : ℕ) : Set (ℝ[X] × ℂ) :=
  {p | p.1.Monic ∧ p.1.natDegree = 2*a ∧ (∀ x, 0 < p.1.eval x) ∧ 0 < p.2.im ∧
    (p.1.map Complex.ofRealHom).eval p.2 = 0 ∧
    (∑ j, (↑(c j / (p.1.eval (t j)) ^ α) : ℂ) / ((t j : ℂ) - p.2)) = 0 ∧
    ∀ k : ℕ, k + 2 < 2*a → ∑ j, c j * t j ^ k / (p.1.eval (t j)) ^ α = 0}

/-- Normalize the extra conjugate pair at the first node. -/
def adjusted (t c : Fin (n+1) → ℝ) (u : ℂ) (j : Fin (n+1)) : ℝ :=
  c j * (‖(t 0 : ℂ) - u‖^2 / ‖(t j : ℂ) - u‖^2)

theorem off_real (hu : 0 < u.im) (x : ℝ) : (x : ℂ) - u ≠ 0 := by
  intro h
  exact hu.ne (by simpa using congrArg Complex.im (sub_eq_zero.mp h))

private theorem first_two (hu : 0 < u.im)
    (eq : ∑ j, (v j : ℂ) / ((t j : ℂ) - u) = 0) :
    (∑ j, v j / ‖(t j : ℂ) - u‖^2) = 0 ∧
    (∑ j, v j / ‖(t j : ℂ) - u‖^2 * t j) = 0 := by
  let w := fun j => v j / ‖(t j : ℂ) - u‖^2
  have line : (↑(∑ j, w j * t j) : ℂ) - (↑(∑ j, w j) : ℂ) * conj u = 0 := by
    rw [Complex.ofReal_sum,Complex.ofReal_sum,sum_mul,← sum_sub_distrib]
    refine Eq.trans (sum_congr rfl fun j _ => ?_) eq
    have ne := off_real hu (t j)
    rw [Complex.ofReal_mul,← mul_sub,show (t j : ℂ) - conj u = conj ((t j : ℂ) - u) by simp]
    unfold w
    rw [Complex.ofReal_div,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    have nc := (_root_.map_ne_zero (starRingEnd ℂ)).mpr ne
    field_simp
  have im := congrArg Complex.im line
  simp only [Complex.sub_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,Complex.conj_im,
    zero_mul,add_zero,
    Complex.zero_im,zero_sub,mul_neg,neg_neg] at im
  have zero := (mul_eq_zero.mp im).resolve_right hu.ne'
  rw [zero,Complex.ofReal_zero,zero_mul,sub_zero] at line
  exact ⟨zero,Complex.ofReal_eq_zero.mp line⟩

private theorem complete (hu : 0 < u.im)
    (eq : ∑ j, (v j : ℂ) / ((t j : ℂ) - u) = 0)
    (rows : ∀ k : ℕ, k+2 < 2*a → ∑ j, v j * t j^k = 0) :
    ∀ k < 2*a, ∑ j, v j / ‖(t j : ℂ) - u‖^2 * t j^k = 0 := by
  obtain ⟨zero,one⟩ := first_two hu eq
  intro k
  induction k using Nat.twoStepInduction with
  | zero => simpa using fun (_ : 0 < 2*a) => zero
  | one => simpa using fun (_ : 1 < 2*a) => one
  | more k h₀ h₁ =>
    intro hk
    let w := fun j => v j / ‖(t j : ℂ) - u‖^2
    calc
      _ = ∑ j, (v j * t j^k + 2*u.re*(w j*t j^(k+1)) - Complex.normSq u * (w j*t j^k)) := by
        refine sum_congr rfl fun j _ => ?_
        have fact : v j = w j * ‖(t j : ℂ)-u‖^2 :=
          (div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (off_real hu _)))).symm
        change w j * _ = _
        conv_rhs => lhs; lhs; lhs; rw [fact]
        rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_ofReal,
          Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.conj_re]
        ring
      _ = 0 := by
        rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,rows k hk,
          h₀ (by omega),h₁ (by omega)]
        ring

theorem solution {p : ℝ[X] × ℂ} (h : p ∈ contacts t c α a) :
    p.1 ∈ solutions t (adjusted t c p.2) α a := by
  obtain ⟨monic,size,pos,hu,_,eq,rows⟩ := h
  have van := complete (a := a) hu eq (fun k hk => by
    simp only [div_mul_eq_mul_div]; exact rows k hk)
  refine ⟨monic,size,pos,fun k hk => ?_⟩
  have scaled := congrArg (‖(t 0 : ℂ)-p.2‖^2 * ·) (van k hk)
  rw [mul_zero,mul_sum] at scaled
  refine Eq.trans (sum_congr rfl fun j _ => ?_) scaled
  unfold adjusted
  ring

end
end Max.Hypotheses.PolyMax.Projective.Moments.Marked
