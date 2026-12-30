import Max.Hypotheses.PolyMax.Projective.Total

/-! # Two slots for a quadratic positive just at the nodes -/

namespace Max.Hypotheses.PolyMax.Projective.Quadratic

open Finset Set

set_option autoImplicit false
noncomputable section

/-- Monic, with no condition on the discriminant. -/
def value (q : ℝ × ℝ) (t : ℝ) : ℝ := t^2 + q.1 * t + q.2

/-- Both factors take value one at the base node. -/
def Represents (a : ℝ) (q : ℝ × ℝ) (z v : ℂ) : Prop :=
  ∀ t : ℝ, (value q t : ℂ) = value q a * form (t-a) z * form (t-a) v

variable {a : ℝ} {q p : ℝ × ℝ} {z v : ℂ}

theorem Represents.swap (h : Represents a q z v) : Represents a q v z :=
  fun t => (h t).trans (mul_right_comm ..)

theorem represents (ha : 0 < value q a) : ∃ z v, Represents a q z v := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq ((q.1:ℂ)^2-4*q.2) (n := 2) (by decide)
  have nz : (value q a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  refine ⟨(2*a+q.1+w)/(2*value q a),(2*a+q.1-w)/(2*value q a),fun t => ?_⟩
  simp only [form,Complex.ofReal_sub]
  field_simp
  simp only [value]
  push_cast
  linear_combination ((t:ℂ)-a)^2 * hw

theorem Represents.unique (h : Represents a q z v) (g : Represents a p z v)
    (ha : 0 < value q a) : q = p := by
  have eq (t : ℝ) : value q a * value p t = value p a * value q t := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul,Complex.ofReal_mul,h t,g t]
    ring
  have f := eq 0
  have s := eq 1
  have u := eq (-1)
  simp only [value] at f s u
  have same : value q a = value p a := by
    unfold value
    linarith
  have all (t : ℝ) : value p t = value q t :=
    mul_left_cancel₀ ha.ne' (by rw [eq,same])
  have h₀ := all 0
  have h₁ := all 1
  simp only [value] at h₀ h₁
  exact Prod.ext (by linarith) (by linarith)

theorem Represents.left (h : Represents a q z v) {t : ℝ} (ht : 0 < value q t) :
    form (t-a) z ≠ 0 := by
  intro bad
  have nz := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [h t,bad,mul_zero,zero_mul] at nz
  exact nz rfl

private theorem factor_product (h : Represents a q z v) (ha : 0 < value q a)
    {t : ℝ} (ht : 0 < value q t) (r : ℝ) :
    factor (t-a) r z * factor (t-a) r v = value q a ^ r / value q t ^ r := by
  have e := congrArg norm (h t)
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos ht,abs_of_pos ha,mul_assoc] at e
  rw [factor_eq,factor_eq,← Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
    ← (div_eq_iff ha.ne').mpr (e.trans (mul_comm ..)),Real.rpow_neg (by positivity),
    Real.div_rpow ht.le ha.le,inv_div]

variable {n : ℕ} {t c : Fin (n+1) → ℝ} {r : ℝ}

/-- A zero zeroth and first moment gives both ordered rows, even for equal slots. -/
theorem rows (h : Represents (t 0) q z v) (pos : ∀ j, 0 < value q (t j))
    (zero : ∑ j, c j / value q (t j)^(1+r) = 0)
    (one : ∑ j, t j * (c j / value q (t j)^(1+r)) = 0) :
    NoPole (fun j => t j - t 0) ![z,v] ∧
    system (fun j => t j - t 0) c (fun _ : Fin 2 => r) ![z,v] = 0 := by
  have vanish {u w : ℂ} (rep : Represents (t 0) q u w) :
      row (fun j => t j - t 0) (weights (fun j => t j - t 0) c
        (fun _ : Fin 2 => r) ![z,v]) u = 0 := by
    let f (j) := c j / value q (t j) ^ (1+r)
    have first : ∑ j, (f j : ℂ) = 0 := by
      rw [← Complex.ofReal_sum,show ∑ j, f j = 0 from zero,Complex.ofReal_zero]
    have next : ∑ j, (t j : ℂ) * f j = 0 := by
      simp_rw [← Complex.ofReal_mul]
      rw [← Complex.ofReal_sum,show ∑ j, t j * f j = 0 from one,Complex.ofReal_zero]
    have test : ∑ j, form (t j - t 0) w * (f j : ℂ) = 0 := by
      simp only [form,Complex.ofReal_sub,add_mul,sub_mul,mul_assoc,one_mul,
        sum_add_distrib,sum_sub_distrib]
      simp_rw [mul_left_comm _ w (f _ : ℂ)]
      rw [← mul_sum,← mul_sum,← mul_sum,next,first]
      ring
    let k := (value q (t 0) : ℂ) * (value q (t 0) ^ r : ℝ)
    rw [← mul_zero k,← test,mul_sum,row]
    refine sum_congr rfl fun j _ => ?_
    simp only [weights,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
      factor_product h (pos 0) (pos j),f,k,Real.rpow_add (pos j),Real.rpow_one]
    push_cast
    have nz := Complex.ofReal_ne_zero.mpr (pos j).ne'
    have nr := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (pos j) r).ne'
    field_simp [rep.left (pos j)]
    rw [rep (t j)]
    ring
  constructor
  · intro i j
    fin_cases i
    · exact h.left (pos j)
    · exact h.swap.left (pos j)
  · funext i
    fin_cases i
    · exact vanish h
    · exact vanish h.swap

end
end Max.Hypotheses.PolyMax.Projective.Quadratic
