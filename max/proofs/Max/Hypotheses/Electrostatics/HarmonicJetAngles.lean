import Max.Hypotheses.Electrostatics.HarmonicJetBasic

/-! # Explicit rays in the two complex planes -/

namespace Max.Hypotheses.Electrostatics.HarmonicJet

set_option autoImplicit false
noncomputable section

open Complex
open scoped Real

variable {n : ℕ}

def angle (δ : ℝ) (j : Fin n) : ℝ := (j.val * π + δ) / n

def left (j : Fin n) : ℝ := angle (π / 4) j

def right (j : Fin n) : ℝ := angle (-(π / 4)) j

def a (j : Fin n) : ℝ := Real.cos (left j) / Real.sin (left j)

def b (j : Fin n) : ℝ := Real.sin (right j) / Real.cos (right j)

private theorem angle_mul (δ : ℝ) (j : Fin n) :
    n * angle δ j = j.val * π + δ := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos j).ne'
  exact mul_div_cancel₀ _ hn

private theorem label_lt (j : Fin n) : (j.val : ℝ) + 1 ≤ n := by
  exact_mod_cast j.isLt

theorem sin_left_pos (j : Fin n) : 0 < Real.sin (left j) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos j
  apply Real.sin_pos_of_pos_of_lt_pi
  · unfold left angle
    positivity
  · apply (div_lt_iff₀ hn).mpr
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_right (label_lt j) Real.pi_pos.le]

theorem cos_right_ne_zero (k : Fin n) : Real.cos (right k) ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := Real.cos_eq_zero_iff.mp h
  have e : (n : ℝ) * right k = k.val * π + -(π / 4) := angle_mul _ _
  rw [hm] at e
  have parity : (2 * (n : ℝ) * (2 * m + 1)) = 4 * (k.val : ℝ) - 1 := by
    apply mul_right_cancel₀ Real.pi_pos.ne'
    linarith
  have impossible : 2 * (n : ℤ) * (2 * m + 1) = 4 * (k.val : ℤ) - 1 := by
    exact_mod_cast parity
  rw [mul_assoc] at impossible
  omega

private theorem angle_sub_lt (δ : ℝ) (j k : Fin n) : angle δ j - angle δ k < π := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos j
  apply (mul_lt_mul_iff_right₀ hn).mp
  rw [mul_sub, angle_mul, angle_mul]
  have hj : (j.val : ℝ) < n := by exact_mod_cast j.isLt
  linarith [mul_lt_mul_of_pos_right hj Real.pi_pos,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) k.val) Real.pi_pos.le]

private theorem label_eq (δ : ℝ) {j k : Fin n}
    (h : Real.sin (angle δ j - angle δ k) = 0) : j = k := by
  have he := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [angle_sub_lt δ k j])
    (angle_sub_lt δ j k)).mp h
  have he' := congrArg (fun t : ℝ => (n : ℝ) * t) (sub_eq_zero.mp he)
  rw [angle_mul, angle_mul] at he'
  exact Fin.ext (by exact_mod_cast mul_right_cancel₀ Real.pi_pos.ne' (add_right_cancel he'))

theorem a_injective : Function.Injective (a (n := n)) := by
  intro j k h
  have e := (div_eq_div_iff (sin_left_pos j).ne' (sin_left_pos k).ne').mp h
  apply label_eq (π / 4)
  rw [Real.sin_sub]
  change Real.sin (left j) * Real.cos (left k) - Real.cos (left j) * Real.sin (left k) = 0
  linear_combination -e

theorem b_injective : Function.Injective (b (n := n)) := by
  intro j k h
  have e := (div_eq_div_iff (cos_right_ne_zero j) (cos_right_ne_zero k)).mp h
  apply label_eq (-(π / 4))
  rw [Real.sin_sub]
  change Real.sin (right j) * Real.cos (right k) - Real.cos (right j) * Real.sin (right k) = 0
  linear_combination e

private theorem phase (δ : ℝ) (j : Fin n) :
    α * Complex.exp (angle δ j * I) ^ n =
      Complex.exp ((π / 4 + (δ : ℂ)) * I) * (-1) ^ j.val := by
  have e : (n : ℂ) * angle δ j = j.val * (π : ℂ) + δ := by
    exact_mod_cast angle_mul δ j
  unfold α
  rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← mul_assoc, e,
    ← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring

theorem left_phase (j : Fin n) :
    α * Complex.exp (left j * I) ^ n = I * (-1) ^ j.val := by
  rw [left, phase]
  push_cast
  rw [show (π : ℂ) / 4 + π / 4 = π / 2 by ring, Complex.exp_pi_div_two_mul_I]

theorem right_phase (k : Fin n) :
    α * Complex.exp (right k * I) ^ n = (-1) ^ k.val := by
  rw [right, phase]
  simp

theorem left_ray (j : Fin n) (y : ℝ) :
    ((a j * y : ℝ) : ℂ) + I * y =
      Complex.exp (left j * I) * ((y / Real.sin (left j) : ℝ) : ℂ) := by
  have h : (Real.sin (left j) : ℂ) ≠ 0 := by exact_mod_cast (sin_left_pos j).ne'
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, a]
  simp only [Complex.ofReal_mul, Complex.ofReal_div]
  field_simp

theorem right_ray (k : Fin n) (y : ℝ) :
    (y : ℂ) + I * ((b k * y : ℝ) : ℂ) =
      Complex.exp (right k * I) * ((y / Real.cos (right k) : ℝ) : ℂ) := by
  have h : (Real.cos (right k) : ℂ) ≠ 0 := by exact_mod_cast cos_right_ne_zero k
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, b]
  simp only [Complex.ofReal_mul, Complex.ofReal_div]
  field_simp

end
end Max.Hypotheses.Electrostatics.HarmonicJet
