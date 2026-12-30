import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalTail

/-! # A linear order for an exponentially accurate divided tail

Twenty-four spare bits cover the derivatives of the three-dimensional
normalizations. There is no dependence on the absolute site scales.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalOrder

open RayRationalSeries RayRationalTail
set_option autoImplicit false
noncomputable section

variable {x : ℝ}

def steps (d : ℕ) := 96*(d+80)

def tiny (d : ℕ) := (1:ℝ)/2^(d+24)

def rem (d : ℕ) := divided (steps d+1)

theorem pos (d : ℕ) : 0 < tiny d := by unfold tiny; positivity

theorem spare (d : ℕ) : 2^24 * tiny d = 1/2^d := by
  rw [tiny,pow_add]
  field_simp

theorem geometric (k : ℕ) : (31/32:ℝ)^(96*k) ≤ 1/2^(3*k) := by
  rw [pow_mul,pow_mul,← one_pow k,← div_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) k

private theorem cap (N k : ℕ) (le : N+3 ≤ 2^k) : ((N:ℝ)+3)^2 ≤ (2^k:ℝ)^2 := by
  have a : (N:ℝ)+3 ≤ (2:ℝ)^k := by exact_mod_cast le
  exact pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg N) (by norm_num)) a 2

theorem enough (d : ℕ) : 2^21 * fee (steps d) ≤ tiny d := by
  have up : steps d + 3 ≤ 2^(d+80+7) := by
    rw [pow_add]
    unfold steps
    have := Nat.lt_two_pow_self (n := d+80)
    omega
  have lo := cap _ _ up
  unfold fee
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul lo (geometric (d+80)) (pow_nonneg (by norm_num) _) (sq_nonneg _))
    (by norm_num : (0:ℝ) ≤ 2^21)).trans
  rw [tiny,← pow_mul,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity)
    (by positivity),mul_one,one_mul,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem accuracy (d : ℕ) (p : 0 < x) (h : x ≤ 24/25) :
    |rem d x| ≤ tiny d ∧ |deriv (rem d) x| ≤ tiny d ∧ DifferentiableAt ℝ (rem d) x := by
  obtain ⟨a,b⟩ := bound (steps d) p h
  exact ⟨a.trans (enough d),b.trans (enough d),
    (rate (steps d+1) p (by linarith)).differentiableAt⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayRationalOrder
