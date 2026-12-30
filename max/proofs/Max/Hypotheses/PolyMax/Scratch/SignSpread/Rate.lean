import Max.Hypotheses.PolyMax.Scratch.SignSpread.Physical

/-! # The general subexponential target and the cost of a threshold

The quantifier over integer d tests every positive exponential rate.
The same condition can be stated with any real base greater than one.
To detect an excessive population for denominator d we set k = ⌊n/(4d)⌋
and tolerate all populations up to 2^k.
-/

namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.Rate

open Filter Challenge

set_option autoImplicit false
noncomputable section

variable {n d k : ℕ}

/-- Open for arbitrary configurations of signed charges in space. -/
def Subexp : Prop :=
  ∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, maxCount n ≤ 2^(n/d)

theorem real_iff : Subexp ↔
    ∀ b : ℝ, 1 < b → ∀ᶠ n : ℕ in atTop, (maxCount n : ℝ) ≤ b^n := by
  constructor
  · intro h b hb
    obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (2:ℝ) hb
    have pos : 0 < d := by
      by_contra! bad
      rw [Nat.eq_zero_of_le_zero bad,pow_zero] at hd
      norm_num at hd
    filter_upwards [h d pos] with n hn
    calc
      _ ≤ (2:ℝ)^(n/d) := by exact_mod_cast hn
      _ ≤ (b^d)^(n/d) := pow_le_pow_left₀ (by norm_num) hd.le _
      _ ≤ _ := (pow_mul b d (n/d)).symm.le.trans
        (pow_le_pow_right₀ hb.le (Nat.mul_div_le n d))
  intro h d hd
  let b := (2:ℝ) ^ ((d:ℝ)⁻¹/2)
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) (by positivity)
  have root : b^(2*d) = 2 := by
    unfold b
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    have nz : (d:ℝ) ≠ 0 := by positivity
    rw [show (d:ℝ)⁻¹/2 * ((2*d:ℕ):ℝ) = 1 by push_cast; field_simp,Real.rpow_one]
  filter_upwards [h b hb,eventually_ge_atTop d] with n hn low
  have sub : n ≤ 2*d*(n/d) := by
    have rem := Nat.mod_lt n hd
    have share := Nat.mul_le_mul_left d (show 1 ≤ n/d from (Nat.le_div_iff_mul_le hd).mpr
      (by simpa using low))
    have eq := Nat.mod_add_div n d
    rw [mul_assoc]
    omega
  have le := hn.trans (pow_le_pow_right₀ hb.le sub)
  rw [pow_mul,root] at le
  exact_mod_cast le

theorem poly (C d a : ℕ) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, C*n^a ≤ 2^(n/d) := by
  let D := C*(2*d)^a
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt a
    (by norm_num : (1:ℝ) < 2)).const_mul (D:ℝ)
  rw [mul_zero] at lim
  obtain ⟨N,large⟩ := eventually_atTop.1
    (lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  filter_upwards [eventually_ge_atTop ((N+1)*d)] with n hn
  have share : N+1 ≤ n/d := (Nat.le_div_iff_mul_le hd).mpr hn
  have le := large (n/d) (by omega)
  change (D:ℝ) * (((n/d:ℕ):ℝ)^a / 2^(n/d)) < 1 at le
  rw [← mul_div_assoc,div_lt_one (by positivity)] at le
  have bound : D*(n/d)^a < 2^(n/d) := by exact_mod_cast le
  have scale : n ≤ 2*d*(n/d) := by
    have rem := Nat.mod_lt n hd
    have low := Nat.mul_le_mul_left d (show 1 ≤ n/d by omega)
    have eq := Nat.mod_add_div n d
    rw [mul_assoc]
    omega
  calc
    _ ≤ C*(2*d*(n/d))^a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale _)
    _ = D*(n/d)^a := by rw [mul_pow,← mul_assoc]
    _ ≤ _ := bound.le

def allowance (n d : ℕ) := n/(4*d)

theorem cost (hd : 0 < d) : ∀ᶠ n : ℕ in atTop,
    0 < allowance n d ∧ 2^allowance n d * (2*n^3 + n*2^allowance n d) ≤ 2^(n/d) := by
  have hp : 0 < 4*d := by omega
  filter_upwards [poly 3 (4*d) 3 hp,eventually_ge_atTop (4*d)] with n budget hn
  let k := allowance n d
  have hk : 0 < k := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hn)
  have low : n ≤ n^3 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ 2^k := Nat.one_le_two_pow
  have le : 3*k ≤ n/d := (Nat.le_div_iff_mul_le hd).mpr (by
    have h : k*(4*d) ≤ n := Nat.div_mul_le_self _ _
    rw [← mul_assoc] at h
    nlinarith)
  refine ⟨hk,?_⟩
  calc
    _ ≤ 2^k * (2*n^3*2^k+n^3*2^k) := Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.le_mul_of_pos_right _ one) (Nat.mul_le_mul_right _ low))
    _ = 2^k * ((3*n^3)*2^k) := by ring
    _ ≤ 2^k * (2^k*2^k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ budget)
    _ = 2^(3*k) := by rw [← pow_add,← pow_add]; congr 1; omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) le

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.Rate
