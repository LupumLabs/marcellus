import Navier.Semantics.UnitSign.DepthLower.Leaf

/-! The certificate language leaves the dip family no factor freedom.

`dip = X^m + (A X - 1)^2` is positive at `0` and `1`, so both end exponents vanish. It is
square-free: `X dip' - m dip = (A X - 1)(m - (m - 2) A X)`, and `dip` is positive at the two
roots `1/A` and `m / ((m - 2) A)`, so `dip` is coprime to that product. A square factor `s`
divides `dip` and `dip'`, hence the product, hence is a unit. The cofactor is then a positive
rational multiple of `dip`. -/

namespace Navier.Semantics.UnitSign

open Polynomial

set_option autoImplicit false

noncomputable section

namespace DepthLower

/-- The rational dip polynomial, the certificate input. -/
abbrev dipQ (m A : ℕ) : ℚ[X] := X ^ m + (C (A : ℚ) * X - 1) ^ 2

theorem dipQ_map (m A : ℕ) : (dipQ m A).map (algebraMap ℚ ℝ) = dipR m A := by
  simp [dipQ, dipR]

theorem dipQ_eval (m A : ℕ) (u : ℚ) : (dipQ m A).eval u = u ^ m + (A * u - 1) ^ 2 := by
  simp

theorem dipQ_pos (m A : ℕ) {u : ℚ} (hu : 0 ≤ u) : 0 < (dipQ m A).eval u := by
  have h := dipR_pos m A (u := (u : ℝ)) (by exact_mod_cast hu)
  rw [dipR_eval] at h
  rw [dipQ_eval]
  exact_mod_cast h

theorem dipQ_natDegree {m : ℕ} (hm : 3 ≤ m) (A : ℕ) : (dipQ m A).natDegree = m := by
  have h2 : ((C (A : ℚ) * X - 1) ^ 2).natDegree ≤ 2 := by compute_degree
  rw [dipQ, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; omega),
    natDegree_X_pow]

/-- The square-freeness identity `X dip' - m dip = (A X - 1)(m - (m - 2) A X)`. -/
theorem dipQ_identity {m : ℕ} (hm : 1 ≤ m) (A : ℕ) :
    X * derivative (dipQ m A) - C (m : ℚ) * dipQ m A =
      (C (A : ℚ) * X - 1) * (C (m : ℚ) - C (((m : ℚ) - 2) * A) * X) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simp only [dipQ, derivative_add, derivative_pow, derivative_sub,
    derivative_mul, derivative_C, derivative_X, derivative_one, Nat.add_sub_cancel]
  simp only [map_sub, map_mul, map_natCast, map_ofNat, Nat.cast_add, Nat.cast_one, map_add,
    map_one]
  ring

theorem coprime_linear {p : ℚ[X]} {a r : ℚ} (ha : a ≠ 0) (hr : p.eval r ≠ 0) :
    IsCoprime p (C a * (X - C r)) := by
  rw [isCoprime_mul_unit_left_right (Polynomial.isUnit_C.mpr (IsUnit.mk0 a ha))]
  refine ((irreducible_X_sub_C r).coprime_iff_not_dvd.mpr ?_).symm
  rw [dvd_iff_isRoot]
  exact hr

theorem dipQ_coprime {m : ℕ} (hm : 3 ≤ m) {A : ℕ} (hA : 0 < A) :
    IsCoprime (dipQ m A) ((C (A : ℚ) * X - 1) * (C (m : ℚ) - C (((m : ℚ) - 2) * A) * X)) := by
  have ha : (0 : ℚ) < A := by exact_mod_cast hA
  have hm2 : (0 : ℚ) < (m : ℚ) - 2 := by
    have : (3 : ℚ) ≤ m := by exact_mod_cast hm
    linarith
  have e1 : (C (A : ℚ) * X - 1 : ℚ[X]) = C (A : ℚ) * (X - C (1 / (A : ℚ))) := by
    rw [mul_sub, ← C_mul, mul_one_div_cancel ha.ne', C_1]
  have hb : ((m : ℚ) - 2) * A ≠ 0 := by positivity
  have e2 : (C (m : ℚ) - C (((m : ℚ) - 2) * A) * X : ℚ[X]) =
      C (-(((m : ℚ) - 2) * A)) * (X - C ((m : ℚ) / (((m : ℚ) - 2) * A))) := by
    have h : -(((m : ℚ) - 2) * A) * ((m : ℚ) / (((m : ℚ) - 2) * A)) = -(m : ℚ) := by
      field_simp
    rw [mul_sub, ← C_mul, h, C_neg, C_neg]
    ring
  rw [e1, e2]
  refine IsCoprime.mul_right (coprime_linear ha.ne' (dipQ_pos m A (by positivity)).ne')
    (coprime_linear (neg_ne_zero.mpr hb) (dipQ_pos m A ?_).ne')
  have : (0 : ℚ) ≤ m := Nat.cast_nonneg m
  positivity

/-- A square divisor divides the derivative. -/
theorem dvd_derivative_of_sq_dvd {s q : ℚ[X]} (h : s ^ 2 ∣ q) : s ∣ derivative q := by
  obtain ⟨g, rfl⟩ := h
  rw [derivative_mul, derivative_pow]
  refine dvd_add (Dvd.intro (C ((2 : ℕ) : ℚ) * derivative s * g) ?_)
    (Dvd.intro (s * derivative g) (by ring))
  simp only [Nat.add_one_sub_one, pow_one]
  ring

end DepthLower

open DepthLower

/-- Certificate shape: every valid certificate for the dip family, under any of the three claims,
has both end exponents `0`, a nonzero constant square factor and a positive rational multiple
of the input as its cofactor. -/
theorem dip_certificate_shape {m A : ℕ} (hm : 3 ≤ m) (hA : 0 < A) {c : Certificate}
    (hc : c.Valid (X ^ m + (C (A : ℚ) * X - 1) ^ 2)) :
    c.alpha = 0 ∧ c.beta = 0 ∧ c.square.natDegree = 0 ∧ c.square ≠ 0 ∧
      ∃ q : ℚ, 0 < q ∧ c.cofactor = C q * (X ^ m + (C (A : ℚ) * X - 1) ^ 2) := by
  have hf := hc.factor
  have hk := hc.scale_pos
  have hval (u : ℚ) := congrArg (eval u) hf
  -- end exponents
  have halpha : c.alpha = 0 := by
    by_contra hne
    have h0 := hval 0
    simp only [eval_mul, eval_C, eval_pow, eval_X, zero_pow hne, zero_mul] at h0
    have := dipQ_pos m A (le_refl (0 : ℚ))
    exact (mul_pos hk this).ne' h0
  have hbeta : c.beta = 0 := by
    by_contra hne
    have h1 := hval 1
    simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one, sub_self,
      zero_pow hne, mul_zero, zero_mul] at h1
    have := dipQ_pos m A (zero_le_one' ℚ)
    exact (mul_pos hk this).ne' h1
  rw [halpha, hbeta, pow_zero, pow_zero, one_mul, one_mul] at hf
  -- the square factor is a unit
  have hsq : c.square ^ 2 ∣ dipQ m A := by
    have h1 : c.square ^ 2 ∣ C c.scale * dipQ m A := ⟨c.cofactor, hf⟩
    exact (isUnit_C.mpr (Ne.isUnit hk.ne')).dvd_mul_left.mp h1
  have hs1 : c.square ∣ dipQ m A := (dvd_pow_self _ two_ne_zero).trans hsq
  have hs2 : c.square ∣ derivative (dipQ m A) := dvd_derivative_of_sq_dvd hsq
  have hs3 : c.square ∣ X * derivative (dipQ m A) - C (m : ℚ) * dipQ m A :=
    dvd_sub (dvd_mul_of_dvd_right hs2 _) (dvd_mul_of_dvd_right hs1 _)
  rw [dipQ_identity (by omega)] at hs3
  have hunit : IsUnit c.square := (dipQ_coprime hm hA).isUnit_of_dvd' hs1 hs3
  obtain ⟨r, hr, hrs⟩ := Polynomial.isUnit_iff.mp hunit
  have hr0 : r ≠ 0 := hr.ne_zero
  refine ⟨halpha, hbeta, natDegree_eq_zero_of_isUnit hunit, hunit.ne_zero,
    (r ^ 2)⁻¹ * c.scale, by positivity, ?_⟩
  rw [← hrs, ← C_pow] at hf
  calc
    c.cofactor = C ((r ^ 2)⁻¹) * (C (r ^ 2) * c.cofactor) := by
      rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ (pow_ne_zero 2 hr0), C_1, one_mul]
    _ = C ((r ^ 2)⁻¹ * c.scale) * (X ^ m + (C (A : ℚ) * X - 1) ^ 2) := by
      rw [← hf, C_mul, mul_assoc]

end

end Navier.Semantics.UnitSign

/-- info: 'Navier.Semantics.UnitSign.dip_certificate_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.dip_certificate_shape

/-- info: 'Navier.Semantics.UnitSign.DepthLower.dipQ_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.UnitSign.DepthLower.dipQ_identity
