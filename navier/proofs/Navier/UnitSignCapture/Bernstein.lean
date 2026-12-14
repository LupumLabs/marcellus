import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Positivity on a dyadic leaf from the scaled Bernstein coefficients of the kernel.

On the leaf `[a / s, (a + 1) / s]` with `s = 2^D`, the kernel forms
`G(t) = Σ_j h_j (a + (a + 1) t)^j (s (1 + t))^(n − j)`. Its value at `t = v / (1 − v)` is
`(s / (1 − v))^n h((a + v) / s)`, and its coefficient of `t^n` is `s^n h((a + 1) / s)`. So
nonnegative coefficients with positive first and `n`-th ones give `h > 0` on the closed leaf.
-/

namespace Navier.UnitSignCapture

open Polynomial

set_option autoImplicit false

/-- The polynomial `G` whose coefficients the kernel tests on a leaf. -/
noncomputable def leafPoly (h : ℕ → ℤ) (n : ℕ) (index scale : ℤ) : ℤ[X] :=
  ∑ j ∈ Finset.range (n + 1),
    C (h j) * (C index + C (index + 1) * X) ^ j * (C scale + C scale * X) ^ (n - j)

private theorem linear_natDegree (a b : ℤ) : (C a + C b * X).natDegree ≤ 1 := by
  rw [add_comm]
  exact natDegree_linear_le

private theorem linear_coeff_one (a b : ℤ) : (C a + C b * X).coeff 1 = b := by
  rw [coeff_add, coeff_C, coeff_C_mul, coeff_X_one]
  simp

/-- The `n`-th coefficient of `G` is the scaled value of `h` at the right end. -/
theorem leafPoly_coeff_top (h : ℕ → ℤ) (n : ℕ) (index scale : ℤ) :
    (leafPoly h n index scale).coeff n =
      ∑ j ∈ Finset.range (n + 1), h j * (index + 1) ^ j * scale ^ (n - j) := by
  rw [leafPoly, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j member
  have below : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp member)
  rw [mul_assoc, coeff_C_mul]
  have key := coeff_mul_add_eq_of_natDegree_le
    (natDegree_pow_le_of_le j (linear_natDegree index (index + 1)))
    (natDegree_pow_le_of_le (n - j) (linear_natDegree scale scale))
  rw [coeff_pow_of_natDegree_le (linear_natDegree _ _),
    coeff_pow_of_natDegree_le (linear_natDegree _ _), linear_coeff_one, linear_coeff_one,
    show j * 1 + (n - j) * 1 = n by omega] at key
  rw [key]
  ring

/-- Real value of `G` at `t`. -/
theorem leafPoly_eval (h : ℕ → ℤ) (n : ℕ) (index scale : ℤ) (t : ℝ) :
    (leafPoly h n index scale).eval₂ (Int.castRingHom ℝ) t =
      ∑ j ∈ Finset.range (n + 1), (h j : ℝ) * ((index : ℝ) + ((index : ℝ) + 1) * t) ^ j *
        ((scale : ℝ) + (scale : ℝ) * t) ^ (n - j) := by
  simp only [leafPoly, eval₂_finsetSum, eval₂_mul, eval₂_pow, eval₂_add, eval₂_C, eval₂_X]
  simp only [eq_intCast, Int.cast_add, Int.cast_one]

/-- A polynomial with nonnegative coefficients is at least its constant term on `t ≥ 0`. -/
theorem constant_le_eval (p : ℤ[X]) (nonneg : ∀ k, 0 ≤ p.coeff k) {t : ℝ} (ht : 0 ≤ t) :
    (p.coeff 0 : ℝ) ≤ p.eval₂ (Int.castRingHom ℝ) t := by
  rw [eval₂_eq_sum_range]
  have term (i : ℕ) : 0 ≤ (Int.castRingHom ℝ) (p.coeff i) * t ^ i := by
    have := nonneg i
    simp only [eq_intCast]
    positivity
  calc (p.coeff 0 : ℝ) = (Int.castRingHom ℝ) (p.coeff 0) * t ^ 0 := by simp
    _ ≤ _ := Finset.single_le_sum (fun i _ => term i) (by simp)

/-- The scaled Bernstein test on one leaf proves `h > 0` on the closed leaf. -/
theorem leaf_positive (h : ℕ → ℤ) (n a D : ℕ)
    (nonneg : ∀ k, 0 ≤ (leafPoly h n a (2 ^ D)).coeff k)
    (first : 0 < (leafPoly h n a (2 ^ D)).coeff 0)
    (last : 0 < (leafPoly h n a (2 ^ D)).coeff n) :
    ∀ x ∈ Set.Icc ((a : ℝ) / 2 ^ D) (((a : ℝ) + 1) / 2 ^ D),
      0 < ∑ j ∈ Finset.range (n + 1), (h j : ℝ) * x ^ j := by
  intro x ⟨lower, upper⟩
  set s : ℝ := 2 ^ D with hs
  have spos : 0 < s := by positivity
  rcases upper.lt_or_eq with inner | right
  · -- `v = s x − a` lies in `[0, 1)`; evaluate `G` at `t = v / (1 − v)`.
    set q : ℝ := (a : ℝ) + 1 - s * x with hq
    have qpos : 0 < q := by
      have := (lt_div_iff₀ spos).1 inner
      rw [hq]
      linarith
    have vnonneg : 0 ≤ s * x - a := by
      have := (div_le_iff₀ spos).1 lower
      linarith
    set t : ℝ := (s * x - a) / q with ht
    have tnonneg : 0 ≤ t := div_nonneg vnonneg qpos.le
    have value := constant_le_eval _ nonneg tnonneg
    rw [leafPoly_eval] at value
    have linear : (a : ℝ) + ((a : ℝ) + 1) * t = x * (s / q) := by
      rw [ht]
      field_simp
      rw [hq]
      ring
    have scaled : s + s * t = s / q := by
      rw [ht]
      field_simp
      rw [hq]
      ring
    have each (j : ℕ) (member : j ∈ Finset.range (n + 1)) :
        (h j : ℝ) * ((a : ℝ) + ((a : ℝ) + 1) * t) ^ j * (s + s * t) ^ (n - j) =
          (s / q) ^ n * ((h j : ℝ) * x ^ j) := by
      have below : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp member)
      rw [linear, scaled, mul_pow, mul_assoc, mul_assoc, ← pow_add, Nat.add_sub_cancel' below]
      ring
    have cast : ((2 ^ D : ℤ) : ℝ) = s := by rw [hs]; push_cast; rfl
    simp only [Int.cast_natCast, cast] at value
    rw [Finset.sum_congr rfl each, ← Finset.mul_sum] at value
    have factor : 0 < (s / q) ^ n := by positivity
    have constant : (0 : ℝ) < ((leafPoly h n a (2 ^ D)).coeff 0 : ℝ) := by exact_mod_cast first
    exact pos_of_mul_pos_right (constant.trans_le value) factor.le
  · -- At the right end the `n`-th coefficient is `s^n h((a + 1) / s)`.
    rw [right]
    have top := leafPoly_coeff_top h n a (2 ^ D)
    have real : (0 : ℝ) < ∑ j ∈ Finset.range (n + 1),
        (h j : ℝ) * ((a : ℝ) + 1) ^ j * s ^ (n - j) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) top
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_natCast,
        Int.cast_one, Int.cast_ofNat] at this
      rw [hs, ← this]
      exact_mod_cast last
    have each (j : ℕ) (member : j ∈ Finset.range (n + 1)) :
        (h j : ℝ) * ((a : ℝ) + 1) ^ j * s ^ (n - j) =
          s ^ n * ((h j : ℝ) * (((a : ℝ) + 1) / s) ^ j) := by
      have below : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp member)
      have split : s ^ n = s ^ j * s ^ (n - j) := by rw [← pow_add, Nat.add_sub_cancel' below]
      rw [split, div_pow]
      field_simp
    rw [Finset.sum_congr rfl each, ← Finset.mul_sum] at real
    exact pos_of_mul_pos_right real (by positivity)

end Navier.UnitSignCapture
