import Navier.WideCapture.Alignment

/-! One Wide arithmetic operation, including an underflow after rounding. -/

namespace Navier.WideCapture

open Aeneas Aeneas.Std Result WP NavierWideCapture
open Navier.ExactSumCapture
open Navier.SourceProofs.Word (exponent fraction magnitude)
open Navier.ExactRoundCapture (signedBy)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactRoundCapture (errorBound spacing spacing_pos value_eq)
open Navier.ExactSumCapture.Stage (NormalDigits)

/-- Cancelling significands cannot produce a nonzero subnormal. -/
theorem DigitRound.relative {x : ℝ} {y : U64} (h : DigitRound x y) (range : Resolved x) :
    |realValue y - x| ≤ |x| / 2^53 := by
  rcases range with rfl | lo
  · have nearest := (h.nearest 0#u64 (by decide)).minimal
    have zero : realValue 0#u64 = 0 := by
      rw [value_eq, show magnitude 0#u64 = 0 by decide]
      simp [signedBy]
    simpa only [zero, zero_sub, abs_neg, sub_zero, abs_zero, zero_div] using nearest
  refine h.error.trans (max_le ?_ le_rfl)
  exact le_trans (by norm_num [spacing])
    (div_le_div_of_nonneg_right lo (by positivity : (0:ℝ) ≤ 2^53))

def least : ℝ := 2^(-(2^20) : ℤ)

/-- The only exception to unit roundoff is saturation at the lower
extended exponent limit. There the entire term can disappear. -/
def roundoff (x : ℝ) : ℝ := if |x| ≤ least then |x| else |x| / 2^53

private theorem underflow {w : U64} {p : I64} (finite : exponent w < 2047)
    (low : total w p < -(2^20)) :
    |realValue w * 2^p.val| ≤ (1 - 1 / 2^53) * least := by
  by_cases hz : magnitude w = 0
  · have zero : realValue w = 0 := by rw [value_eq, hz]; simp [signedBy]
    rw [zero, zero_mul, abs_zero]
    exact mul_nonneg (by norm_num) (zpow_pos (by norm_num) _).le
  obtain ⟨⟨digits, power⟩, call, norm, _, eq⟩ := spec_imp_exists (from_word w finite)
  have spec := split_spec w 0#i64
  rw [call, spec_ok, Split, if_neg finite.ne, if_neg hz, Rescaled] at spec
  have high : total w 0#i64 ≤ 2^20 := by
    by_contra! large
    rw [if_pos large] at spec
    have bad : exponent digits = 2047 := spec.1.2.1
    change NormalDigits digits power at norm
    rcases norm with h | h <;> omega
  have floor : -(2^20) ≤ total w 0#i64 := by
    rw [total, show (0#i64).val = 0 by rfl, binade]
    split <;> omega
  rw [if_neg (not_lt.mpr high), if_neg (not_lt.mpr floor)] at spec
  have value : power.val = binade w := by
    simpa only [total, show (0#i64).val = 0 by rfl, zero_add] using spec.2.2.1
  have unit := (unit_bounds (x := digits) spec.2.1).2
  have cutoff : (2:ℝ)^(power.val + p.val) ≤ least / 2 := by
    unfold total at low
    unfold least
    rw [div_eq_mul_inv, ← zpow_sub_one₀ (by norm_num : (2:ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  change realValue digits * 2^power.val = realValue w at eq
  rw [← eq, mul_assoc, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
    abs_mul, abs_of_pos (zpow_pos (by norm_num : (0:ℝ) < 2) _)]
  have positive := zpow_pos (by norm_num : (0:ℝ) < 2) (power.val + p.val)
  apply (mul_le_mul unit cutoff positive.le (by norm_num)).trans
  exact le_of_eq (by ring)

theorem roundoff_nonneg (x : ℝ) : 0 ≤ roundoff x := by
  unfold roundoff
  split <;> positivity

/-- The bound depends only on the exact value of this operation.
No assumption that the combined exponent fits the lower limit. -/
theorem split_error {x : ℝ} {w y : U64} {p : I64} {q : I32}
    (finite : exponent w < 2047) (normal : NormalDigits y q)
    (run : normalize.split w p = ok (y, q)) (h : DigitRound x w) (range : Resolved x) :
    |realValue y * 2^q.val - x * 2^p.val| ≤ roundoff (x * 2^p.val) := by
  have admits := (finite_iff finite run).mp (by rcases normal with z | nz <;> omega)
  have spec := finite_spec w p finite admits
  rw [run, spec_ok] at spec
  have val : realValue y * 2^q.val = stored w p := spec.2.2
  have pos := zpow_pos (by norm_num : (0:ℝ) < 2) p.val
  have err := mul_le_mul_of_nonneg_right (h.relative range) pos.le
  rw [← abs_of_pos pos, ← abs_mul, sub_mul, div_mul_eq_mul_div, ← abs_mul] at err
  rw [val, stored, roundoff]
  by_cases low : total w p < -(2^20)
  · have small := underflow finite low
    have tri := abs_sub_abs_le_abs_sub (x * 2^p.val) (realValue w * 2^p.val)
    rw [abs_sub_comm] at tri
    have tiny : |x * 2^p.val| ≤ least := by linarith only [err, small, tri]
    rw [if_pos low, if_pos tiny, zero_sub, abs_neg]
  rw [if_neg low]
  split
  · exact err.trans (by linarith [abs_nonneg (x * 2^p.val)])
  · exact err

/-- info: 'Navier.WideCapture.DigitRound.relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DigitRound.relative

/-- info: 'Navier.WideCapture.split_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms split_error

end
end Navier.WideCapture
