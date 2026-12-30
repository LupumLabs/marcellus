import Navier.RK3Capture.WorkReports
import Navier.ExactSumCapture.GroupUpdates

/-! One uniform drive or neutral correction scales the complete
velocity sum of an axis on a worker. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactSumCapture.Worker
open NavierExactSumCapture

namespace Weighted

structure Sample where
  bits : U64
  finite : exponent bits < 2047

def Sample.value (x : Sample) := realValue x.bits

theorem Sample.size (x : Sample) : |x.value| ≤ 2^1024 := real_bound x.bits x.finite

def half : U64 := 4602678819172646912#u64

theorem half_finite : exponent half < 2047 := by decide

theorem half_value : realValue half = 1/2 := by
  have units : Navier.SourceProofs.Word.magnitude half = 2^1073 := by decide
  rw [Navier.ExactRoundCapture.value_eq, units, Navier.ExactRoundCapture.signedBy,
    if_neg (by decide), Navier.ExactRoundCapture.spacing, Nat.cast_zero, zero_sub,
    zpow_neg, Nat.cast_pow, Nat.cast_ofNat,
    show (2:ℝ)^(1074:ℤ) = 2^(1074:ℕ) from zpow_natCast 2 1074, ← div_eq_mul_inv,
    show (1074 : ℕ) = 1073 + 1 by decide, pow_succ (2:ℝ) 1073, ← div_div]
  rw [div_self (by positivity)]

theorem weight_size (s : Stage) : |realValue (weight s)| ≤ 4 := by
  cases s <;> norm_num [weight, one_value, four_value]

/-- The second scaling uses `weight * 1`, so an input that already
contains three factors still has room for every digit. -/
theorem weight_margin (s : Stage) {x : ℝ} (grid : OnGrid 3223 x) (size : |x| ≤ 2^3139) :
    Margin (weight s) one x := by
  intro p call _
  have exp : (do
      let y ← kulisch.pair (weight s) one .Full
      pure y.exponent.val) =
      (ok (match s with | .First | .Second => -104 | .Third => -102) : Result ℤ) := by
    cases s <;> rfl
  rw [call, bind_tc_ok] at exp
  have range : -104 ≤ p.exponent.val ∧ p.exponent.val ≤ -102 := by
    cases s <;> simp_all only [pure, Result.ok.injEq] <;> omega
  exact ⟨3223, 3139, 17, 117, grid, size, by decide, by decide, by omega, by omega⟩

theorem sum_size {α : Type} (xs : List α) (f : α → ℝ) {n : ℕ}
    (count : xs.length < 2^64) (size : ∀ a, |f a| ≤ 2^n) :
    |(xs.map f).sum| ≤ 2^(64+n) := by
  have all : |(xs.map f).sum| ≤ (xs.length:ℝ) * 2^n := by
    clear count
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul, add_comm (_ * _)]
      exact (abs_add_le _ _).trans (add_le_add (size a) ih)
  rw [pow_add]
  exact all.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast count.le) (by positivity))

def velocity (xs : List Sample) : Result Acc :=
  Execution.serial (xs.map fun x => Increment.word x.bits x.finite)

theorem velocity_sum (xs : List Sample) (count : xs.length < 2^64) :
    Represents (velocity xs) (xs.map Sample.value).sum := by
  have h := (Execution.serial_spec (xs.map fun x => Increment.word x.bits x.finite)).represents
    (by rwa [List.length_map])
  rw [List.map_map] at h
  exact h

def uniform (s : Stage) (drive : Sample) (xs : List Sample)
    (count : xs.length < 2^64) : Increment :=
  .rescale (weight s) drive.bits (weight_spec s).1 drive.finite (velocity_sum xs count)
    (OnGrid.sum xs _ (fun x => OnGrid.word x.bits))
    (sum_size xs _ count Sample.size) (by decide) (by decide)

theorem uniform_work (s : Stage) (drive : Sample) (xs : List Sample)
    (count : xs.length < 2^64) :
    (uniform s drive xs count).value =
      (xs.map fun u => realValue (weight s) * drive.value * u.value).sum := by
  change realValue (weight s) * drive.value * (xs.map Sample.value).sum = _
  clear count
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.map_cons, List.sum_cons, mul_add, ih, List.map_cons, List.sum_cons]

/-- The two pressure-reference corrections share the same velocity sum. -/
def correction (z : Sample) (xs : List Sample) (count : xs.length < 2^64) : Increment :=
  .rescale (negated one) z.bits (by rw [(negated_spec one).1]; exact one_finite)
    z.finite (velocity_sum xs count) (OnGrid.sum xs _ (fun x => OnGrid.word x.bits))
    (sum_size xs _ count Sample.size) (by decide) (by decide)

theorem correction_value (z : Sample) (xs : List Sample) (count : xs.length < 2^64) :
    (correction z xs count).value = -(z.value * (xs.map Sample.value).sum) := by
  change realValue (negated one) * z.value * (xs.map Sample.value).sum = _
  rw [(negated_spec one).2, one_value, neg_one_mul, neg_mul]

end Weighted

/-- info: 'Navier.RK3Capture.Weighted.half_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Weighted.half_value

/-- info: 'Navier.RK3Capture.Weighted.weight_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Weighted.weight_margin

/-- info: 'Navier.RK3Capture.Weighted.uniform_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Weighted.uniform_work

/-- info: 'Navier.RK3Capture.Weighted.correction_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Weighted.correction_value

end
end Navier.RK3Capture
