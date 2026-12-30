import Navier.StatisticsCapture.Funs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The same correction updates a cell and a layer mean. Spatial variance
and temporal variance use different populations. Both use divisor n. -/

namespace Navier.StatisticsCapture

open Aeneas Aeneas.Std Result WP NavierStatisticsCapture

set_option autoImplicit false
noncomputable section
open scoped Classical

theorem next_spec (n : U64) :
    kernel.next n ⦃ out => match out with
      | none => n.val = U64.max
      | some k => k.val = n.val + 1 ∧ 0 < k.val ⦄ := by
  have check := U64.checked_add_bv_spec n 1#u64
  rw [kernel.next, spec_ok]
  cases h : U64.checked_add n 1#u64 with
  | none =>
    rw [h] at check
    have top : n.val ≤ U64.max := by scalar_tac
    have huge : U64.max < n.val + 1 := check
    exact Nat.le_antisymm top (by omega)
  | some k =>
    rw [h] at check
    have eq : k.val = n.val + 1 := check.2.1
    exact ⟨eq, by omega⟩

namespace RealModel

def cp : core.marker.Copy ℝ := ⟨{ clone := ok }⟩
def byte : core.convert.From ℝ U8 := ⟨fun n => ok n.val⟩
def cmp : core.cmp.PartialOrd ℝ ℝ where
  partialEqInst := { eq := fun a b => ok (decide (a = b)) }
  partial_cmp := fun a b => ok (some (if a < b then .lt else if b < a then .gt else .eq))
  lt := fun a b => ok (decide (a < b))

def mul : core.ops.arith.Mul ℝ ℝ ℝ := ⟨fun x y => ok (x * y)⟩
def add : core.ops.arith.Add ℝ ℝ ℝ := ⟨fun x y => ok (x + y)⟩
def div : core.ops.arith.Div ℝ ℝ ℝ := ⟨fun x y => ok (x / y)⟩

def mean (xs : List ℝ) := xs.sum / xs.length
def centered (xs : List ℝ) (m : ℝ) := (xs.map fun x => (x - m)^2).sum
def m2 (xs : List ℝ) := centered xs (mean xs)

/-- A change of origin for the squared deviations, including an empty plane. -/
theorem translate (xs : List ℝ) (a b : ℝ) : centered xs b =
    centered xs a + xs.length * (b^2 - a^2) - 2 * (b - a) * xs.sum := by
  induction xs with
  | nil => simp [centered]
  | cons x xs ih =>
    simp only [centered, List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one] at ih ⊢
    rw [ih]
    ring

theorem mean_sum (xs : List ℝ) : xs.length * mean xs = xs.sum := by
  cases xs with
  | nil => simp [mean]
  | cons x xs =>
    rw [mean, mul_div_cancel₀ _ (by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; positivity)]

theorem energy (xs : List ℝ) : 0 ≤ m2 xs := by
  unfold m2 centered
  exact List.sum_nonneg (fun z h => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
    exact sq_nonneg _)

/-- This is the spatial numerator used before dividing by the squared plane count. -/
theorem spatial (xs : List ℝ) :
    (xs.length : ℝ) * (xs.map fun x => x^2).sum - xs.sum * xs.sum = xs.length * m2 xs := by
  rw [m2, translate xs 0, show centered xs 0 = (xs.map fun x => x^2).sum by simp [centered],
    ← mean_sum xs]
  ring

theorem welford (xs : List ℝ) (x : ℝ) :
    kernel.update cp mul add div (m2 xs) (x - mean xs) xs.length (xs.length + 1 : ℝ) =
      ok (m2 (x :: xs)) := by
  simp only [kernel.update, mul, add, div, bind_tc_ok, m2, Result.ok.injEq]
  have step : centered (x :: xs) (mean (x :: xs)) =
      (x - mean (x :: xs))^2 + centered xs (mean (x :: xs)) := rfl
  have next : mean (x :: xs) = (x + xs.sum) / (xs.length + 1 : ℝ) := by
    simp [mean]
  rw [step, translate xs (mean xs) (mean (x :: xs)), next, ← mean_sum xs]
  have pos : (xs.length : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem population_rms (xs : List ℝ) :
    kernel.variance byte cmp div (m2 xs) xs.length ⦃ v =>
      v = m2 xs / xs.length ∧ 0 ≤ v ∧ 0 ≤ Real.sqrt v ∧ (Real.sqrt v)^2 = v ⦄ := by
  have pos := div_nonneg (energy xs) (Nat.cast_nonneg (α := ℝ) xs.length)
  simp only [kernel.variance, kernel.nonnegative, byte, cmp, div, bind_tc_ok,
    show (0#u8).val = 0 by rfl, Nat.cast_zero, decide_eq_true_eq]
  split
  next empty =>
    rw [spec_ok, empty, div_zero]
    simp
  · rw [if_neg pos.not_gt, spec_ok]
    exact ⟨rfl, pos, Real.sqrt_nonneg _, Real.sq_sqrt pos⟩

end RealModel
end
/-- info: 'Navier.StatisticsCapture.next_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms next_spec

/-- info: 'Navier.StatisticsCapture.RealModel.welford' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RealModel.welford

/-- info: 'Navier.StatisticsCapture.RealModel.spatial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RealModel.spatial

/-- info: 'Navier.StatisticsCapture.RealModel.population_rms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RealModel.population_rms

end Navier.StatisticsCapture
