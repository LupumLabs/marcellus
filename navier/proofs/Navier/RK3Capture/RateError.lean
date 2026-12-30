import Navier.RK3Capture.WideArithmetic

/-! Error propagation through ordered Wide additions and rate products. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Weighted
open Navier.WideCapture (roundoff)

namespace Viscous

/-- The allowance is determined by the trace. Only the Wide value is
stored at runtime. -/
structure Estimate where
  out : Wide
  allowance : ℝ

namespace Estimate

def zero : Estimate := ⟨Wide.zero, 0⟩

def Close (x : Estimate) (a : ℝ) : Prop := |x.out.value - a| ≤ x.allowance

theorem zero_close : zero.Close 0 := by simp [Close, zero, Wide.zero_value]

theorem zero_nonneg : 0 ≤ zero.out.value := Wide.zero_value.ge

structure Load (s : Sample) (x : Estimate) : Prop where
  run : Wide.Loads s x.out
  cost : x.allowance = 0

structure Add (x y z : Estimate) : Prop where
  run : Wide.Added x.out y.out z.out
  cost : z.allowance = x.allowance + y.allowance + roundoff (x.out.value + y.out.value)

/-- Use the two stored magnitudes and both input allowances, including
their product. No division by a computed rate or a sum of mixed signs. -/
structure Mul (x y z : Estimate) : Prop where
  run : Wide.Multiplied x.out y.out z.out
  cost : z.allowance = |x.out.value| * y.allowance +
    (|y.out.value| + y.allowance) * x.allowance + roundoff (x.out.value * y.out.value)

variable {x y z : Estimate} {a b : ℝ} {s : Sample}

theorem Load.close (h : Load s x) : x.Close s.value := by
  simp only [Close, h.run.exact, h.cost, sub_self, abs_zero, le_refl]

theorem Close.nonneg (hx : x.Close a) : 0 ≤ x.allowance := (abs_nonneg _).trans hx

theorem Close.size (hx : x.Close a) : |a| ≤ |x.out.value| + x.allowance := by
  have h := abs_sub_abs_le_abs_sub a x.out.value
  rw [abs_sub_comm] at h
  exact sub_le_iff_le_add'.mp (h.trans hx)

theorem Add.close (h : Add x y z) (hx : x.Close a) (hy : y.Close b) : z.Close (a + b) := by
  rw [Close, h.cost, add_comm _ (roundoff _)]
  apply (abs_sub_le _ (x.out.value + y.out.value) _).trans
  rw [show x.out.value + y.out.value - (a + b) =
    (x.out.value - a) + (y.out.value - b) by ring]
  exact add_le_add h.run.error ((abs_add_le _ _).trans (add_le_add hx hy))

theorem Mul.close (h : Mul x y z) (hx : x.Close a) (hy : y.Close b) : z.Close (a * b) := by
  rw [Close, h.cost, add_comm _ (roundoff _)]
  apply (abs_sub_le _ (x.out.value * y.out.value) _).trans
  rw [show x.out.value * y.out.value - a * b =
    x.out.value * (y.out.value - b) + b * (x.out.value - a) by ring]
  apply add_le_add h.run.error
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
    (mul_le_mul hy.size hx (abs_nonneg _) (add_nonneg (abs_nonneg _) hy.nonneg))

end Estimate

variable {α : Type}

/-- Accumulate first to last, never regrouping by worker. The same
order applies within a row, across the rows of a layer and across layers. -/
inductive Fold (read : α → Estimate → Prop) : Estimate → List α → Estimate → Prop
  | done (start : Estimate) : Fold read start [] start
  | next {start term sum out : Estimate} {x : α} {xs : List α} (head : read x term)
      (step : start.Add term sum) (rest : Fold read sum xs out) : Fold read start (x :: xs) out

def Sum (read : α → Estimate → Prop) := Fold read Estimate.zero

variable {read : α → Estimate → Prop} {xs : List α} {out : Estimate}

theorem Sum.close (h : Sum read xs out) (target : α → ℝ)
    (item : ∀ {a y}, read a y → y.Close (target a)) :
    out.Close (xs.map target).sum := by
  suffices ∀ {start xs out}, Fold read start xs out → ∀ {v : ℝ}, start.Close v →
      out.Close (v + (xs.map target).sum) by
    simpa only [zero_add] using this h Estimate.zero_close
  intro start xs out run
  induction run with
  | done => simp
  | next head step _ ih =>
    intro v prior
    simpa only [List.map_cons, List.sum_cons, add_assoc] using
      ih (step.close prior (item head))

theorem Sum.nonneg (h : Sum read xs out)
    (item : ∀ {a y}, read a y → 0 ≤ y.out.value) : 0 ≤ out.out.value := by
  suffices ∀ {start xs out}, Fold read start xs out → 0 ≤ start.out.value → 0 ≤ out.out.value from
    this h Estimate.zero_nonneg
  intro start xs out run
  induction run with
  | done => exact id
  | next head step _ ih => exact fun pos => ih (step.run.nonneg pos (item head))

end Viscous

/-- info: 'Navier.RK3Capture.Viscous.Estimate.Mul.close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Viscous.Estimate.Mul.close

/-- info: 'Navier.RK3Capture.Viscous.Sum.close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Viscous.Sum.close

/-- info: 'Navier.RK3Capture.Viscous.Sum.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Viscous.Sum.nonneg

end
end Navier.RK3Capture
