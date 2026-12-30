import Navier.ExactSumCapture.RatePermutation
import Navier.RK3Capture.GroupSamples

/-! The two EnergyRatesSum::weighted_total outputs use the same captured three-rate reduction. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture Navier.StaggeredCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open NavierExactSumCapture.kulisch (Rate)
open Navier.ExactSumCapture.Report (Scratch)
open Navier.ExactSumCapture.Stage (NormalDigits all_orders)

namespace Weighted

/-- A finite stored layer reduction, before attaching an RK3 weight. -/
structure Wide where
  digits : U64
  power : I32
  normal : NormalDigits digits power

namespace Wide

def value (x : Wide) : ℝ := realValue x.digits * 2^x.power.val

def term (x : Wide) (n : U32) : Rate := ⟨x.digits, x.power, n⟩

variable (r : Stage → Wide) (dt : Sample)

def values (s : Stage) := (r s).value

/-- Iteration order, weights and divisor come from the captured
schedule shared by serial and pooled steps. -/
def read (buf : Scratch) : Result U64 := do
  match Stage.ORDER.val with
  | [i, j, k] =>
    let a ← Stage.weight i
    let b ← Stage.weight j
    let c ← Stage.weight k
    let d ← Stage.DIVISOR
    ExactSumCapture.Stage.report ((r i).term a) ((r j).term b) ((r k).term c) dt.bits d buf
  | _ => Result.fail .panic

def sign := ExactSumCapture.Stage.productSign ((r .First).term 1#u32) ((r .Second).term 1#u32)
  ((r .Third).term 4#u32) dt.bits

/-- The signed result depends only on the stored stage inputs and
time step. Each input already contains its cell volume factor. -/
theorem report :
    ∃ word, Correct (integrate dt.value (values r)) (sign r dt) word ∧
      ∀ buf, read r dt buf = ok word := by
  obtain ⟨word, correct, runs⟩ := all_orders ((r .First).term 1#u32)
    ((r .Second).term 1#u32) ((r .Third).term 4#u32) dt.bits 6#u32
    (r .First).normal (r .Second).normal (r .Third).normal dt.finite (by decide)
  refine ⟨word, ?_, ?_⟩
  · have total : ExactSumCapture.Stage.scaled ((r .First).term 1#u32)
        ((r .Second).term 1#u32) ((r .Third).term 4#u32) dt.bits 6#u32 =
        integrate dt.value (values r) := by
      change (((1 : ℕ) : ℝ) * (r .First).value + ((1 : ℕ) : ℝ) * (r .Second).value +
        ((4 : ℕ) : ℝ) * (r .Third).value) * dt.value / ((6 : ℕ) : ℝ) = _
      simp only [integrate, values, Nat.cast_one, Nat.cast_ofNat, one_mul]
      rw [mul_comm _ dt.value]
    rw [total] at correct
    exact correct
  · obtain ⟨order, a, b, c, d⟩ := schedule
    simp! only [read, order, a, b, c, d, bind_tc_ok]
    exact runs _ _ _ (List.Perm.refl _)

theorem observed {buf : Scratch} {word : U64} (run : read r dt buf = ok word) :
    Correct (integrate dt.value (values r)) (sign r dt) word := by
  obtain ⟨out, correct, runs⟩ := report r dt
  rwa [Result.ok.inj (run.symm.trans (runs buf))]

/-- A finite dissipation report cannot be negative if neither time
nor any stage loss is negative. Signed zero is allowed. -/
theorem nonnegative (time : 0 ≤ dt.value) (loss : ∀ s, 0 ≤ (r s).value)
    {buf : Scratch} {y : Sample} (run : read r dt buf = ok y.bits) :
    0 ≤ y.value := by
  have close := ((observed r dt run).nearest y.finite 0#u64 (by decide)).minimal
  have zero : realValue 0#u64 = 0 := by
    rw [ExactRoundCapture.value_eq, show Navier.SourceProofs.Word.magnitude 0#u64 = 0 by decide]
    simp [ExactRoundCapture.signedBy]
  rw [zero, sub_zero, abs_of_nonneg (integrate_nonneg time (values r) loss)] at close
  unfold Sample.value
  linarith only [(le_abs_self _).trans close]

end Wide
end Weighted

/-- info: 'Navier.RK3Capture.Weighted.Wide.report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Weighted.Wide.report

/-- info: 'Navier.RK3Capture.Weighted.Wide.nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Weighted.Wide.nonnegative

end
end Navier.RK3Capture
