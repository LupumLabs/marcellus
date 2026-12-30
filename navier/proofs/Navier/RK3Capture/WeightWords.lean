import Navier.RK3Capture.Quadrature
import Navier.ExactSumCapture.ScaledTotal

/-! The exact binary64 words of the three small integer stage weights. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std Result WP NavierRK3Capture rk3
open Navier.ExactSumCapture
open Navier.SourceProofs.Word (exponent)
open Navier.ExactRoundCapture (Correct errorBound)

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.ExactSumCapture.Report (Scratch productSign scaled SameScaled)

namespace Weighted

def one : U64 := 4607182418800017408#u64

def four : U64 := 4616189618054758400#u64

theorem one_finite : exponent one < 2047 := by decide

theorem one_value : realValue one = 1 := by
  have units : Navier.SourceProofs.Word.magnitude one = 2^1074 := by decide
  rw [Navier.ExactRoundCapture.value_eq, units, Navier.ExactRoundCapture.signedBy,
    if_neg (by decide), Navier.ExactRoundCapture.spacing, Nat.cast_zero, zero_sub,
    zpow_neg, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) 1074]
  exact mul_inv_cancel₀ (by positivity)

theorem four_value : realValue four = 4 := by
  have units : Navier.SourceProofs.Word.magnitude four = 4 * 2^1074 := by decide
  rw [Navier.ExactRoundCapture.value_eq, units, Navier.ExactRoundCapture.signedBy,
    if_neg (by decide), Navier.ExactRoundCapture.spacing, Nat.cast_zero, zero_sub,
    zpow_neg, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat,
    ← zpow_natCast (2 : ℝ) 1074, mul_assoc]
  exact (congrArg ((4 : ℝ) * ·) (mul_inv_cancel₀ (by positivity : (2 : ℝ)^(1074 : ℤ) ≠ 0))).trans
    (mul_one _)

def weight : Stage → U64
  | .First | .Second => one
  | .Third => four

theorem weight_spec (s : Stage) :
    exponent (weight s) < 2047 ∧
      ∃ n, Stage.weight s = ok n ∧ realValue (weight s) = (n.val : ℝ) := by
  obtain ⟨_, a, b, c, _⟩ := schedule
  cases s
  · exact ⟨one_finite, _, a, one_value.trans (by simp)⟩
  · exact ⟨one_finite, _, b, one_value.trans (by simp)⟩
  · exact ⟨by decide, _, c, four_value.trans (by simp)⟩

def numerator (rates : Stage → ℝ) : ℝ :=
  rates .First + rates .Second + 4 * rates .Third

def converted (run : Result Worker.Acc) (dt volume : U64) (scratch : Scratch) : Result U64 := do
  let d ← Stage.DIVISOR
  scaled run dt volume d scratch

/-- One final word across two schedules for the same integrated work. -/
def Reports (left right : Result Worker.Acc) (dt volume : U64) (rates : Stage → ℝ) : Prop :=
  ∃ word, Correct (realValue volume * integrate (realValue dt) rates)
      (productSign (numerator rates) dt volume) word ∧
    ∀ scratch, converted left dt volume scratch = ok word ∧
      converted right dt volume scratch = ok word

theorem reports {left right : Result Worker.Acc} {dt volume : U64} {rates : Stage → ℝ}
    (h : SameScaled left right dt volume 6#u32 (numerator rates)) :
    Reports left right dt volume rates := by
  obtain ⟨word, correct, runs⟩ := h
  refine ⟨word, ?_, ?_⟩
  · rw [show realValue volume * integrate (realValue dt) rates =
        numerator rates * realValue dt * realValue volume / (↑(6#u32).val : ℝ) by
      simp only [integrate, numerator, show (6#u32).val = 6 by rfl, Nat.cast_ofNat]
      ring]
    exact correct
  · simp only [converted, schedule.2.2.2.2, bind_tc_ok]
    exact runs

end Weighted

/-- info: 'Navier.RK3Capture.Weighted.weight_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Weighted.weight_spec

/-- info: 'Navier.RK3Capture.Weighted.reports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Weighted.reports

end
end Navier.RK3Capture
