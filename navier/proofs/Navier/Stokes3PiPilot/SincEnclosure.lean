import Navier.Stokes3PiPilot.SincQuotient
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

open Aeneas Aeneas.Std Result NavierStokes3PiPilot
open Navier.FreeSurface.PhaseSource (arrayWord)

namespace Navier.Stokes3PiPilot

set_option autoImplicit false

open cartesian.stokes3.certificate.observation.row
open cartesian.stokes3.stress.patch (TurnSpan3)

private theorem signed_sinc (n : ℤ) (p q : ℕ) :
    Real.sinc (Real.pi * (n : ℝ) * (p : ℝ) / (q : ℝ)) =
      Real.sinc (Real.pi * (n.natAbs : ℝ) * (p : ℝ) / (q : ℝ)) := by
  rcases Int.natAbs_eq n with positive | negative
  · have cast : (n : ℝ) = (n.natAbs : ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) positive
    rw [cast]
  · have cast : (n : ℝ) = -(n.natAbs : ℝ) := by
      simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun z : ℤ => (z : ℝ)) negative
    rw [cast, mul_neg, neg_mul, neg_div, Real.sinc_neg]

private theorem exact_angle (n p q : ℕ) :
    2 * Real.pi * ((↑(n * p) : ℝ) / (↑(2 * q) : ℝ)) =
      Real.pi * (n : ℝ) * (p : ℝ) / (q : ℝ) := by
  push_cast
  ring

private theorem sinc_integer (m q : ℕ) (positiveM : 0 < m) (positiveQ : 0 < q)
    (divisible : m % q = 0) :
    Real.sinc (Real.pi * (m : ℝ) / (q : ℝ)) = 0 := by
  have mPositive : 0 < (m : ℝ) := by exact_mod_cast positiveM
  have qPositive : 0 < (q : ℝ) := by exact_mod_cast positiveQ
  have anglePositive : 0 < Real.pi * (m : ℝ) / (q : ℝ) :=
    div_pos (mul_pos Real.pi_pos mPositive) qPositive
  have multiple : q * (m / q) = m := by
    simpa only [divisible, Nat.zero_add] using Nat.mod_add_div m q
  have turns : (m : ℝ) / (q : ℝ) = (↑(m / q) : ℝ) := by
    apply (div_eq_iff qPositive.ne').2
    rw [mul_comm]
    exact_mod_cast multiple.symm
  have zero : Real.sin (Real.pi * (m : ℝ) / (q : ℝ)) = 0 := by
    rw [mul_div_assoc, turns, mul_comm]
    exact Real.sin_nat_mul_pi (m / q)
  rw [Real.sinc_of_ne_zero anglePositive.ne', zero, zero_div]

private theorem i64_magnitude_positive (n : Std.I64) (nonzero : n ≠ 0#i64) :
    0 < n.val.natAbs := by
  apply Nat.pos_of_ne_zero
  rw [Int.natAbs_ne_zero]
  intro value
  apply nonzero
  apply IScalar.eq_of_val_eq
  exact value.trans (by decide)

/-- The two returned Q48 words enclose sinc at the signed frequency and the
admitted rational span. The theorem holds for the full i64 input range. -/
theorem sinc_fixed_successful_encloses (n : Std.I64) (span : TurnSpan3)
    (pi : Array Std.I128 2#usize) (out : Array Std.I64 2#usize)
    (pPositive : 0 < span.numerator.val) (qPositive : 0 < span.denominator.val)
    (piPositive : 0 < (arrayWord pi 0).val) (piBracket : Q48Contains pi Real.pi)
    (success : sinc_fixed n span pi = ok (.Ok out)) :
    SincContains out
      (Real.sinc (Real.pi * (n.val : ℝ) * (span.numerator.val : ℝ) / (span.denominator.val : ℝ))) := by
  by_cases zero : n = 0#i64
  · subst n
    rw [sinc_zero] at success
    have same := core.result.Result.Ok.inj (Result.ok.inj success)
    rw [← same]
    have zeroValue : (0#i64).val = 0 := by decide
    have oneValue : (281474976710656#i64).val = (281474976710656 : ℤ) := by decide
    change ((281474976710656#i64).val : ℝ) / 281474976710656 ≤
        Real.sinc (Real.pi * ((0#i64).val : ℝ) * (span.numerator.val : ℝ) / (span.denominator.val : ℝ)) ∧
      Real.sinc (Real.pi * ((0#i64).val : ℝ) * (span.numerator.val : ℝ) / (span.denominator.val : ℝ)) ≤
        ((281474976710656#i64).val : ℝ) / 281474976710656
    norm_num [zeroValue, oneValue]
  rw [signed_sinc]
  have magnitudePositive := i64_magnitude_positive n zero
  by_cases multiple : (n.val.natAbs * span.numerator.val) % span.denominator.val = 0
  · rw [sinc_integer_span_zero n span pi zero qPositive multiple] at success
    have same := core.result.Result.Ok.inj (Result.ok.inj success)
    rw [← same]
    have value : Real.sinc
        (Real.pi * (n.val.natAbs : ℝ) * (span.numerator.val : ℝ) / (span.denominator.val : ℝ)) = 0 := by
      have vanish := sinc_integer _ _ (Nat.mul_pos magnitudePositive pPositive) qPositive multiple
      push_cast at vanish
      simpa only [mul_assoc] using vanish
    rw [value]
    have zeroValue : (0#i64).val = 0 := by decide
    change ((0#i64).val : ℝ) / 281474976710656 ≤ 0 ∧
      0 ≤ ((0#i64).val : ℝ) / 281474976710656
    norm_num [zeroValue]
  · obtain ⟨size, word, phase, sizeValue, _, _, tail, _, sine⟩ :=
      sinc_fixed_phase_encloses n span pi zero qPositive multiple
    rw [tail] at success
    rw [exact_angle] at sine
    let p := core.convert.num.FromU64U32.from span.numerator
    let q := core.convert.num.FromU64U32.from span.denominator
    let angle := Real.pi * (n.val.natAbs : ℝ) * (span.numerator.val : ℝ) / (span.denominator.val : ℝ)
    have pValue : p.val = span.numerator.val := core.convert.num.FromU64U32.from_val_eq _
    have qValue : q.val = span.denominator.val := core.convert.num.FromU64U32.from_val_eq _
    have sizePositive : 0 < size.val := by rw [sizeValue]; exact_mod_cast magnitudePositive
    have anglePositive : 0 < angle := by
      have sizeReal : 0 < (n.val.natAbs : ℝ) := by exact_mod_cast magnitudePositive
      have pReal : 0 < (span.numerator.val : ℝ) := by exact_mod_cast pPositive
      have qReal : 0 < (span.denominator.val : ℝ) := by exact_mod_cast qPositive
      exact div_pos (mul_pos (mul_pos Real.pi_pos sizeReal) pReal) qReal
    have quotient : Real.sin angle * (q.val : ℝ) /
        (Real.pi * (size.val : ℝ) * (p.val : ℝ)) = Real.sinc angle := by
      rw [Real.sinc_of_ne_zero anglePositive.ne', pValue, qValue, sizeValue, Int.cast_natCast]
      rw [show angle = Real.pi * (n.val.natAbs : ℝ) * (span.numerator.val : ℝ) /
        (span.denominator.val : ℝ) by rfl, div_div_eq_mul_div]
    have range : |Real.sin angle * (q.val : ℝ) /
        (Real.pi * (size.val : ℝ) * (p.val : ℝ))| ≤ 1 := by
      rw [quotient]
      exact Real.abs_sinc_le_one angle
    have enclosed := sinc_tail_encloses size p q pi phase (Real.sin angle) out sizePositive
      (pValue ▸ pPositive) (qValue ▸ qPositive) piPositive piBracket sine range success
    rwa [quotient] at enclosed

/-- info: 'Navier.Stokes3PiPilot.sinc_fixed_successful_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sinc_fixed_successful_encloses

end Navier.Stokes3PiPilot
