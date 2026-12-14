import Navier.Stokes3PiPilot.Bracket
import Navier.Stokes3PiPilot.SincEnclosure

open Aeneas Aeneas.Std Result NavierStokes3PiPilot
open Navier.FreeSurface.PhaseSource (arrayWord)

namespace Navier.Stokes3PiPilot

set_option autoImplicit false

open cartesian.stokes3.certificate.observation.row
open cartesian.stokes3.stress.patch (TurnSpan3)

theorem pi_words_enclose : 0 < (arrayWord piWords 0).val ∧ Q48Contains piWords Real.pi := by
  have lo : (arrayWord piWords 0).val = 884279719003555 := by decide
  have hi : (arrayWord piWords 1).val = 884279719003556 := by decide
  rw [Q48Contains, lo, hi]
  have h := pi_q48_bracket
  norm_num at h ⊢
  exact h

theorem pi_fixed_produces_bracket :
    ∃ pi : Array Std.I128 2#usize,
      pi_fixed = ok (.Ok pi) ∧ 0 < (arrayWord pi 0).val ∧ Q48Contains pi Real.pi :=
  ⟨piWords, pi_fixed_exact, pi_words_enclose⟩

/-- A successful emitted sinc call fed by the emitted pi producer encloses
sinc at the signed frequency and rational span. -/
theorem sinc_after_pi_fixed_encloses (n : Std.I64) (span : TurnSpan3)
    (out : Array Std.I64 2#usize)
    (pPositive : 0 < span.numerator.val) (qPositive : 0 < span.denominator.val)
    (success : (do
      let pi ← pi_fixed
      match pi with
      | .Ok words => sinc_fixed n span words
      | .Err refusal => ok (.Err refusal)) = ok (.Ok out)) :
    SincContains out
      (Real.sinc (Real.pi * (n.val : ℝ) * (span.numerator.val : ℝ) / (span.denominator.val : ℝ))) := by
  rw [pi_fixed_exact] at success
  simp only [bind_tc_ok] at success
  exact sinc_fixed_successful_encloses n span piWords out pPositive qPositive
    pi_words_enclose.1 pi_words_enclose.2 success

/-- info: 'Navier.Stokes3PiPilot.pi_words_enclose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pi_words_enclose

/-- info: 'Navier.Stokes3PiPilot.pi_fixed_produces_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pi_fixed_produces_bracket

/-- info: 'Navier.Stokes3PiPilot.sinc_after_pi_fixed_encloses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sinc_after_pi_fixed_encloses

end Navier.Stokes3PiPilot
