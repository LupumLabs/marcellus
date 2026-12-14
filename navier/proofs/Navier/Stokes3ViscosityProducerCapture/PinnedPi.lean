import Navier.Stokes3ViscosityProducerCapture.RationalOperations
import Mathlib.Analysis.Real.Pi.Bounds

/-! Actual pressure pi suppliers, exact fractions and strict real bounds. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate

namespace Navier.Stokes3ViscosityProducerCapture

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

namespace PinnedPi

def lowerValue : ℚ := 314159265358979323846 / 100000000000000000000
def upperValue : ℚ := 314159265358979323847 / 100000000000000000000

theorem lower_lt_pi : (lowerValue : ℝ) < Real.pi := by
  convert Real.pi_gt_d20 using 1
  norm_num [lowerValue]

theorem pi_lt_upper : Real.pi < (upperValue : ℝ) := by
  convert Real.pi_lt_d20 using 1
  norm_num [upperValue]

private theorem pinned_input_spec (n : I128) (d : U128) (positive : 0 < d.val) :
    pressure.pinned (n, d) ⦃ out => Valid out ∧
      rationalValue out = (n.val : ℚ) / (d.val : ℚ) ∧
      (0 ≤ n.val → out.negative = false) ⦄ := by
  obtain ⟨reply, call, out, same, valid, value, sign⟩ := spec_imp_exists (new_spec n d positive)
  rw [same] at call
  unfold pressure.pinned
  dsimp! only
  simp only [call, bind_tc_ok,
    NavierStokes3ViscosityProducerCapture.core.result.Result.unwrap_or_else, spec_ok]
  exact ⟨valid, value, sign⟩

end PinnedPi

/-- The actual source subtraction and pinned constructor supply the lower endpoint. -/
theorem pinned_pi_lower_spec : pressure.pinned_pi_lower ⦃ out =>
    Valid out ∧ out.negative = false ∧ rationalValue out = PinnedPi.lowerValue ∧
      0 < rationalValue out ∧ (rationalValue out : ℝ) < Real.pi ⦄ := by
  have subCall : (314159265358979323847#i128 - 1#i128) =
      ok 314159265358979323846#i128 := by rfl
  unfold pressure.pinned_pi_lower
  simp only [pressure.PI_UPPER]
  dsimp! only
  rw [subCall, bind_tc_ok]
  apply spec_mono (PinnedPi.pinned_input_spec 314159265358979323846#i128
    100000000000000000000#u128 (by decide))
  intro out meaning
  have value : rationalValue out = PinnedPi.lowerValue := meaning.2.1
  refine ⟨meaning.1, meaning.2.2 (by decide), value, ?_, ?_⟩
  · rw [value]
    norm_num [PinnedPi.lowerValue]
  · rw [value]
    exact PinnedPi.lower_lt_pi

theorem pinned_pi_upper_spec : pressure.pinned_pi_upper ⦃ out =>
    Valid out ∧ out.negative = false ∧ rationalValue out = PinnedPi.upperValue ∧
      0 < rationalValue out ∧ Real.pi < (rationalValue out : ℝ) ⦄ := by
  unfold pressure.pinned_pi_upper
  rw [pressure.PI_UPPER]
  apply spec_mono (PinnedPi.pinned_input_spec 314159265358979323847#i128
    100000000000000000000#u128 (by decide))
  intro out meaning
  have value : rationalValue out = PinnedPi.upperValue := meaning.2.1
  refine ⟨meaning.1, meaning.2.2 (by decide), value, ?_, ?_⟩
  · rw [value]
    norm_num [PinnedPi.upperValue]
  · rw [value]
    exact PinnedPi.pi_lt_upper

theorem pinned_pi_lower_returns : ∃ out, pressure.pinned_pi_lower = ok out ∧
    Valid out ∧ out.negative = false ∧ rationalValue out = PinnedPi.lowerValue ∧
      0 < rationalValue out ∧ (rationalValue out : ℝ) < Real.pi :=
  spec_imp_exists pinned_pi_lower_spec

theorem pinned_pi_upper_returns : ∃ out, pressure.pinned_pi_upper = ok out ∧
    Valid out ∧ out.negative = false ∧ rationalValue out = PinnedPi.upperValue ∧
      0 < rationalValue out ∧ Real.pi < (rationalValue out : ℝ) :=
  spec_imp_exists pinned_pi_upper_spec

/-- Two actual source returns retain the strict bracket and its one-unit decimal gap. -/
theorem pinned_pi_pair : ∃ lower upper,
    pressure.pinned_pi_lower = ok lower ∧ pressure.pinned_pi_upper = ok upper ∧
      rationalValue upper - rationalValue lower = 1 / (10 ^ 20 : ℚ) ∧
      (rationalValue lower : ℝ) < Real.pi ∧ Real.pi < (rationalValue upper : ℝ) := by
  obtain ⟨lower, lowerCall, _, _, lowerValue, _, lowerBound⟩ := pinned_pi_lower_returns
  obtain ⟨upper, upperCall, _, _, upperValue, _, upperBound⟩ := pinned_pi_upper_returns
  refine ⟨lower, upper, lowerCall, upperCall, ?_, lowerBound, upperBound⟩
  rw [lowerValue, upperValue]
  norm_num [PinnedPi.lowerValue, PinnedPi.upperValue]

/-- info: 'Navier.Stokes3ViscosityProducerCapture.PinnedPi.lower_lt_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PinnedPi.lower_lt_pi

/-- info: 'Navier.Stokes3ViscosityProducerCapture.PinnedPi.pi_lt_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PinnedPi.pi_lt_upper

/-- info: 'Navier.Stokes3ViscosityProducerCapture.pinned_pi_lower_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinned_pi_lower_spec

/-- info: 'Navier.Stokes3ViscosityProducerCapture.pinned_pi_upper_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinned_pi_upper_spec

/-- info: 'Navier.Stokes3ViscosityProducerCapture.pinned_pi_lower_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinned_pi_lower_returns

/-- info: 'Navier.Stokes3ViscosityProducerCapture.pinned_pi_upper_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinned_pi_upper_returns

/-- info: 'Navier.Stokes3ViscosityProducerCapture.pinned_pi_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinned_pi_pair

end Navier.Stokes3ViscosityProducerCapture
