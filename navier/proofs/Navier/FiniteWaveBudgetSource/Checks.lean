import Navier.FiniteWaveBudgetSource.Soundness

namespace Navier.FiniteWaveBudgetSource

open Aeneas.Std Aeneas.Std.Result NavierFiniteWaveBudgetSource

/-- Principal finite wave budget with `a` rounded upward to `10072 / 10^12`. -/
def principal (sigma : U64) : FiniteWaveOperands where
  c := 110000000000#u64
  sigma := sigma
  mu := 60000000#u64
  t := 301000000#u64
  return_bound := 11700000000#u64
  response_norm := 916000000000#u64
  full_defect := 60567200#u64
  mean_error := 10072#u64

theorem principal_mean_error_outward (sigma : U64) :
    (1007195 / 100000000000000 : ℝ) ≤ decode (principal sigma).mean_error := by
  change (1007195 / 100000000000000 : ℝ) ≤ 10072 / 1000000000000
  norm_num

theorem principal_zero_accepted : check_finite_wave (principal 0#u64) = .ok .Accepted := by
  unfold check_finite_wave cross_products principal FINITE_WAVE_SCALE
  rfl

theorem principal_shift_accepted : check_finite_wave (principal 10000000#u64) = .ok .Accepted := by
  unfold check_finite_wave cross_products principal FINITE_WAVE_SCALE
  rfl

-- Guard the transitive axiom census for the source and its concrete calls.
/-- info: 'Navier.FiniteWaveBudgetSource.check_finite_wave_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_finite_wave_sound

/-- info: 'Navier.FiniteWaveBudgetSource.principal_mean_error_outward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms principal_mean_error_outward

/-- info: 'Navier.FiniteWaveBudgetSource.principal_zero_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms principal_zero_accepted

/-- info: 'Navier.FiniteWaveBudgetSource.principal_shift_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms principal_shift_accepted

end Navier.FiniteWaveBudgetSource
