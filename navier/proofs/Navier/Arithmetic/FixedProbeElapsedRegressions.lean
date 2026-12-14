import Navier.Arithmetic.FixedProbeElapsed

/-! Exact cut, subnormal, cross-limb and overflow cases for native elapsed encoding. -/

open Aeneas Aeneas.Std Result NavierArithmeticSource
open Navier.SourceProofs.Arithmetic Navier.SourceProofs.Arithmetic.UpperBound
open Navier.SourceProofs.Arithmetic.FixedProbeElapsed
open hybrid.reference_episode.fixed_probe.check
open Navier.SourceProofs.Handoff.Rounding

namespace Navier.SourceProofs.Arithmetic.FixedProbeElapsed.Regressions

set_option exponentiation.threshold 8192

theorem zero (elapsed : reference.Register 34#usize) (empty : denote elapsed = 0) :
    elapsed_upper elapsed = ok (.Ok ⟨0#u64⟩) := by
  apply elapsed_upper_exact_word elapsed 0#u64 (by unfold FiniteWord; decide)
  norm_num [Word.magnitude, Word.exponent, Word.fraction]
  exact empty

theorem first_subnormal (elapsed : reference.Register 34#usize) (one : denote elapsed = 1) :
    elapsed_upper elapsed = ok (.Ok ⟨1#u64⟩) := by
  apply elapsed_upper_exact_word elapsed 1#u64 (by unfold FiniteWord; decide)
  norm_num [Word.magnitude, Word.exponent, Word.fraction]
  exact one

theorem smallest_normal (elapsed : reference.Register 34#usize)
    (exact_value : denote elapsed = 2 ^ 52) :
    elapsed_upper elapsed = ok (.Ok ⟨0x0010000000000000#u64⟩) := by
  apply elapsed_upper_exact_word elapsed _ (by unfold FiniteWord; decide)
  norm_num [Word.magnitude, Word.exponent, Word.fraction]
  exact exact_value

theorem second_source_limb (elapsed : reference.Register 34#usize)
    (exact_value : denote elapsed = 2 ^ 64) :
    elapsed_upper elapsed = ok (.Ok ⟨0x00d0000000000000#u64⟩) := by
  apply elapsed_upper_exact_word elapsed _ (by unfold FiniteWord; decide)
  norm_num [Word.magnitude, Word.exponent, Word.fraction]
  exact exact_value

theorem greatest_finite (elapsed : reference.Register 34#usize)
    (exact_value : denote elapsed = Word.magnitude reference.observation.upper.MAX_FINITE_BITS) :
    elapsed_upper elapsed = ok (.Ok ⟨reference.observation.upper.MAX_FINITE_BITS⟩) := by
  apply elapsed_upper_exact_word elapsed _ _ exact_value
  unfold FiniteWord reference.observation.upper.MAX_FINITE_BITS
  decide

theorem one_time_unit_above_maximum (elapsed : reference.Register 34#usize)
    (exact_value : denote elapsed = Word.magnitude reference.observation.upper.MAX_FINITE_BITS + 1) :
    elapsed_upper elapsed = ok (.Err (.Arithmetic .ElapsedTime)) := by
  apply (elapsed_upper_overflow_iff elapsed).mpr
  omega

end Navier.SourceProofs.Arithmetic.FixedProbeElapsed.Regressions

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeElapsed.Regressions.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeElapsed.Regressions.zero

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeElapsed.Regressions.first_subnormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeElapsed.Regressions.first_subnormal

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeElapsed.Regressions.smallest_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeElapsed.Regressions.smallest_normal

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeElapsed.Regressions.second_source_limb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeElapsed.Regressions.second_source_limb

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeElapsed.Regressions.greatest_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeElapsed.Regressions.greatest_finite

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeElapsed.Regressions.one_time_unit_above_maximum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeElapsed.Regressions.one_time_unit_above_maximum
