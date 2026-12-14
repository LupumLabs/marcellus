import Navier.Stokes3FrameInitCapture.PhaseWord

/-! Observable word controls include the full signed and unsigned boundaries. -/

open Aeneas Aeneas.Std Result Error
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.observation

namespace Navier.Stokes3FrameInitCapture.PhaseWordRegressions

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

open PhaseWord

private theorem call_from_floor (k : I128) (n d out : U64) (positive : 0 < d.val)
    (meaning : ⌊(2 ^ 64 : ℚ) * Int.fract (target k n d)⌋ = (out.val : Int)) :
    row.word k n d = ok out := by
  obtain ⟨actual, called, value⟩ := word_returns k n d positive
  have same : actual = out := UScalar.eq_of_val_eq (by exact_mod_cast value.trans meaning)
  simpa only [same] using called

theorem negative_third :
    row.word (-1)#i128 1#u64 3#u64 = ok 12297829382473034410#u64 := by
  apply call_from_floor _ _ _ _ (by decide)
  norm_num [target, Int.fract]

theorem negative_third_one_sided :
    row.word (-1)#i128 1#u64 3#u64 = ok 12297829382473034410#u64 ∧
      0 < target (-1)#i128 1#u64 3#u64 - (-1 : Int) - represented 12297829382473034410#u64 ∧
      target (-1)#i128 1#u64 3#u64 - (-1 : Int) - represented 12297829382473034410#u64 <
        1 / (2 ^ 64 : ℚ) := by
  refine ⟨negative_third, ?_, ?_⟩ <;> norm_num [target, represented]

theorem noncanonical_numerator :
    row.word 1#i128 5#u64 3#u64 = ok 12297829382473034410#u64 := by
  apply call_from_floor _ _ _ _ (by decide)
  norm_num [target, Int.fract]

theorem zero_numerator (k : I128) (d : U64) (positive : 0 < d.val) :
    row.word k 0#u64 d = ok 0#u64 := by
  apply call_from_floor _ _ _ _ positive
  simp [target]

theorem unit_denominator :
    row.word (-170141183460469231731687303715884105728)#i128 18446744073709551615#u64 1#u64 =
      ok 0#u64 := by
  apply call_from_floor _ _ _ _ (by decide)
  norm_num [target, Int.fract]

theorem signed_min_noncanonical :
    row.word (-170141183460469231731687303715884105728)#i128 18446744073709551615#u64
      18446744073709551614#u64 = ok 18446744073709551613#u64 := by
  apply call_from_floor _ _ _ _ (by decide)
  norm_num [target, Int.fract]

theorem signed_max_noncanonical :
    row.word 170141183460469231731687303715884105727#i128 18446744073709551615#u64
      18446744073709551614#u64 = ok 1#u64 := by
  apply call_from_floor _ _ _ _ (by decide)
  norm_num [target, Int.fract]

theorem maximal_denominator_shift :
    row.word 18446744073709551614#i128 1#u64 18446744073709551615#u64 =
      ok 18446744073709551614#u64 := by
  apply call_from_floor _ _ _ _ (by decide)
  norm_num [target, Int.fract]

theorem maximal_unsigned_product :
    row.word 18446744073709551614#i128 18446744073709551615#u64 18446744073709551615#u64 =
      ok 0#u64 := by
  apply call_from_floor _ _ _ _ (by decide)
  norm_num [target, Int.fract]

theorem unreduced_product_exceeds_u128 :
    (2 ^ 128 : Int) < (170141183460469231731687303715884105727 : Int) *
      18446744073709551615 ∧
      row.word 170141183460469231731687303715884105727#i128 18446744073709551615#u64
        18446744073709551614#u64 = ok 1#u64 := by
  exact ⟨by norm_num, signed_max_noncanonical⟩

theorem zero_denominator (k : I128) (n : U64) :
    row.word k n 0#u64 = fail divisionByZero := by
  norm_num [row.word, lift, core.num.I128.rem_euclid]

end Navier.Stokes3FrameInitCapture.PhaseWordRegressions

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseWordRegressions.negative_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseWordRegressions.negative_third

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseWordRegressions.negative_third_one_sided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseWordRegressions.negative_third_one_sided

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseWordRegressions.noncanonical_numerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseWordRegressions.noncanonical_numerator

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseWordRegressions.zero_numerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseWordRegressions.zero_numerator

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseWordRegressions.unit_denominator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseWordRegressions.unit_denominator

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseWordRegressions.signed_min_noncanonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseWordRegressions.signed_min_noncanonical

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseWordRegressions.signed_max_noncanonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseWordRegressions.signed_max_noncanonical

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseWordRegressions.maximal_denominator_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseWordRegressions.maximal_denominator_shift

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseWordRegressions.maximal_unsigned_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseWordRegressions.maximal_unsigned_product

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseWordRegressions.unreduced_product_exceeds_u128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseWordRegressions.unreduced_product_exceeds_u128

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseWordRegressions.zero_denominator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseWordRegressions.zero_denominator
