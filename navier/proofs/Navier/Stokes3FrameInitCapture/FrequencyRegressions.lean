import Navier.Stokes3FrameInitCapture.Frequency

/-! Kernel-checked integer source controls, including refused and invalid raw inputs. -/

open Aeneas Aeneas.Std Result WP
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.observation
open Navier.Stokes3FrameInitCapture.Frequency

namespace Navier.Stokes3FrameInitCapture.FrequencyRegressions

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private theorem divide_control (a b q : I128) (bPositive : 0 < b.val)
    (value : q.val = Int.tdiv a.val b.val) : a / b = ok q := by
  obtain ⟨out, called, meaning⟩ := spec_imp_exists
    (I128.div_spec (x := a) (y := b) bPositive.ne' (by omega))
  have same : out = q := IScalar.eq_of_val_eq (meaning.trans value.symm)
  simpa only [same] using called

private theorem lcm_control (a b g q : I128) (result : Option I128)
    (aNonnegative : 0 ≤ a.val) (bNonnegative : 0 ≤ b.val)
    (gValue : g.val = (Int.gcd a.val b.val : Int)) (gPositive : 0 < g.val)
    (qValue : q.val = Int.tdiv a.val g.val) (product : I128.checked_mul q b = result) :
    row.least_common_multiple a b = ok result := by
  obtain ⟨out, called, meaning⟩ := spec_imp_exists
    (Euclid.loop_spec a b aNonnegative bNonnegative)
  have same : out = g := IScalar.eq_of_val_eq (meaning.2.trans gValue.symm)
  rw [same] at called
  unfold row.least_common_multiple
  rw [called, bind_tc_ok, divide_control a g q gPositive qValue, bind_tc_ok, product]

private theorem lcm_one_two : row.least_common_multiple 1#i128 2#i128 = ok (some 2#i128) := by
  apply lcm_control (g := 1#i128) (q := 1#i128) <;> decide

private theorem lcm_two_three : row.least_common_multiple 2#i128 3#i128 = ok (some 6#i128) := by
  apply lcm_control (g := 1#i128) (q := 2#i128) <;> decide

private theorem lcm_six_five : row.least_common_multiple 6#i128 5#i128 = ok (some 30#i128) := by
  apply lcm_control (g := 1#i128) (q := 6#i128) <;> decide

private def stored (n d : I128) : Length := ⟨n, d⟩
private def three (a b c : Length) : Lengths := Array.make 3#usize [a, b, c]
private def physical : Lengths := three (stored 2#i128 1#i128) (stored 3#i128 1#i128) (stored 5#i128 1#i128)

private def iterator (lengths : Lengths) (k : Nat) (bound : k ≤ 3) : Iterator :=
  ⟨lengths, k, by rw [show (3#usize).val = 3 from rfl]; exact bound⟩

private theorem period_three (lengths : Lengths) (p q r : I128)
    (first : row.least_common_multiple 1#i128 (coordinate lengths 0).n = ok (some p))
    (second : row.least_common_multiple p (coordinate lengths 1).n = ok (some q))
    (third : row.least_common_multiple q (coordinate lengths 2).n = ok (some r)) :
    row.common_period lengths = ok (.Ok r) := by
  have step0 : row.common_period_loop.body (iterator lengths 0 (by decide)) 1#i128 =
      ok (.cont (iterator lengths 1 (by decide), p)) := by
    have body := Internal.period_body_next lengths 0
      (iterator lengths 0 (by decide)).bounded (by decide) 1#i128
    have actual : row.least_common_multiple 1#i128
        (coordinate lengths ⟨0, by decide⟩).n = ok (some p) := first
    rw [actual, bind_tc_ok] at body
    exact body
  have step1 : row.common_period_loop.body (iterator lengths 1 (by decide)) p =
      ok (.cont (iterator lengths 2 (by decide), q)) := by
    have body := Internal.period_body_next lengths 1
      (iterator lengths 1 (by decide)).bounded (by decide) p
    have actual : row.least_common_multiple p
        (coordinate lengths ⟨1, by decide⟩).n = ok (some q) := second
    rw [actual, bind_tc_ok] at body
    exact body
  have step2 : row.common_period_loop.body (iterator lengths 2 (by decide)) q =
      ok (.cont (iterator lengths 3 (by decide), r)) := by
    have body := Internal.period_body_next lengths 2
      (iterator lengths 2 (by decide)).bounded (by decide) q
    have actual : row.least_common_multiple q
        (coordinate lengths ⟨2, by decide⟩).n = ok (some r) := third
    rw [actual, bind_tc_ok] at body
    exact body
  have step3 : row.common_period_loop.body (iterator lengths 3 (by decide)) r =
      ok (.done (.Ok r)) := by
    exact Internal.period_body_exhausted lengths 3 _ (by decide) r
  unfold row.common_period
  rw [Collections.into_iter_returns, bind_tc_ok]
  unfold row.common_period_loop
  let body := fun (state : Iterator × I128) =>
    match state with | (iter, period) => row.common_period_loop.body iter period
  change loop body (iterator lengths 0 (by decide), 1#i128) = ok (.Ok r)
  have call0 : body (iterator lengths 0 (by decide), 1#i128) =
      ok (.cont (iterator lengths 1 (by decide), p)) := step0
  have call1 : body (iterator lengths 1 (by decide), p) =
      ok (.cont (iterator lengths 2 (by decide), q)) := step1
  have call2 : body (iterator lengths 2 (by decide), q) =
      ok (.cont (iterator lengths 3 (by decide), r)) := step2
  have call3 : body (iterator lengths 3 (by decide), r) = ok (.done (.Ok r)) := step3
  rw [loop, call0]
  change loop body (iterator lengths 1 (by decide), p) = ok (.Ok r)
  rw [loop, call1]
  change loop body (iterator lengths 2 (by decide), q) = ok (.Ok r)
  rw [loop, call2]
  change loop body (iterator lengths 3 (by decide), r) = ok (.Ok r)
  rw [loop, call3]

theorem physical_common_period : row.common_period physical = ok (.Ok 30#i128) := by
  apply period_three physical 2#i128 6#i128 30#i128
  · exact lcm_one_two
  · exact lcm_two_three
  · exact lcm_six_five

private theorem factor_control (length : Length) (period quotient wide : I128) (out : I64)
    (numeratorPositive : 0 < length.n.val) (quotientValue : quotient.val = Int.tdiv period.val length.n.val)
    (product : I128.checked_mul quotient length.d = some wide)
    (cast : IScalar.tryMkOpt .I64 wide.val = some out) :
    row.frequency_factor length period = ok (.Ok out) := by
  unfold row.frequency_factor
  simp only [cartesian.stokes3.stress.patch.initial_pressure.rational.ExactRational3.numerator,
    cartesian.stokes3.stress.patch.initial_pressure.rational.ExactRational3.denominator, bind_tc_ok]
  rw [divide_control period length.n quotient numeratorPositive quotientValue, bind_tc_ok]
  simp only [lift, product, bind_tc_ok, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from,
    cast, core.result.Result.map_err]

private theorem read_coordinate {T : Type} (array : Array T 3#usize) (i : Usize) (j : Fin 3)
    (same : i.val = j.val) : Array.index_usize array i = ok (coordinate array j) := by
  have inside : i.val < array.length := by
    change i.val < array.val.length
    rw [array.length_eq, show (3#usize).val = 3 from rfl, same]
    exact j.isLt
  obtain ⟨out, called, value⟩ := spec_imp_exists (Array.index_usize_spec array i inside)
  refine called.trans (congrArg ok ?_)
  unfold coordinate
  rw [value]
  congr

private theorem factors_control (lengths : Lengths) (period : I128) (a b c : I64)
    (first : row.frequency_factor (coordinate lengths 0) period = ok (.Ok a))
    (second : row.frequency_factor (coordinate lengths 1) period = ok (.Ok b))
    (third : row.frequency_factor (coordinate lengths 2) period = ok (.Ok c)) :
    row.frequency_factors lengths period = ok (.Ok (Array.make 3#usize [a, b, c])) := by
  unfold row.frequency_factors
  simp only [read_coordinate lengths 0#usize 0 rfl, read_coordinate lengths 1#usize 1 rfl,
    read_coordinate lengths 2#usize 2 rfl, first, second, third, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch]

private theorem scale_control (lengths : Lengths) (p : I128) (scales : Array I64 3#usize) (period : I64)
    (common : row.common_period lengths = ok (.Ok p))
    (factors : row.frequency_factors lengths p = ok (.Ok scales))
    (cast : IScalar.tryMkOpt .I64 p.val = some period) :
    row.frequency_scale lengths = ok (.Ok (scales, period)) := by
  unfold row.frequency_scale
  simp only [common, factors, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from, cast, core.result.Result.map_err]

theorem physical_frequency :
    row.frequency_scale physical = ok (.Ok (Array.make 3#usize [15#i64, 10#i64, 6#i64], 30#i64)) ∧
      CommonScale physical (Array.make 3#usize [15#i64, 10#i64, 6#i64]) 30#i64 := by
  have first : row.frequency_factor (coordinate physical 0) 30#i128 = ok (.Ok 15#i64) := by
    apply factor_control (quotient := 15#i128) (wide := 15#i128) <;> decide
  have second : row.frequency_factor (coordinate physical 1) 30#i128 = ok (.Ok 10#i64) := by
    apply factor_control (quotient := 10#i128) (wide := 10#i128) <;> decide
  have third : row.frequency_factor (coordinate physical 2) 30#i128 = ok (.Ok 6#i64) := by
    apply factor_control (quotient := 6#i128) (wide := 6#i128) <;> decide
  have factors := factors_control physical 30#i128 _ _ _ first second third
  have called := scale_control physical 30#i128 _ 30#i64 physical_common_period factors (by decide)
  refine ⟨called, frequency_scale_successful _ _ _ ?_ called⟩
  intro i
  fin_cases i <;> constructor <;> decide

private def unreduced : Lengths :=
  three (stored 4#i128 2#i128) (stored 6#i128 2#i128) (stored 10#i128 2#i128)

private theorem unreduced_period : row.common_period unreduced = ok (.Ok 60#i128) := by
  apply period_three unreduced 4#i128 12#i128 60#i128
  · apply lcm_control (g := 1#i128) (q := 1#i128) <;> decide
  · apply lcm_control (g := 2#i128) (q := 2#i128) <;> decide
  · apply lcm_control (g := 2#i128) (q := 6#i128) <;> decide

theorem positive_unreduced_frequency :
    row.frequency_scale unreduced = ok (.Ok (Array.make 3#usize [30#i64, 20#i64, 12#i64], 60#i64)) ∧
      CommonScale unreduced (Array.make 3#usize [30#i64, 20#i64, 12#i64]) 60#i64 := by
  have first : row.frequency_factor (coordinate unreduced 0) 60#i128 = ok (.Ok 30#i64) := by
    apply factor_control (quotient := 15#i128) (wide := 30#i128) <;> decide
  have second : row.frequency_factor (coordinate unreduced 1) 60#i128 = ok (.Ok 20#i64) := by
    apply factor_control (quotient := 10#i128) (wide := 20#i128) <;> decide
  have third : row.frequency_factor (coordinate unreduced 2) 60#i128 = ok (.Ok 12#i64) := by
    apply factor_control (quotient := 6#i128) (wide := 12#i128) <;> decide
  have factors := factors_control unreduced 60#i128 _ _ _ first second third
  have called := scale_control unreduced 60#i128 _ 60#i64 unreduced_period factors (by decide)
  refine ⟨called, frequency_scale_successful _ _ _ ?_ called⟩
  intro i
  fin_cases i <;> constructor <;> decide

private theorem period_two_refuses (lengths : Lengths) (p : I128)
    (first : row.least_common_multiple 1#i128 (coordinate lengths 0).n = ok (some p))
    (second : row.least_common_multiple p (coordinate lengths 1).n = ok none) :
    row.common_period lengths = ok (.Err cartesian.stokes3.certificate.CertificateRefusal.Capacity) := by
  have step0 : row.common_period_loop.body (iterator lengths 0 (by decide)) 1#i128 =
      ok (.cont (iterator lengths 1 (by decide), p)) := by
    have body := Internal.period_body_next lengths 0
      (iterator lengths 0 (by decide)).bounded (by decide) 1#i128
    have actual : row.least_common_multiple 1#i128 (coordinate lengths ⟨0, by decide⟩).n =
        ok (some p) := first
    rw [actual, bind_tc_ok] at body
    exact body
  have step1 : row.common_period_loop.body (iterator lengths 1 (by decide)) p =
      ok (.done (.Err cartesian.stokes3.certificate.CertificateRefusal.Capacity)) := by
    have body := Internal.period_body_next lengths 1
      (iterator lengths 1 (by decide)).bounded (by decide) p
    have actual : row.least_common_multiple p (coordinate lengths ⟨1, by decide⟩).n = ok none := second
    rw [actual, bind_tc_ok] at body
    exact body
  unfold row.common_period
  rw [Collections.into_iter_returns, bind_tc_ok]
  unfold row.common_period_loop
  let body := fun (state : Iterator × I128) =>
    match state with | (iter, period) => row.common_period_loop.body iter period
  change loop body (iterator lengths 0 (by decide), 1#i128) = _
  have call0 : body (iterator lengths 0 (by decide), 1#i128) =
      ok (.cont (iterator lengths 1 (by decide), p)) := step0
  have call1 : body (iterator lengths 1 (by decide), p) =
      ok (.done (.Err cartesian.stokes3.certificate.CertificateRefusal.Capacity)) := step1
  rw [loop, call0]
  change loop body (iterator lengths 1 (by decide), p) = _
  rw [loop, call1]

private theorem scale_common_error (lengths : Lengths)
    (called : row.common_period lengths = ok (.Err cartesian.stokes3.certificate.CertificateRefusal.Capacity)) :
    row.frequency_scale lengths = ok (.Err cartesian.stokes3.certificate.CertificateRefusal.Capacity) := by
  unfold row.frequency_scale
  rw [called, bind_tc_ok]
  rfl

private def large : I128 := 85070591730234615865843651857942052864#i128
private def lcmOverflow : Lengths :=
  three (stored large 1#i128) (stored 3#i128 1#i128) (stored 1#i128 1#i128)

theorem lcm_overflow_refuses :
    PositiveStored lcmOverflow ∧
      row.frequency_scale lcmOverflow = ok (.Err cartesian.stokes3.certificate.CertificateRefusal.Capacity) := by
  refine ⟨?_, scale_common_error _ ?_⟩
  · intro i
    fin_cases i <;> constructor <;> decide
  · apply period_two_refuses lcmOverflow large
    · apply lcm_control (g := 1#i128) (q := 1#i128) <;> decide
    · apply lcm_control (g := 1#i128) (q := large) <;> decide

private theorem factor_overflow_control (length : Length) (period quotient : I128)
    (numeratorPositive : 0 < length.n.val) (quotientValue : quotient.val = Int.tdiv period.val length.n.val)
    (product : I128.checked_mul quotient length.d = none) :
    row.frequency_factor length period = ok (.Err cartesian.stokes3.certificate.CertificateRefusal.Capacity) := by
  unfold row.frequency_factor
  simp only [cartesian.stokes3.stress.patch.initial_pressure.rational.ExactRational3.numerator,
    cartesian.stokes3.stress.patch.initial_pressure.rational.ExactRational3.denominator, bind_tc_ok]
  rw [divide_control period length.n quotient numeratorPositive quotientValue, bind_tc_ok]
  simp only [lift, product, bind_tc_ok, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch]
  rfl

private theorem factors_first_error (lengths : Lengths) (period : I128)
    (first : row.frequency_factor (coordinate lengths 0) period =
      ok (.Err cartesian.stokes3.certificate.CertificateRefusal.Capacity)) :
    row.frequency_factors lengths period = ok (.Err cartesian.stokes3.certificate.CertificateRefusal.Capacity) := by
  unfold row.frequency_factors
  rw [read_coordinate lengths 0#usize 0 rfl, bind_tc_ok, first, bind_tc_ok]
  rfl

private theorem scale_factors_error (lengths : Lengths) (p : I128)
    (common : row.common_period lengths = ok (.Ok p))
    (factors : row.frequency_factors lengths p = ok (.Err cartesian.stokes3.certificate.CertificateRefusal.Capacity)) :
    row.frequency_scale lengths = ok (.Err cartesian.stokes3.certificate.CertificateRefusal.Capacity) := by
  unfold row.frequency_scale
  simp only [common, factors, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  rfl

private def factorOverflow : Lengths :=
  three (stored 1#i128 large) (stored 2#i128 1#i128) (stored 1#i128 1#i128)

theorem factor_overflow_refuses :
    PositiveStored factorOverflow ∧
      row.frequency_scale factorOverflow = ok (.Err cartesian.stokes3.certificate.CertificateRefusal.Capacity) := by
  have period : row.common_period factorOverflow = ok (.Ok 2#i128) := by
    apply period_three factorOverflow 1#i128 2#i128 2#i128
    · apply lcm_control (g := 1#i128) (q := 1#i128) <;> decide
    · exact lcm_one_two
    · apply lcm_control (g := 1#i128) (q := 2#i128) <;> decide
  refine ⟨?_, scale_factors_error _ _ period (factors_first_error _ _ ?_)⟩
  · intro i
    fin_cases i <;> constructor <;> decide
  · apply factor_overflow_control (quotient := 2#i128) <;> decide

private theorem scale_period_refuses (lengths : Lengths) (p : I128) (scales : Array I64 3#usize)
    (common : row.common_period lengths = ok (.Ok p))
    (factors : row.frequency_factors lengths p = ok (.Ok scales))
    (cast : IScalar.tryMkOpt .I64 p.val = none) :
    row.frequency_scale lengths = ok (.Err cartesian.stokes3.certificate.CertificateRefusal.Capacity) := by
  unfold row.frequency_scale
  simp only [common, factors, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from, cast, core.result.Result.map_err]
  rfl

private def tooWide : I128 := 9223372036854775808#i128
private def wideLengths : Lengths :=
  three (stored tooWide 1#i128) (stored tooWide 1#i128) (stored tooWide 1#i128)

theorem period_cast_after_three_factors :
    row.common_period wideLengths = ok (.Ok tooWide) ∧
      row.frequency_factors wideLengths tooWide = ok (.Ok (Array.make 3#usize [1#i64, 1#i64, 1#i64])) ∧
      row.frequency_scale wideLengths = ok (.Err cartesian.stokes3.certificate.CertificateRefusal.Capacity) := by
  have period : row.common_period wideLengths = ok (.Ok tooWide) := by
    apply period_three wideLengths tooWide tooWide tooWide
    · apply lcm_control (g := 1#i128) (q := 1#i128) <;> decide
    · apply lcm_control (g := tooWide) (q := 1#i128) <;> decide
    · apply lcm_control (g := tooWide) (q := 1#i128) <;> decide
  have factor : row.frequency_factor (stored tooWide 1#i128) tooWide = ok (.Ok 1#i64) := by
    apply factor_control (quotient := 1#i128) (wide := 1#i128) <;> decide
  have factors := factors_control wideLengths tooWide 1#i64 1#i64 1#i64 factor factor factor
  exact ⟨period, factors, scale_period_refuses _ _ _ period factors (by decide)⟩

private def invalidStored : Lengths :=
  three (stored 2#i128 0#i128) (stored 3#i128 1#i128) (stored 5#i128 1#i128)

/-- Raw stored words are not validated by this private helper. -/
theorem raw_zero_denominator_can_return :
    row.frequency_scale invalidStored = ok (.Ok (Array.make 3#usize [0#i64, 10#i64, 6#i64], 30#i64)) ∧
      ¬ PositiveStored invalidStored := by
  have period : row.common_period invalidStored = ok (.Ok 30#i128) := by
    exact period_three invalidStored 2#i128 6#i128 30#i128 lcm_one_two lcm_two_three lcm_six_five
  have first : row.frequency_factor (coordinate invalidStored 0) 30#i128 = ok (.Ok 0#i64) := by
    apply factor_control (quotient := 15#i128) (wide := 0#i128) <;> decide
  have second : row.frequency_factor (coordinate invalidStored 1) 30#i128 = ok (.Ok 10#i64) := by
    apply factor_control (quotient := 10#i128) (wide := 10#i128) <;> decide
  have third : row.frequency_factor (coordinate invalidStored 2) 30#i128 = ok (.Ok 6#i64) := by
    apply factor_control (quotient := 6#i128) (wide := 6#i128) <;> decide
  have factors := factors_control invalidStored 30#i128 _ _ _ first second third
  refine ⟨scale_control _ _ _ _ period factors (by decide), ?_⟩
  intro positive
  have impossible : (0 : Int) < 0 := (positive 0).2
  omega

end Navier.Stokes3FrameInitCapture.FrequencyRegressions

/-- info: 'Navier.Stokes3FrameInitCapture.FrequencyRegressions.physical_common_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrequencyRegressions.physical_common_period

/-- info: 'Navier.Stokes3FrameInitCapture.FrequencyRegressions.physical_frequency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrequencyRegressions.physical_frequency

/-- info: 'Navier.Stokes3FrameInitCapture.FrequencyRegressions.positive_unreduced_frequency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrequencyRegressions.positive_unreduced_frequency

/-- info: 'Navier.Stokes3FrameInitCapture.FrequencyRegressions.lcm_overflow_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrequencyRegressions.lcm_overflow_refuses

/-- info: 'Navier.Stokes3FrameInitCapture.FrequencyRegressions.factor_overflow_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrequencyRegressions.factor_overflow_refuses

/-- info: 'Navier.Stokes3FrameInitCapture.FrequencyRegressions.period_cast_after_three_factors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrequencyRegressions.period_cast_after_three_factors

/-- info: 'Navier.Stokes3FrameInitCapture.FrequencyRegressions.raw_zero_denominator_can_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.FrequencyRegressions.raw_zero_denominator_can_return
