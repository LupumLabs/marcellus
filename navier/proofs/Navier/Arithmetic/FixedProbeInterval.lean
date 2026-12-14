import Navier.Arithmetic.UpperBoundPredecessor

/-! Enclosures for the interval operations executed by the fixed-probe checker. -/

namespace Navier.SourceProofs.Arithmetic.FixedProbeInterval

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.UpperBound
open Navier.SourceProofs.Arithmetic.UpperBoundEnclosure
open Navier.SourceProofs.Handoff.Rounding
open hybrid.reference_episode.fixed_probe.check

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

structure Encloses (interval : Interval) (nominal : ℚ) : Prop where
  lower_finite : FiniteWord interval.lower.bits
  upper_finite : FiniteWord interval.upper.bits
  below : value interval.lower.bits ≤ nominal
  above : nominal ≤ value interval.upper.bits

theorem bind_success {α β : Type} (call : Result α) (next : α → Result β)
    {returned : β} (actual : (do let input ← call; next input) = ok returned) :
    ∃ input, call = ok input ∧ next input = ok returned := by
  cases call with
  | ok input => exact ⟨input, rfl, actual⟩
  | fail error => simp only [bind_tc_fail, reduceCtorEq] at actual
  | div => simp only [bind_tc_div, reduceCtorEq] at actual

theorem checked_bind_success {α β : Type}
    (call : Result (core.result.Result α hybrid.reference_episode.fixed_probe.Fault))
    (next : α → Result (core.result.Result β hybrid.reference_episode.fixed_probe.Fault))
    {returned : β}
    (actual : (do
      let reply ← call
      let flow ← core.result.Result.Insts.CoreOpsTry.branch reply
      match flow with
      | .Continue input => next input
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          β (core.convert.FromSame hybrid.reference_episode.fixed_probe.Fault) residual) =
        ok (.Ok returned)) :
    ∃ input, call = ok (.Ok input) ∧ next input = ok (.Ok returned) := by
  obtain ⟨reply, called, rest⟩ := bind_success _ _ actual
  cases reply with
  | Ok input =>
    exact ⟨input, called, by simpa only
      [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] using rest⟩
  | Err error =>
    simp! [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at rest

theorem map_error_success {α ε φ ο : Type}
    (call : Result (core.result.Result α ε)) (mapping : core.ops.function.FnOnce ο ε φ)
    (capture : ο) {returned : α}
    (actual : (do
      let reply ← call
      core.result.Result.map_err mapping reply capture) = ok (.Ok returned)) :
    call = ok (.Ok returned) := by
  obtain ⟨reply, called, rest⟩ := bind_success _ _ actual
  cases reply with
  | Ok input =>
    have same : input = returned := by
      simpa! only [core.result.Result.map_err, bind_tc_ok, ↓reduceIte,
        Result.ok.injEq, core.result.Result.Ok.injEq] using rest
    simpa only [same] using called
  | Err error =>
    unfold core.result.Result.map_err at rest
    cases mapped : mapping.call_once capture error <;>
      simp! [mapped] at rest

theorem add_call (left right returned : reference.observation.upper.UpperBound)
    (actual : add left right = ok (.Ok returned)) :
    reference.observation.upper.UpperBound.add left right = ok (.Ok returned) :=
  map_error_success _ _ _ actual

theorem multiply_call (left right returned : reference.observation.upper.UpperBound)
    (actual : mul left right = ok (.Ok returned)) :
    reference.observation.upper.UpperBound.multiply left right = ok (.Ok returned) :=
  map_error_success _ _ _ actual

theorem divide_call (left right returned : reference.observation.upper.UpperBound)
    (actual : div left right = ok (.Ok returned)) :
    reference.observation.upper.UpperBound.divide left right = ok (.Ok returned) :=
  map_error_success _ _ _ actual

theorem point_enclosure (bound : reference.observation.upper.UpperBound)
    (returned : Interval) (finite : FiniteWord bound.bits)
    (actual : Interval.point bound = ok returned) : Encloses returned (value bound.bits) := by
  change ok ({ lower := bound, upper := bound } : Interval) = ok returned at actual
  cases Result.ok.inj actual
  exact ⟨finite, finite, le_rfl, le_rfl⟩

theorem times_enclosure (interval returned : Interval) (nominal : ℚ)
    (factor : reference.observation.upper.UpperBound)
    (enclosed : Encloses interval nominal) (finite_factor : FiniteWord factor.bits)
    (actual : Interval.times interval factor = ok (.Ok returned)) :
    Encloses returned (nominal * value factor.bits) := by
  unfold Interval.times at actual
  obtain ⟨reply, lower_called, rest⟩ := bind_success (mul interval.lower factor) _ actual
  cases reply with
  | Err error =>
    simp! [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at rest
  | Ok rounded =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at rest
    obtain ⟨lower, previous, rest⟩ := bind_success (predecessor rounded) _ rest
    obtain ⟨reply, upper_called, rest⟩ := bind_success (mul interval.upper factor) _ rest
    cases reply with
    | Err error =>
      simp! [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from] at rest
    | Ok upper =>
      simp only [bind_tc_ok] at rest
      have same : ({ lower := lower, upper := upper } : Interval) = returned := by
        simpa only [Result.ok.injEq, core.result.Result.Ok.injEq] using rest
      cases same
      obtain ⟨finite_lower, below⟩ := UpperBoundPredecessor.multiply_predecessor_enclosure
        interval.lower factor rounded lower enclosed.lower_finite finite_factor
        (multiply_call _ _ _ lower_called) previous
      obtain ⟨finite_upper, above⟩ := UpperBoundEnclosure.multiply_enclosure
        interval.upper factor upper enclosed.upper_finite finite_factor
        (multiply_call _ _ _ upper_called)
      exact ⟨finite_lower, finite_upper,
        below.trans (mul_le_mul_of_nonneg_right enclosed.below (value_nonnegative _)),
        (mul_le_mul_of_nonneg_right enclosed.above (value_nonnegative _)).trans above⟩

theorem over_enclosure (interval returned : Interval) (nominal : ℚ)
    (divisor : reference.observation.upper.UpperBound)
    (enclosed : Encloses interval nominal) (finite_divisor : FiniteWord divisor.bits)
    (actual : Interval.over interval divisor = ok (.Ok returned)) :
    0 < value divisor.bits ∧ Encloses returned (nominal / value divisor.bits) := by
  unfold Interval.over at actual
  obtain ⟨reply, lower_called, rest⟩ := bind_success (div interval.lower divisor) _ actual
  cases reply with
  | Err error =>
    simp! [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at rest
  | Ok rounded =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at rest
    obtain ⟨lower, previous, rest⟩ := bind_success (predecessor rounded) _ rest
    obtain ⟨reply, upper_called, rest⟩ := bind_success (div interval.upper divisor) _ rest
    cases reply with
    | Err error =>
      simp! [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from] at rest
    | Ok upper =>
      simp only [bind_tc_ok] at rest
      have same : ({ lower := lower, upper := upper } : Interval) = returned := by
        simpa only [Result.ok.injEq, core.result.Result.Ok.injEq] using rest
      cases same
      obtain ⟨finite_lower, below⟩ := UpperBoundPredecessor.divide_predecessor_enclosure
        interval.lower divisor rounded lower enclosed.lower_finite finite_divisor
        (divide_call _ _ _ lower_called) previous
      obtain ⟨nonzero, finite_upper, above⟩ := UpperBoundEnclosure.divide_enclosure
        interval.upper divisor upper enclosed.upper_finite finite_divisor
        (divide_call _ _ _ upper_called)
      have positive : 0 < value divisor.bits := by
        unfold value
        exact div_pos (by exact_mod_cast magnitude_positive divisor.bits finite_divisor nonzero)
          (by positivity)
      exact ⟨positive, finite_lower, finite_upper,
        below.trans (div_le_div_of_nonneg_right enclosed.below positive.le),
        (div_le_div_of_nonneg_right enclosed.above positive.le).trans above⟩

theorem plus_enclosure (left right returned : Interval) (a b : ℚ)
    (enclosed_left : Encloses left a) (enclosed_right : Encloses right b)
    (actual : Interval.plus left right = ok (.Ok returned)) :
    Encloses returned (a + b) := by
  unfold Interval.plus at actual
  obtain ⟨reply, lower_called, rest⟩ := bind_success (add left.lower right.lower) _ actual
  cases reply with
  | Err error =>
    simp! [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at rest
  | Ok rounded =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at rest
    obtain ⟨lower, previous, rest⟩ := bind_success (predecessor rounded) _ rest
    obtain ⟨reply, upper_called, rest⟩ := bind_success (add left.upper right.upper) _ rest
    cases reply with
    | Err error =>
      simp! [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from] at rest
    | Ok upper =>
      simp only [bind_tc_ok] at rest
      have same : ({ lower := lower, upper := upper } : Interval) = returned := by
        simpa only [Result.ok.injEq, core.result.Result.Ok.injEq] using rest
      cases same
      obtain ⟨finite_lower, below⟩ := UpperBoundPredecessor.add_predecessor_enclosure
        left.lower right.lower rounded lower enclosed_left.lower_finite enclosed_right.lower_finite
        (add_call _ _ _ lower_called) previous
      obtain ⟨finite_upper, above⟩ := UpperBoundEnclosure.add_enclosure
        left.upper right.upper upper enclosed_left.upper_finite enclosed_right.upper_finite
        (add_call _ _ _ upper_called)
      exact ⟨finite_lower, finite_upper,
        below.trans (add_le_add enclosed_left.below enclosed_right.below),
        (add_le_add enclosed_left.above enclosed_right.above).trans above⟩

theorem distance_enclosure (interval : Interval) (nominal : ℚ)
    (word returned : reference.observation.upper.UpperBound)
    (enclosed : Encloses interval nominal) (finite_word : FiniteWord word.bits)
    (actual : Interval.distance interval word = ok (.Ok returned)) :
    FiniteWord returned.bits ∧ |value word.bits - nominal| ≤ value returned.bits := by
  unfold Interval.distance at actual
  obtain ⟨lower_reply, lower_called, rest⟩ :=
    bind_success (reference.observation.upper.UpperBound.abs_difference word interval.lower) _ actual
  obtain ⟨mapped_reply, lower_mapped, rest⟩ := bind_success
    (core.result.Result.map_err
      Interval.distance.closure.Insts.CoreOpsFunctionFnOnceTupleBoundErrorFault
      lower_reply ()) _ rest
  cases mapped_reply with
  | Err error =>
    simp! [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from] at rest
  | Ok lower =>
    have lower_call := lower_called.trans (map_error_success (ok lower_reply) _ _ lower_mapped)
    obtain ⟨finite_lower, lower_bound⟩ := UpperBoundEnclosure.abs_difference_enclosure
      word interval.lower lower finite_word enclosed.lower_finite lower_call
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at rest
    obtain ⟨upper_reply, upper_called, rest⟩ :=
      bind_success (reference.observation.upper.UpperBound.abs_difference word interval.upper) _ rest
    obtain ⟨mapped_reply, upper_mapped, rest⟩ := bind_success
      (core.result.Result.map_err
        Interval.distance.closure_1.Insts.CoreOpsFunctionFnOnceTupleBoundErrorFault
        upper_reply ()) _ rest
    cases mapped_reply with
    | Err error =>
      simp! [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from] at rest
    | Ok upper =>
      have upper_call := upper_called.trans (map_error_success (ok upper_reply) _ _ upper_mapped)
      obtain ⟨finite_upper, upper_bound⟩ := UpperBoundEnclosure.abs_difference_enclosure
        word interval.upper upper finite_word enclosed.upper_finite upper_call
      simp only [bind_tc_ok, UpperBoundWrappers.bits_spec] at rest
      have endpoint_bound : |value word.bits - nominal| ≤
          max (value lower.bits) (value upper.bits) :=
        (interval_distance _ _ _ _ enclosed.below enclosed.above).trans
          (max_le_max lower_bound upper_bound)
      by_cases ordered : lower.bits.val > upper.bits.val
      · have condition : lower.bits > upper.bits := by scalar_tac
        have same : lower = returned := by
          simpa only [if_pos condition, Result.ok.injEq, core.result.Result.Ok.injEq] using rest
        subst returned
        exact ⟨finite_lower, endpoint_bound.trans (max_le le_rfl
          (value_mono _ _ finite_upper finite_lower ordered.le))⟩
      · have condition : ¬lower.bits > upper.bits := by scalar_tac
        have same : upper = returned := by
          simpa only [if_neg condition, Result.ok.injEq, core.result.Result.Ok.injEq] using rest
        subst returned
        exact ⟨finite_upper, endpoint_bound.trans (max_le
          (value_mono _ _ finite_lower finite_upper (by omega)) le_rfl)⟩

end Navier.SourceProofs.Arithmetic.FixedProbeInterval

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeInterval.point_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeInterval.point_enclosure

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeInterval.times_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeInterval.times_enclosure

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeInterval.over_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeInterval.over_enclosure

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeInterval.plus_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeInterval.plus_enclosure

/-- info: 'Navier.SourceProofs.Arithmetic.FixedProbeInterval.distance_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.FixedProbeInterval.distance_enclosure
