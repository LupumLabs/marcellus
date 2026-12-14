import Navier.FreeSurface.ResidualPolynomial

/-! Checked spatial moments and normalized affine-time pair sums. -/

open Aeneas Aeneas.Std Result WP
open NavierFreeSurfaceResidualSource
open Navier.FreeSurface.ResidualArithmetic Navier.FreeSurface.ResidualPolynomial

namespace Navier.FreeSurface.ResidualMoment

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

noncomputable section

def momentLcm : Nat := 5354228880

theorem moment_lcm_divisible (n : Nat) (positive : 0 < n) (small : n ≤ 23) :
    momentLcm / n * n = momentLcm := by
  interval_cases n <;> norm_num [momentLcm] at *

def partialSum (initial : Int) (term : Nat → Int) (start count : Nat) : Int :=
  initial + (∑ i ∈ Finset.range count, term i) - ∑ i ∈ Finset.range start, term i

theorem partial_initial (initial : Int) (term : Nat → Int) (start : Nat) :
    partialSum initial term start start = initial := by
  simp only [partialSum, add_sub_cancel_right]

theorem partial_next (initial : Int) (term : Nat → Int) (start count : Nat) :
    partialSum initial term start count + term count = partialSum initial term start (count + 1) := by
  simp only [partialSum, Finset.sum_range_succ]
  ring

theorem partial_zero (initial : Int) (term : Nat → Int) (count : Nat) :
    partialSum initial term 0 count = initial + ∑ i ∈ Finset.range count, term i := by
  simp only [partialSum, Finset.range_zero, Finset.sum_empty, sub_zero]

def Accumulator (initial : Signed) (term : Nat → Int) (start count : Nat) (value : Signed) : Prop :=
  signedValue value = partialSum (signedValue initial) term start count ∧
    (start < count → Canonical value)

theorem accumulator_initial (initial : Signed) (term : Nat → Int) (start : Nat) :
    Accumulator initial term start start initial := by
  exact ⟨(partial_initial _ _ _).symm, by omega⟩

theorem accumulator_step (initial current out : Signed) (term : Nat → Int) (start count : Nat)
    (prior : Accumulator initial term start count current) (canonical : Canonical out)
    (value : signedValue out = signedValue current + term count) :
    Accumulator initial term start (count + 1) out := by
  exact ⟨value.trans (by rw [prior.1, partial_next]), fun _ => canonical⟩

def rowProduct (x : Signed) (b : Stored) (second : Nat) : Int :=
  signedValue x * coefficient b second

def rowTerm (first : Nat) (x : Signed) (b : Stored) (second : Nat) : Int :=
  rowProduct x b second * (momentLcm / (first + second + 1) : Nat)

def momentTerm (a b : Stored) (first second : Nat) : Int :=
  coefficient a first * coefficient b second * (momentLcm / (first + second + 1) : Nat)

def momentRow (a b : Stored) (first : Nat) : Int :=
  ∑ second ∈ Finset.range 12, momentTerm a b first second

def momentNumerator (a b : Stored) : Int := ∑ first ∈ Finset.range 12, momentRow a b first

def RowFailure (first : Nat) (x : Signed) (b : Stored) (initial : Signed)
    (start second : Nat) : Prop :=
  start ≤ second ∧ second < 12 ∧
    (capacity ≤ (rowProduct x b second).natAbs ∨
      capacity ≤ (rowTerm first x b second).natAbs ∨
      capacity ≤ (partialSum (signedValue initial) (rowTerm first x b) start (second + 1)).natAbs)

def RowReply (first : Nat) (x : Signed) (b : Stored) (initial : Signed) (start : Nat)
    (reply : core.result.Result Signed Refusal) : Prop :=
  match reply with
  | .Ok out => Accumulator initial (rowTerm first x b) start 12 out
  | .Err error => error = .ArithmeticCapacity .Moment ∧ ∃ second, RowFailure first x b initial start second

theorem moment_index (first second : Std.Usize) (first_bound : first.val < 12)
    (second_bound : second.val < 12) : ∃ sum divisor factor next,
    UScalar.cast .U64 first + UScalar.cast .U64 second = ok sum ∧
    sum + 1#u64 = ok divisor ∧ divisor.val = first.val + second.val + 1 ∧
    free_surface.residual.MOMENT_LCM / divisor = ok factor ∧
    factor.val = momentLcm / (first.val + second.val + 1) ∧
    second + 1#usize = ok next ∧ next.val = second.val + 1 := by
  have first_cast : (UScalar.cast .U64 first).val = first.val := by
    rw [UScalar.cast_val_eq]
    change first.val % 2 ^ 64 = first.val
    exact Nat.mod_eq_of_lt (by omega)
  have second_cast : (UScalar.cast .U64 second).val = second.val := by
    rw [UScalar.cast_val_eq]
    change second.val % 2 ^ 64 = second.val
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨sum, sum_call, sum_value⟩ := spec_imp_exists
    (Std.U64.add_spec (x := UScalar.cast .U64 first) (y := UScalar.cast .U64 second) (by scalar_tac))
  have sum_count : sum.val = first.val + second.val := by scalar_tac
  obtain ⟨divisor, divisor_call, divisor_value⟩ := spec_imp_exists
    (Std.U64.add_spec (x := sum) (y := 1#u64) (by scalar_tac))
  have divisor_count : divisor.val = first.val + second.val + 1 := by scalar_tac
  obtain ⟨factor, factor_call, factor_value⟩ := spec_imp_exists
    (Std.U64.div_spec free_surface.residual.MOMENT_LCM (y := divisor) (by omega))
  obtain ⟨next, next_call, next_value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := second) (y := 1#usize) (by scalar_tac))
  refine ⟨sum, divisor, factor, next, sum_call, divisor_call, divisor_count, factor_call, ?_,
    next_call, by scalar_tac⟩
  simpa only [free_surface.residual.MOMENT_LCM, divisor_count, momentLcm,
    show (5354228880#u64 : Std.U64).val = 5354228880 from rfl] using factor_value

theorem moment_row_body_spec (first : Std.Usize) (x : Signed) (b : Stored)
    (initial current : Signed) (start : Nat) (second : Std.Usize)
    (first_bound : first.val < 12) (lower : start ≤ second.val) (upper : second.val ≤ 12)
    (prior : Accumulator initial (rowTerm first.val x b) start second.val current) :
    free_surface.residual.moment_row_loop.body first x b current second ⦃ reply =>
      match reply with
      | .done result => RowReply first.val x b initial start result
      | .cont (out, next) => start ≤ next.val ∧ next.val ≤ 12 ∧
          Accumulator initial (rowTerm first.val x b) start next.val out ∧
          12 - next.val < 12 - second.val ⦄ := by
  by_cases inside : second.val < 12
  · have active : second < free_surface.residual.SPATIAL := by
      simpa only [free_surface.residual.SPATIAL, UScalar.lt_equiv,
        show (12#usize : Std.Usize).val = 12 from rfl] using inside
    have read := array_read b.coefficients second (by simpa using inside)
    change Array.index_usize b.coefficients second = ok (stored b ⟨second.val, inside⟩) at read
    obtain ⟨reply, multiplied, product_meaning⟩ := spec_imp_exists
      (signed_multiply_spec x (stored b ⟨second.val, inside⟩))
    have product_value : signedValue x * signedValue (stored b ⟨second.val, inside⟩) =
        rowProduct x b second.val := by rw [rowProduct, coefficient_inside _ _ inside]
    rw [product_value] at product_meaning
    simp only [free_surface.residual.moment_row_loop.body, if_pos active, read,
      bind_tc_ok, multiplied, free_surface.residual.checked]
    cases reply with
    | Err error =>
      cases error
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, spec_ok, RowReply]
      exact ⟨True.intro, second.val, lower, inside, Or.inl product_meaning⟩
    | Ok product =>
      change Canonical product ∧ signedValue product = rowProduct x b second.val at product_meaning
      obtain ⟨sum, divisor, factor, next, sum_call, divisor_call, _, factor_call,
        factor_value, advance, next_value⟩ := moment_index first second first_bound inside
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.lift, bind_tc_ok,
        sum_call, divisor_call, factor_call]
      obtain ⟨reply, scaled, term_meaning⟩ := spec_imp_exists (signed_scale_word_spec product factor)
      have term_value : signedValue product * (factor.val : Int) = rowTerm first.val x b second.val := by
        rw [rowTerm, product_meaning.2, factor_value]
      rw [term_value] at term_meaning
      rw [scaled, bind_tc_ok]
      cases reply with
      | Err error =>
        cases error
        simp only [bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, spec_ok, RowReply]
        exact ⟨True.intro, second.val, lower, inside, Or.inr (Or.inl term_meaning)⟩
      | Ok term =>
        change Canonical term ∧ signedValue term = rowTerm first.val x b second.val at term_meaning
        simp only [bind_tc_ok]
        obtain ⟨reply, added, sum_meaning⟩ := spec_imp_exists (signed_add_spec current term)
        have added_value : signedValue current + signedValue term =
            partialSum (signedValue initial) (rowTerm first.val x b) start (second.val + 1) := by
          rw [prior.1, term_meaning.2, partial_next]
        rw [added_value] at sum_meaning
        rw [added, bind_tc_ok]
        cases reply with
        | Err error =>
          cases error
          simp only [bind_tc_ok,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, spec_ok, RowReply]
          exact ⟨True.intro, second.val, lower, inside, Or.inr (Or.inr sum_meaning)⟩
        | Ok out =>
          change Canonical out ∧ signedValue out =
            partialSum (signedValue initial) (rowTerm first.val x b) start (second.val + 1) at sum_meaning
          simp only [bind_tc_ok, advance, spec_ok]
          refine ⟨by omega, by omega, ?_, by omega⟩
          rw [next_value]
          exact ⟨sum_meaning.2, fun _ => sum_meaning.1⟩
  · have inactive : ¬second < free_surface.residual.SPATIAL := by
      simpa only [free_surface.residual.SPATIAL, UScalar.lt_equiv,
        show (12#usize : Std.Usize).val = 12 from rfl] using inside
    have finished : second.val = 12 := by omega
    simp only [free_surface.residual.moment_row_loop.body, if_neg inactive, spec_ok, RowReply]
    simpa only [finished] using prior

theorem moment_row_loop_spec (first : Std.Usize) (x : Signed) (b : Stored)
    (initial current : Signed) (start : Nat) (second : Std.Usize)
    (first_bound : first.val < 12) (lower : start ≤ second.val) (upper : second.val ≤ 12)
    (prior : Accumulator initial (rowTerm first.val x b) start second.val current) :
    free_surface.residual.moment_row_loop first x b current second ⦃ reply =>
      RowReply first.val x b initial start reply ⦄ := by
  unfold free_surface.residual.moment_row_loop
  apply loop.spec_decr_nat
    (measure := fun (state : Signed × Std.Usize) => 12 - state.2.val)
    (inv := fun (value, index) => start ≤ index.val ∧ index.val ≤ 12 ∧
      Accumulator initial (rowTerm first.val x b) start index.val value)
    (post := fun reply => RowReply first.val x b initial start reply)
    (body := fun (value, index) => free_surface.residual.moment_row_loop.body first x b value index)
    (x := (current, second))
  · rintro ⟨value, index⟩ ⟨low, high, correct⟩
    apply spec_mono (moment_row_body_spec first x b initial value start index first_bound low high correct)
    intro reply meaning
    cases reply with
    | done result => exact meaning
    | cont state =>
      rcases state with ⟨out, next⟩
      exact ⟨⟨meaning.1, meaning.2.1, meaning.2.2.1⟩, meaning.2.2.2⟩
  · exact ⟨lower, upper, prior⟩

theorem moment_row_spec (first : Std.Usize) (x : Signed) (b : Stored) (initial : Signed)
    (first_bound : first.val < 12) :
    free_surface.residual.moment_row first x b initial ⦃ reply =>
      RowReply first.val x b initial 0 reply ⦄ :=
  moment_row_loop_spec first x b initial initial 0 0#usize first_bound (by decide) (by decide)
    (accumulator_initial initial (rowTerm first.val x b) 0)

theorem row_terms_match (a b : Stored) (first : Fin 12) :
    (∑ second ∈ Finset.range 12, rowTerm first.val (stored a first) b second) =
      momentRow a b first.val := by
  simp only [rowTerm, rowProduct, momentRow, momentTerm, coefficient_inside _ _ first.isLt]

def PairFailure (a b : Stored) (initial : Signed) (start : Nat) : Prop :=
  ∃ (first : Fin 12) (current : Signed) (second : Nat), start ≤ first.val ∧
    Accumulator initial (momentRow a b) start first.val current ∧
    RowFailure first.val (stored a first) b current 0 second

def PairReply (a b : Stored) (initial : Signed) (start : Nat)
    (reply : core.result.Result Signed Refusal) : Prop :=
  match reply with
  | .Ok out => Accumulator initial (momentRow a b) start 12 out
  | .Err error => error = .ArithmeticCapacity .Moment ∧ PairFailure a b initial start

theorem moment_pair_body_spec (a b : Stored) (initial current : Signed) (start : Nat)
    (first : Std.Usize) (lower : start ≤ first.val) (upper : first.val ≤ 12)
    (prior : Accumulator initial (momentRow a b) start first.val current) :
    free_surface.residual.moment_pair_loop.body a b current first ⦃ reply =>
      match reply with
      | .done result => PairReply a b initial start result
      | .cont (out, next) => start ≤ next.val ∧ next.val ≤ 12 ∧
          Accumulator initial (momentRow a b) start next.val out ∧
          12 - next.val < 12 - first.val ⦄ := by
  by_cases inside : first.val < 12
  · have active : first < free_surface.residual.SPATIAL := by
      simpa only [free_surface.residual.SPATIAL, UScalar.lt_equiv,
        show (12#usize : Std.Usize).val = 12 from rfl] using inside
    have read := array_read a.coefficients first (by simpa using inside)
    change Array.index_usize a.coefficients first = ok (stored a ⟨first.val, inside⟩) at read
    obtain ⟨reply, called, meaning⟩ := spec_imp_exists
      (moment_row_spec first (stored a ⟨first.val, inside⟩) b current inside)
    simp only [free_surface.residual.moment_pair_loop.body, if_pos active, read, bind_tc_ok,
      called, core.result.Result.Insts.CoreOpsTry.branch]
    cases reply with
    | Err error =>
      simp only [bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, spec_ok, PairReply]
      exact ⟨meaning.1, ⟨first.val, inside⟩, current, meaning.2.choose, lower, prior,
        meaning.2.choose_spec⟩
    | Ok out =>
      obtain ⟨next, advance, next_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := first) (y := 1#usize) (by scalar_tac))
      have next_count : next.val = first.val + 1 := by scalar_tac
      simp only [bind_tc_ok, advance, spec_ok]
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [next_count]
      apply accumulator_step initial current out (momentRow a b) start first.val prior
        (meaning.2 (by decide))
      simpa only [partial_zero, row_terms_match a b ⟨first.val, inside⟩] using meaning.1
  · have inactive : ¬first < free_surface.residual.SPATIAL := by
      simpa only [free_surface.residual.SPATIAL, UScalar.lt_equiv,
        show (12#usize : Std.Usize).val = 12 from rfl] using inside
    have finished : first.val = 12 := by omega
    simp only [free_surface.residual.moment_pair_loop.body, if_neg inactive, spec_ok, PairReply]
    simpa only [finished] using prior

theorem moment_pair_loop_spec (a b : Stored) (initial current : Signed) (start : Nat)
    (first : Std.Usize) (lower : start ≤ first.val) (upper : first.val ≤ 12)
    (prior : Accumulator initial (momentRow a b) start first.val current) :
    free_surface.residual.moment_pair_loop a b current first ⦃ reply =>
      PairReply a b initial start reply ⦄ := by
  unfold free_surface.residual.moment_pair_loop
  apply loop.spec_decr_nat
    (measure := fun (state : Signed × Std.Usize) => 12 - state.2.val)
    (inv := fun (value, index) => start ≤ index.val ∧ index.val ≤ 12 ∧
      Accumulator initial (momentRow a b) start index.val value)
    (post := fun reply => PairReply a b initial start reply)
    (body := fun (value, index) => free_surface.residual.moment_pair_loop.body a b value index)
    (x := (current, first))
  · rintro ⟨value, index⟩ ⟨low, high, correct⟩
    apply spec_mono (moment_pair_body_spec a b initial value start index low high correct)
    intro reply meaning
    cases reply with
    | done result => exact meaning
    | cont state =>
      rcases state with ⟨out, next⟩
      exact ⟨⟨meaning.1, meaning.2.1, meaning.2.2.1⟩, meaning.2.2.2⟩
  · exact ⟨lower, upper, prior⟩

theorem moment_pair_spec (a b : Stored) :
    free_surface.residual.moment_pair a b ⦃ reply =>
      PairReply a b free_surface.residual.arithmetic.Signed.ZERO 0 reply ⦄ :=
  moment_pair_loop_spec a b _ _ 0 0#usize (by decide) (by decide)
    (accumulator_initial _ (momentRow a b) 0)

theorem signed_zero_value : signedValue free_surface.residual.arithmetic.Signed.ZERO = 0 :=
  signed_value_zero _ zero_magnitude

theorem moment_pair_success (a b : Stored) (out : Signed)
    (actual : free_surface.residual.moment_pair a b = ok (.Ok out)) :
    Canonical out ∧ signedValue out = momentNumerator a b := by
  have correct := moment_pair_spec a b
  rw [actual] at correct
  change Accumulator _ (momentRow a b) 0 12 out at correct
  refine ⟨correct.2 (by decide), ?_⟩
  simpa only [partial_zero, signed_zero_value, zero_add, momentNumerator] using correct.1

abbrev PairArray := Array Signed 4#usize
abbrev WeightArray := Array Std.U64 4#usize
abbrev PhaseArray := Array Stored 2#usize

def timeWeights : WeightArray := Array.make 4#usize [6#u64, 3#u64, 3#u64, 2#u64] (by decide)

def weightedTerm (pairs : PairArray) (weights : WeightArray) (index : Nat) : Int :=
  if inside : index < 4 then
    signedValue (arrayEntry pairs ⟨index, inside⟩) * ((arrayEntry weights ⟨index, inside⟩).val : Int)
  else 0

def WeightedFailure (pairs : PairArray) (weights : WeightArray) (initial : Signed)
    (start index : Nat) : Prop :=
  start ≤ index ∧ index < 4 ∧
    (capacity ≤ (weightedTerm pairs weights index).natAbs ∨
      capacity ≤ (partialSum (signedValue initial) (weightedTerm pairs weights) start (index + 1)).natAbs)

def WeightedReply (pairs : PairArray) (weights : WeightArray) (initial : Signed) (start : Nat)
    (reply : core.result.Result Signed Refusal) : Prop :=
  match reply with
  | .Ok out => Accumulator initial (weightedTerm pairs weights) start 4 out
  | .Err error => error = .ArithmeticCapacity .TimeIntegral ∧
      ∃ index, WeightedFailure pairs weights initial start index

theorem accumulate_time_pairs_body_spec (pairs : PairArray) (weights : WeightArray)
    (initial current : Signed) (start : Nat) (index : Std.Usize)
    (lower : start ≤ index.val) (upper : index.val ≤ 4)
    (prior : Accumulator initial (weightedTerm pairs weights) start index.val current) :
    free_surface.residual.accumulate_time_pairs_loop.body pairs weights current index ⦃ reply =>
      match reply with
      | .done result => WeightedReply pairs weights initial start result
      | .cont (out, next) => start ≤ next.val ∧ next.val ≤ 4 ∧
          Accumulator initial (weightedTerm pairs weights) start next.val out ∧
          4 - next.val < 4 - index.val ⦄ := by
  by_cases inside : index.val < 4
  · have active : index < 4#usize := by simpa using inside
    have pair_read := array_read pairs index (by simpa using inside)
    have weight_read := array_read weights index (by simpa using inside)
    obtain ⟨reply, scaled, term_meaning⟩ := spec_imp_exists
      (signed_scale_word_spec (arrayEntry pairs ⟨index.val, inside⟩)
        (arrayEntry weights ⟨index.val, inside⟩))
    have term_value : signedValue (arrayEntry pairs ⟨index.val, inside⟩) *
        ((arrayEntry weights ⟨index.val, inside⟩).val : Int) = weightedTerm pairs weights index.val := by
      simp only [weightedTerm, dif_pos inside]
    rw [term_value] at term_meaning
    simp only [free_surface.residual.accumulate_time_pairs_loop.body, if_pos active,
      pair_read, weight_read, scaled, bind_tc_ok, free_surface.residual.checked,
      core.result.Result.Insts.CoreOpsTry.branch]
    cases reply with
    | Err error =>
      cases error
      simp only [bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, spec_ok, WeightedReply]
      exact ⟨True.intro, index.val, lower, inside, Or.inl term_meaning⟩
    | Ok term =>
      change Canonical term ∧ signedValue term = weightedTerm pairs weights index.val at term_meaning
      simp only [bind_tc_ok]
      obtain ⟨reply, added, sum_meaning⟩ := spec_imp_exists (signed_add_spec current term)
      have added_value : signedValue current + signedValue term =
          partialSum (signedValue initial) (weightedTerm pairs weights) start (index.val + 1) := by
        rw [prior.1, term_meaning.2, partial_next]
      rw [added_value] at sum_meaning
      rw [added, bind_tc_ok]
      cases reply with
      | Err error =>
        cases error
        simp only [bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, spec_ok, WeightedReply]
        exact ⟨True.intro, index.val, lower, inside, Or.inr sum_meaning⟩
      | Ok out =>
        change Canonical out ∧ signedValue out =
          partialSum (signedValue initial) (weightedTerm pairs weights) start (index.val + 1) at sum_meaning
        obtain ⟨next, advance, next_value⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have next_count : next.val = index.val + 1 := by scalar_tac
        simp only [bind_tc_ok, advance, spec_ok]
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [next_count]
        exact ⟨sum_meaning.2, fun _ => sum_meaning.1⟩
  · have inactive : ¬index < 4#usize := by simpa using inside
    have finished : index.val = 4 := by omega
    simp only [free_surface.residual.accumulate_time_pairs_loop.body, if_neg inactive,
      spec_ok, WeightedReply]
    simpa only [finished] using prior

theorem accumulate_time_pairs_loop_spec (pairs : PairArray) (weights : WeightArray)
    (initial current : Signed) (start : Nat) (index : Std.Usize)
    (lower : start ≤ index.val) (upper : index.val ≤ 4)
    (prior : Accumulator initial (weightedTerm pairs weights) start index.val current) :
    free_surface.residual.accumulate_time_pairs_loop pairs current weights index ⦃ reply =>
      WeightedReply pairs weights initial start reply ⦄ := by
  unfold free_surface.residual.accumulate_time_pairs_loop
  apply loop.spec_decr_nat
    (measure := fun (state : Signed × Std.Usize) => 4 - state.2.val)
    (inv := fun (value, next) => start ≤ next.val ∧ next.val ≤ 4 ∧
      Accumulator initial (weightedTerm pairs weights) start next.val value)
    (post := fun reply => WeightedReply pairs weights initial start reply)
    (body := fun (value, next) =>
      free_surface.residual.accumulate_time_pairs_loop.body pairs weights value next)
    (x := (current, index))
  · rintro ⟨value, next⟩ ⟨low, high, correct⟩
    apply spec_mono (accumulate_time_pairs_body_spec pairs weights initial value start next low high correct)
    intro reply meaning
    cases reply with
    | done result => exact meaning
    | cont state =>
      rcases state with ⟨out, advanced⟩
      exact ⟨⟨meaning.1, meaning.2.1, meaning.2.2.1⟩, meaning.2.2.2⟩
  · exact ⟨lower, upper, prior⟩

theorem accumulate_time_pairs_spec (pairs : PairArray) (initial : Signed) :
    free_surface.residual.accumulate_time_pairs pairs initial ⦃ reply =>
      WeightedReply pairs timeWeights initial 0 reply ⦄ :=
  accumulate_time_pairs_loop_spec pairs timeWeights initial initial 0 0#usize (by decide) (by decide)
    (accumulator_initial initial (weightedTerm pairs timeWeights) 0)

theorem weighted_sum (pairs : PairArray) :
    (∑ index ∈ Finset.range 4, weightedTerm pairs timeWeights index) =
      6 * signedValue (arrayEntry pairs ⟨0, by decide⟩) +
      3 * signedValue (arrayEntry pairs ⟨1, by decide⟩) +
      3 * signedValue (arrayEntry pairs ⟨2, by decide⟩) +
      2 * signedValue (arrayEntry pairs ⟨3, by decide⟩) := by
  norm_num [Finset.sum_range_succ, weightedTerm, timeWeights, arrayEntry, Array.make]
  ring

theorem accumulate_time_pairs_success (pairs : PairArray) (initial out : Signed)
    (actual : free_surface.residual.accumulate_time_pairs pairs initial = ok (.Ok out)) :
    Canonical out ∧ signedValue out = signedValue initial +
      6 * signedValue (arrayEntry pairs ⟨0, by decide⟩) +
      3 * signedValue (arrayEntry pairs ⟨1, by decide⟩) +
      3 * signedValue (arrayEntry pairs ⟨2, by decide⟩) +
      2 * signedValue (arrayEntry pairs ⟨3, by decide⟩) := by
  have correct := accumulate_time_pairs_spec pairs initial
  rw [actual] at correct
  change Accumulator initial (weightedTerm pairs timeWeights) 0 4 out at correct
  refine ⟨correct.2 (by decide), ?_⟩
  rw [correct.1, partial_zero, weighted_sum]
  ring

def phaseLeft (a0 a1 : PhaseArray) (phase : Fin 2) (slot : Fin 4) : Stored :=
  if slot.val < 2 then arrayEntry a0 phase else arrayEntry a1 phase

def phaseRight (b0 b1 : PhaseArray) (phase : Fin 2) (slot : Fin 4) : Stored :=
  if slot.val % 2 = 0 then arrayEntry b0 phase else arrayEntry b1 phase

def phasePair (a0 a1 b0 b1 : PhaseArray) (phase : Fin 2) (slot : Fin 4) : Int :=
  momentNumerator (phaseLeft a0 a1 phase slot) (phaseRight b0 b1 phase slot)

def phaseTerm (a0 a1 b0 b1 : PhaseArray) (phase : Nat) : Int :=
  if inside : phase < 2 then
    6 * phasePair a0 a1 b0 b1 ⟨phase, inside⟩ ⟨0, by decide⟩ +
    3 * phasePair a0 a1 b0 b1 ⟨phase, inside⟩ ⟨1, by decide⟩ +
    3 * phasePair a0 a1 b0 b1 ⟨phase, inside⟩ ⟨2, by decide⟩ +
    2 * phasePair a0 a1 b0 b1 ⟨phase, inside⟩ ⟨3, by decide⟩
  else 0

def timeNumerator (a0 a1 b0 b1 : PhaseArray) : Int :=
  ∑ phase ∈ Finset.range 2, phaseTerm a0 a1 b0 b1 phase

inductive PhaseFailure (a0 a1 b0 b1 : PhaseArray) (phase : Fin 2) (initial : Signed) :
    Refusal → Prop
  | moment (slot : Fin 4)
      (failed : PairFailure (phaseLeft a0 a1 phase slot) (phaseRight b0 b1 phase slot)
        free_surface.residual.arithmetic.Signed.ZERO 0) :
      PhaseFailure a0 a1 b0 b1 phase initial (.ArithmeticCapacity .Moment)
  | weighted (pairs : PairArray)
      (values : ∀ slot : Fin 4, signedValue (arrayEntry pairs slot) = phasePair a0 a1 b0 b1 phase slot)
      (index : Nat) (failed : WeightedFailure pairs timeWeights initial 0 index) :
      PhaseFailure a0 a1 b0 b1 phase initial (.ArithmeticCapacity .TimeIntegral)

def TimeReply (a0 a1 b0 b1 : PhaseArray) (initial : Signed) (start : Nat)
    (reply : core.result.Result Signed Refusal) : Prop :=
  match reply with
  | .Ok out => Accumulator initial (phaseTerm a0 a1 b0 b1) start 2 out
  | .Err error => ∃ (phase : Fin 2) (current : Signed), start ≤ phase.val ∧
      Accumulator initial (phaseTerm a0 a1 b0 b1) start phase.val current ∧
      PhaseFailure a0 a1 b0 b1 phase current error

theorem phase_failure_stage (a0 a1 b0 b1 : PhaseArray) (phase : Fin 2)
    (initial : Signed) (error : Refusal) (failed : PhaseFailure a0 a1 b0 b1 phase initial error) :
    error = .ArithmeticCapacity .Moment ∨ error = .ArithmeticCapacity .TimeIntegral := by
  cases failed with
  | moment => exact Or.inl rfl
  | weighted => exact Or.inr rfl

theorem phase_values (a0 a1 b0 b1 : PhaseArray) (phase : Fin 2) (p00 p01 p10 p11 : Signed)
    (v00 : signedValue p00 = momentNumerator (arrayEntry a0 phase) (arrayEntry b0 phase))
    (v01 : signedValue p01 = momentNumerator (arrayEntry a0 phase) (arrayEntry b1 phase))
    (v10 : signedValue p10 = momentNumerator (arrayEntry a1 phase) (arrayEntry b0 phase))
    (v11 : signedValue p11 = momentNumerator (arrayEntry a1 phase) (arrayEntry b1 phase)) :
    ∀ slot : Fin 4, signedValue (arrayEntry
      (Array.make 4#usize [p00, p01, p10, p11] (by rfl)) slot) =
        phasePair a0 a1 b0 b1 phase slot := by
  intro slot
  fin_cases slot <;> norm_num [arrayEntry, Array.make, phasePair, phaseLeft, phaseRight,
    v00, v01, v10, v11]

theorem phase_weighted_value (a0 a1 b0 b1 : PhaseArray) (phase : Fin 2) (pairs : PairArray)
    (values : ∀ slot : Fin 4, signedValue (arrayEntry pairs slot) = phasePair a0 a1 b0 b1 phase slot) :
    (∑ index ∈ Finset.range 4, weightedTerm pairs timeWeights index) =
      phaseTerm a0 a1 b0 b1 phase.val := by
  rw [weighted_sum]
  simp only [values, phaseTerm, dif_pos phase.isLt]
  rfl

theorem time_pair_body_spec (a0 a1 b0 b1 : PhaseArray) (initial current : Signed)
    (start : Nat) (phase : Std.Usize) (lower : start ≤ phase.val) (upper : phase.val ≤ 2)
    (prior : Accumulator initial (phaseTerm a0 a1 b0 b1) start phase.val current) :
    free_surface.residual.time_pair_loop.body a0 a1 b0 b1 current phase ⦃ reply =>
      match reply with
      | .done result => TimeReply a0 a1 b0 b1 initial start result
      | .cont (out, next) => start ≤ next.val ∧ next.val ≤ 2 ∧
          Accumulator initial (phaseTerm a0 a1 b0 b1) start next.val out ∧
          2 - next.val < 2 - phase.val ⦄ := by
  by_cases inside : phase.val < 2
  · have active : phase < 2#usize := by simpa using inside
    let position : Fin 2 := ⟨phase.val, inside⟩
    have a0_read := array_read a0 phase (by simpa using inside)
    have a1_read := array_read a1 phase (by simpa using inside)
    have b0_read := array_read b0 phase (by simpa using inside)
    have b1_read := array_read b1 phase (by simpa using inside)
    change Array.index_usize a0 phase = ok (arrayEntry a0 position) at a0_read
    change Array.index_usize a1 phase = ok (arrayEntry a1 position) at a1_read
    change Array.index_usize b0 phase = ok (arrayEntry b0 position) at b0_read
    change Array.index_usize b1 phase = ok (arrayEntry b1 position) at b1_read
    obtain ⟨reply, call00, meaning00⟩ := spec_imp_exists
      (moment_pair_spec (arrayEntry a0 position) (arrayEntry b0 position))
    simp only [free_surface.residual.time_pair_loop.body, if_pos active, a0_read, a1_read,
      b0_read, b1_read, bind_tc_ok, call00, core.result.Result.Insts.CoreOpsTry.branch]
    cases reply with
    | Err error =>
      simp only [bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, spec_ok, TimeReply]
      rw [meaning00.1]
      refine ⟨position, current, lower, prior, .moment ⟨0, by decide⟩ ?_⟩
      simpa [phaseLeft, phaseRight] using meaning00.2
    | Ok p00 =>
      have v00 := (moment_pair_success _ _ p00 call00).2
      simp only [bind_tc_ok]
      obtain ⟨reply, call01, meaning01⟩ := spec_imp_exists
        (moment_pair_spec (arrayEntry a0 position) (arrayEntry b1 position))
      rw [call01, bind_tc_ok]
      cases reply with
      | Err error =>
        simp only [bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, spec_ok, TimeReply]
        rw [meaning01.1]
        refine ⟨position, current, lower, prior, .moment ⟨1, by decide⟩ ?_⟩
        simpa [phaseLeft, phaseRight] using meaning01.2
      | Ok p01 =>
        have v01 := (moment_pair_success _ _ p01 call01).2
        simp only [bind_tc_ok]
        obtain ⟨reply, call10, meaning10⟩ := spec_imp_exists
          (moment_pair_spec (arrayEntry a1 position) (arrayEntry b0 position))
        rw [call10, bind_tc_ok]
        cases reply with
        | Err error =>
          simp only [bind_tc_ok,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, spec_ok, TimeReply]
          rw [meaning10.1]
          refine ⟨position, current, lower, prior, .moment ⟨2, by decide⟩ ?_⟩
          simpa [phaseLeft, phaseRight] using meaning10.2
        | Ok p10 =>
          have v10 := (moment_pair_success _ _ p10 call10).2
          simp only [bind_tc_ok]
          obtain ⟨reply, call11, meaning11⟩ := spec_imp_exists
            (moment_pair_spec (arrayEntry a1 position) (arrayEntry b1 position))
          rw [call11, bind_tc_ok]
          cases reply with
          | Err error =>
            simp only [bind_tc_ok,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from, spec_ok, TimeReply]
            rw [meaning11.1]
            refine ⟨position, current, lower, prior, .moment ⟨3, by decide⟩ ?_⟩
            simpa [phaseLeft, phaseRight] using meaning11.2
          | Ok p11 =>
            have v11 := (moment_pair_success _ _ p11 call11).2
            let pairs : PairArray := Array.make 4#usize [p00, p01, p10, p11] (by rfl)
            have values : ∀ slot : Fin 4, signedValue (arrayEntry pairs slot) =
                phasePair a0 a1 b0 b1 position slot :=
              phase_values a0 a1 b0 b1 position p00 p01 p10 p11 v00 v01 v10 v11
            simp only [bind_tc_ok]
            obtain ⟨reply, called, meaning⟩ := spec_imp_exists (accumulate_time_pairs_spec pairs current)
            rw [called, bind_tc_ok]
            cases reply with
            | Err error =>
              simp only [bind_tc_ok,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                core.convert.FromSame.from, spec_ok, TimeReply]
              rw [meaning.1]
              exact ⟨position, current, lower, prior,
                .weighted pairs values meaning.2.choose meaning.2.choose_spec⟩
            | Ok out =>
              obtain ⟨next, advance, next_value⟩ := spec_imp_exists
                (Std.Usize.add_spec (x := phase) (y := 1#usize) (by scalar_tac))
              have next_count : next.val = phase.val + 1 := by scalar_tac
              simp only [bind_tc_ok, advance, spec_ok]
              refine ⟨by omega, by omega, ?_, by omega⟩
              rw [next_count]
              apply accumulator_step initial current out (phaseTerm a0 a1 b0 b1) start phase.val
                prior (meaning.2 (by decide))
              simpa only [partial_zero, phase_weighted_value a0 a1 b0 b1 position pairs values] using meaning.1
  · have inactive : ¬phase < 2#usize := by simpa using inside
    have finished : phase.val = 2 := by omega
    simp only [free_surface.residual.time_pair_loop.body, if_neg inactive, spec_ok, TimeReply]
    simpa only [finished] using prior

theorem time_pair_loop_spec (a0 a1 b0 b1 : PhaseArray) (initial current : Signed)
    (start : Nat) (phase : Std.Usize) (lower : start ≤ phase.val) (upper : phase.val ≤ 2)
    (prior : Accumulator initial (phaseTerm a0 a1 b0 b1) start phase.val current) :
    free_surface.residual.time_pair_loop a0 a1 b0 b1 current phase ⦃ reply =>
      TimeReply a0 a1 b0 b1 initial start reply ⦄ := by
  unfold free_surface.residual.time_pair_loop
  apply loop.spec_decr_nat
    (measure := fun (state : Signed × Std.Usize) => 2 - state.2.val)
    (inv := fun (value, next) => start ≤ next.val ∧ next.val ≤ 2 ∧
      Accumulator initial (phaseTerm a0 a1 b0 b1) start next.val value)
    (post := fun reply => TimeReply a0 a1 b0 b1 initial start reply)
    (body := fun (value, next) => free_surface.residual.time_pair_loop.body a0 a1 b0 b1 value next)
    (x := (current, phase))
  · rintro ⟨value, next⟩ ⟨low, high, correct⟩
    apply spec_mono (time_pair_body_spec a0 a1 b0 b1 initial value start next low high correct)
    intro reply meaning
    cases reply with
    | done result => exact meaning
    | cont state =>
      rcases state with ⟨out, advanced⟩
      exact ⟨⟨meaning.1, meaning.2.1, meaning.2.2.1⟩, meaning.2.2.2⟩
  · exact ⟨lower, upper, prior⟩

theorem time_pair_spec (a0 a1 b0 b1 : PhaseArray) :
    free_surface.residual.time_pair a0 a1 b0 b1 ⦃ reply =>
      TimeReply a0 a1 b0 b1 free_surface.residual.arithmetic.Signed.ZERO 0 reply ⦄ :=
  time_pair_loop_spec a0 a1 b0 b1 _ _ 0 0#usize (by decide) (by decide)
    (accumulator_initial _ (phaseTerm a0 a1 b0 b1) 0)

theorem time_pair_success (a0 a1 b0 b1 : PhaseArray) (out : Signed)
    (actual : free_surface.residual.time_pair a0 a1 b0 b1 = ok (.Ok out)) :
    Canonical out ∧ signedValue out = timeNumerator a0 a1 b0 b1 := by
  have correct := time_pair_spec a0 a1 b0 b1
  rw [actual] at correct
  change Accumulator _ (phaseTerm a0 a1 b0 b1) 0 2 out at correct
  refine ⟨correct.2 (by decide), ?_⟩
  simpa only [partial_zero, signed_zero_value, zero_add, timeNumerator] using correct.1

theorem sum_magnitude_bound (term : Nat → Int) (bound count : Nat)
    (bounded : ∀ i < count, (term i).natAbs ≤ bound) :
    (∑ i ∈ Finset.range count, term i).natAbs ≤ count * bound := by
  calc
    _ ≤ ∑ i ∈ Finset.range count, (term i).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range count, bound :=
      Finset.sum_le_sum (fun i member => bounded i (Finset.mem_range.mp member))
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem moment_term_bound (a b : Stored) (boundA boundB : Nat)
    (boundedA : MagnitudeBound a boundA) (boundedB : MagnitudeBound b boundB) (first second : Nat) :
    (momentTerm a b first second).natAbs ≤ boundA * boundB * momentLcm := by
  simp only [momentTerm, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul (Nat.mul_le_mul (boundedA first) (boundedB second)) (Nat.div_le_self _ _)

theorem moment_row_bound (a b : Stored) (boundA boundB : Nat)
    (boundedA : MagnitudeBound a boundA) (boundedB : MagnitudeBound b boundB) (first : Nat) :
    (momentRow a b first).natAbs ≤ 12 * (boundA * boundB * momentLcm) :=
  sum_magnitude_bound _ _ _ (fun second _ => moment_term_bound a b boundA boundB boundedA boundedB first second)

theorem moment_numerator_bound (a b : Stored) (boundA boundB : Nat)
    (boundedA : MagnitudeBound a boundA) (boundedB : MagnitudeBound b boundB) :
    (momentNumerator a b).natAbs ≤ 144 * (boundA * boundB * momentLcm) := by
  have bounded := sum_magnitude_bound (momentRow a b) (12 * (boundA * boundB * momentLcm)) 12
    (fun first _ => moment_row_bound a b boundA boundB boundedA boundedB first)
  simpa only [momentNumerator, ← Nat.mul_assoc, show (12 : Nat) * 12 = 144 from rfl] using bounded

theorem pair_failure_capacity (a b : Stored) (boundA boundB : Nat)
    (boundedA : MagnitudeBound a boundA) (boundedB : MagnitudeBound b boundB)
    (failed : PairFailure a b free_surface.residual.arithmetic.Signed.ZERO 0) :
    capacity ≤ 144 * (boundA * boundB * momentLcm) := by
  obtain ⟨first, current, second, _, completed, low, high, failure⟩ := failed
  have product_bound : (rowProduct (stored a first) b second).natAbs ≤ boundA * boundB := by
    rw [rowProduct, ← coefficient_inside a first.val first.isLt, Int.natAbs_mul]
    exact Nat.mul_le_mul (boundedA first.val) (boundedB second)
  have term_bound (i : Nat) :
      (rowTerm first.val (stored a first) b i).natAbs ≤ boundA * boundB * momentLcm := by
    simpa only [rowTerm, rowProduct, ← coefficient_inside a first.val first.isLt, momentTerm] using
      moment_term_bound a b boundA boundB boundedA boundedB first.val i
  have current_bound : (signedValue current).natAbs ≤ first.val * (12 * (boundA * boundB * momentLcm)) := by
    rw [completed.1, partial_zero, signed_zero_value, zero_add]
    exact sum_magnitude_bound _ _ _
      (fun i _ => moment_row_bound a b boundA boundB boundedA boundedB i)
  have next_bound :
      (partialSum (signedValue current) (rowTerm first.val (stored a first) b) 0 (second + 1)).natAbs ≤
        144 * (boundA * boundB * momentLcm) := by
    rw [partial_zero]
    have triangle := Int.natAbs_add_le (signedValue current)
      (∑ i ∈ Finset.range (second + 1), rowTerm first.val (stored a first) b i)
    have suffix_bound := sum_magnitude_bound _ _ (second + 1) (fun i _ => term_bound i)
    have counts : first.val * 12 + (second + 1) ≤ 144 := by omega
    calc
      _ ≤ first.val * (12 * (boundA * boundB * momentLcm)) +
          (second + 1) * (boundA * boundB * momentLcm) := by omega
      _ = (first.val * 12 + (second + 1)) * (boundA * boundB * momentLcm) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ counts
  have base_le : boundA * boundB ≤ 144 * (boundA * boundB * momentLcm) := by
    have lcm_positive : 1 ≤ 144 * momentLcm := by decide
    nlinarith only [Nat.mul_le_mul_left (boundA * boundB) lcm_positive]
  have term_le : boundA * boundB * momentLcm ≤ 144 * (boundA * boundB * momentLcm) := by omega
  rcases failure with product_failed | term_failed | sum_failed
  · omega
  · have bounded := term_bound second
    omega
  · omega

theorem moment_pair_success_of_bound (a b : Stored) (boundA boundB : Nat)
    (boundedA : MagnitudeBound a boundA) (boundedB : MagnitudeBound b boundB)
    (fits : 144 * (boundA * boundB * momentLcm) < capacity) :
    ∃ out, free_surface.residual.moment_pair a b = ok (.Ok out) ∧
      Canonical out ∧ signedValue out = momentNumerator a b := by
  obtain ⟨reply, called, meaning⟩ := spec_imp_exists (moment_pair_spec a b)
  cases reply with
  | Ok out => exact ⟨out, called, moment_pair_success a b out called⟩
  | Err error =>
    have impossible := pair_failure_capacity a b boundA boundB boundedA boundedB meaning.2
    omega

theorem time_weights_bound (slot : Fin 4) : (arrayEntry timeWeights slot).val ≤ 6 := by
  fin_cases slot <;> norm_num [timeWeights, arrayEntry, Array.make]

theorem weighted_term_bound (pairs : PairArray) (weights : WeightArray) (boundP boundW : Nat)
    (pairs_bound : ∀ slot : Fin 4, (signedValue (arrayEntry pairs slot)).natAbs ≤ boundP)
    (weights_bound : ∀ slot : Fin 4, (arrayEntry weights slot).val ≤ boundW) (index : Nat) :
    (weightedTerm pairs weights index).natAbs ≤ boundP * boundW := by
  unfold weightedTerm
  split
  · simp only [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul (pairs_bound _) (weights_bound _)
  · exact Nat.zero_le _

theorem weighted_failure_capacity (pairs : PairArray) (weights : WeightArray) (initial : Signed)
    (boundP boundW boundI : Nat)
    (pairs_bound : ∀ slot : Fin 4, (signedValue (arrayEntry pairs slot)).natAbs ≤ boundP)
    (weights_bound : ∀ slot : Fin 4, (arrayEntry weights slot).val ≤ boundW)
    (initial_bound : (signedValue initial).natAbs ≤ boundI)
    (index : Nat) (failed : WeightedFailure pairs weights initial 0 index) :
    capacity ≤ boundI + 4 * (boundP * boundW) := by
  obtain ⟨_, small, failure⟩ := failed
  have term_bound := weighted_term_bound pairs weights boundP boundW pairs_bound weights_bound
  rcases failure with term_failed | sum_failed
  · have bounded := term_bound index
    omega
  · rw [partial_zero] at sum_failed
    have triangle := Int.natAbs_add_le (signedValue initial)
      (∑ i ∈ Finset.range (index + 1), weightedTerm pairs weights i)
    have sum_bound := sum_magnitude_bound _ _ (index + 1) (fun i _ => term_bound i)
    have counts : (index + 1) * (boundP * boundW) ≤ 4 * (boundP * boundW) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

theorem time_pair_refusal_stage (a0 a1 b0 b1 : PhaseArray) (error : Refusal)
    (actual : free_surface.residual.time_pair a0 a1 b0 b1 = ok (.Err error)) :
    error = .ArithmeticCapacity .Moment ∨ error = .ArithmeticCapacity .TimeIntegral := by
  have correct := time_pair_spec a0 a1 b0 b1
  rw [actual] at correct
  change ∃ (phase : Fin 2) (current : Signed), _ at correct
  obtain ⟨phase, current, _, _, failed⟩ := correct
  exact phase_failure_stage a0 a1 b0 b1 phase current error failed

theorem moment_row_body_total (first second : Std.Usize) (x initial : Signed) (b : Stored)
    (first_bound : first.val < 12) (second_bound : second.val ≤ 12) :
    ∃ reply, free_surface.residual.moment_row_loop.body first x b initial second = ok reply := by
  obtain ⟨reply, called, _⟩ := spec_imp_exists
    (moment_row_body_spec first x b initial initial second.val second first_bound (Nat.le_refl _) second_bound
      (accumulator_initial initial (rowTerm first.val x b) second.val))
  exact ⟨reply, called⟩

theorem moment_row_loop_total (first second : Std.Usize) (x initial : Signed) (b : Stored)
    (first_bound : first.val < 12) (second_bound : second.val ≤ 12) :
    ∃ reply, free_surface.residual.moment_row_loop first x b initial second = ok reply := by
  obtain ⟨reply, called, _⟩ := spec_imp_exists
    (moment_row_loop_spec first x b initial initial second.val second first_bound (Nat.le_refl _) second_bound
      (accumulator_initial initial (rowTerm first.val x b) second.val))
  exact ⟨reply, called⟩

theorem moment_pair_body_total (a b : Stored) (initial : Signed) (first : Std.Usize)
    (bounded : first.val ≤ 12) :
    ∃ reply, free_surface.residual.moment_pair_loop.body a b initial first = ok reply := by
  obtain ⟨reply, called, _⟩ := spec_imp_exists
    (moment_pair_body_spec a b initial initial first.val first (Nat.le_refl _) bounded
      (accumulator_initial initial (momentRow a b) first.val))
  exact ⟨reply, called⟩

theorem moment_pair_loop_total (a b : Stored) (initial : Signed) (first : Std.Usize)
    (bounded : first.val ≤ 12) :
    ∃ reply, free_surface.residual.moment_pair_loop a b initial first = ok reply := by
  obtain ⟨reply, called, _⟩ := spec_imp_exists
    (moment_pair_loop_spec a b initial initial first.val first (Nat.le_refl _) bounded
      (accumulator_initial initial (momentRow a b) first.val))
  exact ⟨reply, called⟩

theorem accumulate_time_pairs_body_total (pairs : PairArray) (weights : WeightArray)
    (initial : Signed) (index : Std.Usize) (bounded : index.val ≤ 4) :
    ∃ reply, free_surface.residual.accumulate_time_pairs_loop.body pairs weights initial index = ok reply := by
  obtain ⟨reply, called, _⟩ := spec_imp_exists
    (accumulate_time_pairs_body_spec pairs weights initial initial index.val index (Nat.le_refl _) bounded
      (accumulator_initial initial (weightedTerm pairs weights) index.val))
  exact ⟨reply, called⟩

theorem accumulate_time_pairs_loop_total (pairs : PairArray) (weights : WeightArray)
    (initial : Signed) (index : Std.Usize) (bounded : index.val ≤ 4) :
    ∃ reply, free_surface.residual.accumulate_time_pairs_loop pairs initial weights index = ok reply := by
  obtain ⟨reply, called, _⟩ := spec_imp_exists
    (accumulate_time_pairs_loop_spec pairs weights initial initial index.val index (Nat.le_refl _) bounded
      (accumulator_initial initial (weightedTerm pairs weights) index.val))
  exact ⟨reply, called⟩

theorem time_pair_body_total (a0 a1 b0 b1 : PhaseArray) (initial : Signed)
    (phase : Std.Usize) (bounded : phase.val ≤ 2) :
    ∃ reply, free_surface.residual.time_pair_loop.body a0 a1 b0 b1 initial phase = ok reply := by
  obtain ⟨reply, called, _⟩ := spec_imp_exists
    (time_pair_body_spec a0 a1 b0 b1 initial initial phase.val phase (Nat.le_refl _) bounded
      (accumulator_initial initial (phaseTerm a0 a1 b0 b1) phase.val))
  exact ⟨reply, called⟩

theorem time_pair_loop_total (a0 a1 b0 b1 : PhaseArray) (initial : Signed)
    (phase : Std.Usize) (bounded : phase.val ≤ 2) :
    ∃ reply, free_surface.residual.time_pair_loop a0 a1 b0 b1 initial phase = ok reply := by
  obtain ⟨reply, called, _⟩ := spec_imp_exists
    (time_pair_loop_spec a0 a1 b0 b1 initial initial phase.val phase (Nat.le_refl _) bounded
      (accumulator_initial initial (phaseTerm a0 a1 b0 b1) phase.val))
  exact ⟨reply, called⟩

end
end Navier.FreeSurface.ResidualMoment
