import Navier.Arithmetic.PolygonCellGuard
import Navier.Arithmetic.Observation

/-! Actual generated caller regressions for copied cells, absolute slots, strict contact, and paid errors. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.SourceProofs.Arithmetic.Signed
open Navier.SourceProofs.Arithmetic.AffineGuard
open Navier.SourceProofs.Arithmetic.PolygonCellGuard
open reference.operations reference.transport.periodic.audit.polygon
open reference.transport.periodic.audit.affine.time.guard

namespace Navier.SourceProofs.Arithmetic.PolygonCellGuardRegressions

set_option exponentiation.threshold 16384
set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

private def decoded (word : Std.U64) : binary64.Finite :=
  match binary64.Finite.from_bits word with
  | ok (some value) => value
  | _ => binary64.Finite.ZERO

private theorem decoded_spec (word : Std.U64) (finite_word : Word.exponent word < 2047) :
    binary64.Finite.from_bits word = ok (some (decoded word)) ∧ FiniteDecoded word (decoded word) := by
  obtain ⟨returned, called, sound⟩ := spec_imp_exists (finite_from_bits_spec word)
  cases returned with
  | none => omega
  | some value => exact ⟨by simp only [decoded, called], by simpa only [decoded, called] using sound⟩

private theorem decoded_validity (word : Std.U64) (finite_word : Word.exponent word < 2047) :
    MagnitudeValid (decoded word).magnitude := decoded_valid word _ (decoded_spec word finite_word).2

private theorem decoded_value (word : Std.U64) (finite_word : Word.exponent word < 2047) :
    finiteValue (decoded word) = wordValue word := by
  rw [finiteValue, decoded_signed word _ (decoded_spec word finite_word).2]
  rfl

private def stored (word : Std.U64) : FiniteBinary64 := ⟨word, decoded word⟩
private def threshold (word : Std.U64) : reference.observation.Threshold := ⟨word, decoded word⟩
private def zeroRadius : reference.history.AmountRadius := reference.Register.ZERO 132#usize
private def zeroDuration : reference.duration.Duration := ⟨0#u64, binary64.Finite.ZERO.magnitude⟩

private def repeated (word : Std.U64) (count : Nat) (bounded : count ≤ 64) : Slice FiniteBinary64 :=
  ⟨List.replicate count (stored word), by
    simp only [List.length_replicate]
    have max_large : 64 ≤ Std.Usize.max := by scalar_tac
    omega⟩

private def single (word : Std.U64) : Slice FiniteBinary64 := repeated word 1 (by decide)

private def makeBound (source : Slice FiniteBinary64) (slabs : Slice PolygonSlab)
    (radii : Array reference.history.AmountRadius 8#usize) : PolygonBound :=
  ⟨source, Array.repeat 2#usize 0#u64, slabs, zeroRadius,
    Array.repeat 8#usize zeroRadius, radii, Array.repeat 8#usize (reference.Register.ZERO 34#usize)⟩

private def twoRadii (first last : reference.history.AmountRadius) :
    Array reference.history.AmountRadius 8#usize :=
  Array.make 8#usize [first, last, zeroRadius, zeroRadius, zeroRadius, zeroRadius, zeroRadius, zeroRadius]

private def twoBound (source first last : Std.U64) (radius0 radius1 : reference.history.AmountRadius) :
    PolygonBound :=
  makeBound (single source)
    ⟨[⟨zeroDuration, single first⟩, ⟨zeroDuration, single last⟩], by
      simp only [List.length_cons, List.length_nil]; scalar_tac⟩
    (twoRadii radius0 radius1)

private theorem repeated_cell (word : Std.U64) (count : Nat) (bounded : count ≤ 64)
    (index : Nat) (inside : index < count) : cellAt (repeated word count bounded) index = stored word := by
  simp only [cellAt, repeated, List.getElem?_replicate, if_pos inside, Option.getD_some]

private theorem repeated_read (word : Std.U64) (count : Nat) (bounded : count ≤ 64)
    (cell : Std.Usize) (inside : cell.val < count) :
    Slice.index_usize (repeated word count bounded) cell = ok (stored word) := by
  simpa only [repeated_cell word count bounded cell.val inside] using
    read_cell (repeated word count bounded) cell (by simpa only [repeated, List.length_replicate] using inside)

private theorem zero_radius_value : radiusValue zeroRadius = 0 := by
  have zero : denote zeroRadius = 0 := by
    simpa [zeroRadius, denote, reference.Register.ZERO] using
      Tolerance.value_repeat_zero (N := 132#usize) 132 (Nat.le_refl _)
  simp only [radiusValue, zero, Nat.cast_zero, zero_div]

private theorem zero_value : wordValue 0#u64 = 0 := by
  norm_num [wordValue, signedWord, Word.magnitude, Word.exponent, Word.fraction]

private theorem negative_zero_value : wordValue 9223372036854775808#u64 = 0 := by
  norm_num [wordValue, signedWord, Word.magnitude, Word.exponent, Word.fraction]

private theorem unit_magnitude : Word.magnitude 4607182418800017408#u64 = 2 ^ 1074 := by
  have exponent : Word.exponent 4607182418800017408#u64 = 1023 := by decide
  have fraction : Word.fraction 4607182418800017408#u64 = 0 := by decide
  simp only [Word.magnitude, exponent, show 1023 ≠ 0 from by decide, ↓reduceIte, fraction, Nat.add_zero]
  rw [← pow_add]

private theorem unit_value : wordValue 4607182418800017408#u64 = 1 := by
  have sign : (4607182418800017408#u64).val / 2 ^ 63 = 0 := rfl
  simp only [wordValue, signedWord, sign, ↓reduceIte, unit_magnitude, Nat.cast_pow, Nat.cast_ofNat,
    Int.cast_pow, Int.cast_ofNat]
  exact div_self (by positivity : (2 : ℝ) ^ 1074 ≠ 0)

private theorem two_value : wordValue 4611686018427387904#u64 = 2 := by
  norm_num [wordValue, signedWord, Word.magnitude, Word.exponent, Word.fraction]

private theorem subnormal_value : wordValue 1#u64 = 1 / 2 ^ 1074 := by
  norm_num [wordValue, signedWord, Word.magnitude, Word.exponent, Word.fraction]

private theorem physical_unit_radius : ∃ radius : reference.history.AmountRadius, radiusValue radius = 1 := by
  obtain ⟨radius, _, numeric⟩ := spec_imp_exists (Observation.scaled_magnitude_spec
    4607182418800017408#u64 (decoded 4607182418800017408#u64) (decoded_spec _ (by decide)).2)
  rw [unit_magnitude, ← pow_add] at numeric
  change denote radius = 2 ^ 4297 at numeric
  refine ⟨radius, ?_⟩
  have real_value : (denote radius : ℝ) = (2 : ℝ) ^ 4297 := by exact_mod_cast numeric
  rw [radiusValue, real_value, div_self (by positivity)]

private theorem pair_true (first last_word threshold_word : Std.U64) (last : Slice FiniteBinary64)
    (radii : Array reference.history.AmountRadius 8#usize) (slab cell : Std.Usize)
    (radius : reference.history.AmountRadius)
    (first_valid : Word.exponent first < 2047) (last_valid : Word.exponent last_word < 2047)
    (threshold_valid : Word.exponent threshold_word < 2047)
    (last_read : Slice.index_usize last cell = ok (stored last_word))
    (radius_read : Array.index_usize radii slab = ok radius)
    (strict : max (wordValue first) (wordValue last_word) + radiusValue radius < wordValue threshold_word) :
    slab_cell_below (stored first) last radii slab cell (decoded threshold_word) = ok (.Ok true) := by
  apply slab_success_equation (stored first) (stored last_word) last radii slab cell (decoded threshold_word)
    (decoded first) (decoded last_word) radius true
    (AffineFiniteGuard.decoded_some_eq _ .Source cell _ (decoded_spec first first_valid).1) last_read
    (AffineFiniteGuard.decoded_some_eq _ .Source cell _ (decoded_spec last_word last_valid).1) radius_read
  apply (PolygonEndpointGuard.endpoints_true_iff _ _ _ _
    (decoded_validity _ first_valid) (decoded_validity _ last_valid) (decoded_validity _ threshold_valid)).mpr
  simpa only [decoded_value _ first_valid, decoded_value _ last_valid, decoded_value _ threshold_valid] using strict

private theorem pair_false (first last_word threshold_word : Std.U64) (last : Slice FiniteBinary64)
    (radii : Array reference.history.AmountRadius 8#usize) (slab cell : Std.Usize)
    (radius : reference.history.AmountRadius)
    (first_valid : Word.exponent first < 2047) (last_valid : Word.exponent last_word < 2047)
    (threshold_valid : Word.exponent threshold_word < 2047)
    (last_read : Slice.index_usize last cell = ok (stored last_word))
    (radius_read : Array.index_usize radii slab = ok radius)
    (unresolved : wordValue threshold_word ≤ max (wordValue first) (wordValue last_word) + radiusValue radius) :
    slab_cell_below (stored first) last radii slab cell (decoded threshold_word) = ok (.Ok false) := by
  apply slab_success_equation (stored first) (stored last_word) last radii slab cell (decoded threshold_word)
    (decoded first) (decoded last_word) radius false
    (AffineFiniteGuard.decoded_some_eq _ .Source cell _ (decoded_spec first first_valid).1) last_read
    (AffineFiniteGuard.decoded_some_eq _ .Source cell _ (decoded_spec last_word last_valid).1) radius_read
  apply (PolygonEndpointGuard.endpoints_false_iff _ _ _ _
    (decoded_validity _ first_valid) (decoded_validity _ last_valid) (decoded_validity _ threshold_valid)).mpr
  simpa only [decoded_value _ first_valid, decoded_value _ last_valid, decoded_value _ threshold_valid] using unresolved

private theorem single_read (word : Std.U64) : Slice.index_usize (single word) 0#usize = ok (stored word) :=
  repeated_read word 1 (by decide) 0#usize (by decide)

private theorem slot0 (first last : reference.history.AmountRadius) :
    Array.index_usize (twoRadii first last) 0#usize = ok first := by
  have exact_slot : radiusAt (twoRadii first last) (0#usize).val = first := rfl
  simpa only [exact_slot] using read_radius (twoRadii first last) 0#usize (by decide)

private theorem slot1 (first last : reference.history.AmountRadius) :
    Array.index_usize (twoRadii first last) 1#usize = ok last := by
  have exact_slot : radiusAt (twoRadii first last) (1#usize).val = last := rfl
  simpa only [exact_slot] using read_radius (twoRadii first last) 1#usize (by decide)

private theorem increment_call (first last : Std.Usize) (successor : last.val = first.val + 1) :
    first + 1#usize = ok last := by
  obtain ⟨next, called, numeric⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := first) (y := 1#usize) (by scalar_tac))
  have same : next = last := by scalar_tac
  simpa only [same] using called

/-- The second slab sees the previous endpoint 1, so radius 1 causes contact at threshold 2. -/
theorem differing_consecutive_endpoints : ∃ radius : reference.history.AmountRadius,
    radiusValue radius = 1 ∧
    PolygonBound.cell_guard_from (twoBound 0#u64 4607182418800017408#u64 0#u64 zeroRadius radius)
      0#usize (stored 0#u64) 0#usize (decoded 4611686018427387904#u64) = ok (.Ok (some 1#usize)) ∧
    slab_cell_below (stored 0#u64) (single 0#u64) (twoRadii zeroRadius radius) 1#usize 0#usize
      (decoded 4611686018427387904#u64) = ok (.Ok true) := by
  obtain ⟨radius, radius_value⟩ := physical_unit_radius
  have first_call := pair_true 0#u64 4607182418800017408#u64 4611686018427387904#u64
    (single 4607182418800017408#u64) (twoRadii zeroRadius radius) 0#usize 0#usize zeroRadius
    (by decide) (by decide) (by decide) (single_read _) (slot0 _ _) (by
      rw [zero_value, unit_value, zero_radius_value, two_value]; norm_num)
  have last_call := pair_false 4607182418800017408#u64 0#u64 4611686018427387904#u64
    (single 0#u64) (twoRadii zeroRadius radius) 1#usize 0#usize radius
    (by decide) (by decide) (by decide) (single_read _) (slot1 _ _) (by
      rw [unit_value, zero_value, radius_value, two_value]; norm_num)
  let fixture := twoBound 0#u64 4607182418800017408#u64 0#u64 zeroRadius radius
  have read0 : Slice.index_usize fixture.slabs 0#usize =
      ok ⟨zeroDuration, single 4607182418800017408#u64⟩ :=
    read_slab fixture 0#usize (by change 0 < 2; decide)
  have read1 : Slice.index_usize fixture.slabs 1#usize = ok ⟨zeroDuration, single 0#u64⟩ :=
    read_slab fixture 1#usize (by change 1 < 2; decide)
  have inside0 : ¬0#usize ≥ Slice.len fixture.slabs := by change ¬0#usize ≥ 2#usize; decide
  have inside1 : ¬1#usize ≥ Slice.len fixture.slabs := by change ¬1#usize ≥ 2#usize; decide
  refine ⟨radius, radius_value, ?_, ?_⟩
  · change PolygonBound.cell_guard_from fixture 0#usize (stored 0#u64) 0#usize
      (decoded 4611686018427387904#u64) = _
    rw [suffix_next fixture 0#usize 1#usize 0#usize (stored 0#u64) (stored 4607182418800017408#u64)
      (decoded 4611686018427387904#u64) ⟨zeroDuration, single 4607182418800017408#u64⟩
      inside0 read0 first_call (increment_call _ _ rfl) (single_read _)]
    exact suffix_unresolved fixture 1#usize 0#usize (stored 4607182418800017408#u64)
      (decoded 4611686018427387904#u64) ⟨zeroDuration, single 0#u64⟩ inside1 read1 last_call
  · exact pair_true 0#u64 0#u64 4611686018427387904#u64 (single 0#u64)
      (twoRadii zeroRadius radius) 1#usize 0#usize radius (by decide) (by decide) (by decide)
      (single_read _) (slot1 _ _) (by rw [zero_value, radius_value, two_value]; norm_num)

/-- A later radius is never read after the first slab reaches strict contact. -/
theorem later_radius_preserves_earlier_stop (later : reference.history.AmountRadius) :
    PolygonBound.cell_guard_from (twoBound 0#u64 4607182418800017408#u64 0#u64 zeroRadius later)
      0#usize (stored 0#u64) 0#usize (decoded 4607182418800017408#u64) = ok (.Ok (some 0#usize)) := by
  let fixture := twoBound 0#u64 4607182418800017408#u64 0#u64 zeroRadius later
  have read0 : Slice.index_usize fixture.slabs 0#usize =
      ok ⟨zeroDuration, single 4607182418800017408#u64⟩ :=
    read_slab fixture 0#usize (by change 0 < 2; decide)
  apply suffix_unresolved fixture 0#usize 0#usize (stored 0#u64) (decoded 4607182418800017408#u64)
    ⟨zeroDuration, single 4607182418800017408#u64⟩ (by change ¬0#usize ≥ 2#usize; decide) read0
  exact pair_false 0#u64 4607182418800017408#u64 4607182418800017408#u64
    (single 4607182418800017408#u64) (twoRadii zeroRadius later) 0#usize 0#usize zeroRadius
    (by decide) (by decide) (by decide) (single_read _) (slot0 _ _) (by
      rw [zero_value, unit_value, zero_radius_value]; norm_num)


private theorem first_contact_decision (last_word : Std.U64) (later : reference.history.AmountRadius) :
    PolygonBound.cell_guard_decision (twoBound 0#u64 4607182418800017408#u64 last_word zeroRadius later)
      0#usize (threshold 4607182418800017408#u64) = ok (.Ok (some 0#usize)) := by
  let fixture := twoBound 0#u64 4607182418800017408#u64 last_word zeroRadius later
  have source_cell : cellAt fixture.source (0#usize).val = stored 0#u64 :=
    repeated_cell 0#u64 1 (by decide) 0 (by decide)
  rw [decision_suffix fixture 0#usize (threshold 4607182418800017408#u64)
    (decoded 4607182418800017408#u64) (by change ¬0#usize ≥ 1#usize; decide)
    (AffineFiniteGuard.decoded_some_eq _ .Threshold 0#usize _ (decoded_spec _ (by decide)).1)
    (read_cell fixture.source 0#usize (by change 0 < 1; decide)), source_cell]
  apply suffix_unresolved fixture 0#usize 0#usize (stored 0#u64) (decoded 4607182418800017408#u64)
    ⟨zeroDuration, single 4607182418800017408#u64⟩ (by change ¬0#usize ≥ 2#usize; decide)
    (read_slab fixture 0#usize (by change 0 < 2; decide))
  exact pair_false 0#u64 4607182418800017408#u64 4607182418800017408#u64
    (single 4607182418800017408#u64) (twoRadii zeroRadius later) 0#usize 0#usize zeroRadius
    (by decide) (by decide) (by decide) (single_read _) (slot0 _ _) (by
      rw [zero_value, unit_value, zero_radius_value]; norm_num)

/-- The later nonfinite endpoint is skipped after the earliest unresolved slab. -/
theorem first_unresolved_before_later_nonfinite (later : reference.history.AmountRadius) :
    PolygonBound.check_cell_guard
      (twoBound 0#u64 4607182418800017408#u64 9218868437227405312#u64 zeroRadius later)
      0#usize (threshold 4607182418800017408#u64) ⟨1#usize⟩ =
      ok (.Ok (reportOf (twoBound 0#u64 4607182418800017408#u64 9218868437227405312#u64 zeroRadius later)
        0#usize (threshold 4607182418800017408#u64) (some 0#usize)), ⟨0#usize⟩) :=
  check_success_equation _ _ _ _ _ _
    ((GuardBudgets.cell_charge_success_iff _ _).mpr (by decide)) (first_contact_decision _ later)

/-- Equality in the first endpoint comparison is unresolved even when the last endpoint is smaller. -/
theorem strict_equality_unresolved :
    slab_cell_below (stored 4607182418800017408#u64) (single 0#u64)
      (twoRadii zeroRadius zeroRadius) 0#usize 0#usize (decoded 4607182418800017408#u64) = ok (.Ok false) :=
  pair_false 4607182418800017408#u64 0#u64 4607182418800017408#u64 (single 0#u64)
    (twoRadii zeroRadius zeroRadius) 0#usize 0#usize zeroRadius
    (by decide) (by decide) (by decide) (single_read _) (slot0 _ _)
    (by rw [unit_value, zero_value, zero_radius_value]; norm_num)

private theorem zero_chain_decision (source_word threshold_word : Std.U64)
    (source_valid : Word.exponent source_word < 2047)
    (threshold_valid : Word.exponent threshold_word < 2047)
    (source_value : wordValue source_word = 0) (threshold_positive : 0 < wordValue threshold_word) :
    PolygonBound.cell_guard_decision (twoBound source_word 0#u64 0#u64 zeroRadius zeroRadius)
      0#usize (threshold threshold_word) = ok (.Ok none) := by
  let fixture := twoBound source_word 0#u64 0#u64 zeroRadius zeroRadius
  have source_cell : cellAt fixture.source (0#usize).val = stored source_word :=
    repeated_cell source_word 1 (by decide) 0 (by decide)
  have first_call := pair_true source_word 0#u64 threshold_word (single 0#u64)
    (twoRadii zeroRadius zeroRadius) 0#usize 0#usize zeroRadius source_valid (by decide) threshold_valid
    (single_read _) (slot0 _ _) (by rw [source_value, zero_value, zero_radius_value]; simpa only [max_self, zero_add] using threshold_positive)
  have last_call := pair_true 0#u64 0#u64 threshold_word (single 0#u64)
    (twoRadii zeroRadius zeroRadius) 1#usize 0#usize zeroRadius (by decide) (by decide) threshold_valid
    (single_read _) (slot1 _ _) (by rw [zero_value, zero_radius_value]; simpa only [max_self, zero_add] using threshold_positive)
  rw [decision_suffix fixture 0#usize (threshold threshold_word) (decoded threshold_word)
    (by change ¬0#usize ≥ 1#usize; decide)
    (AffineFiniteGuard.decoded_some_eq _ .Threshold 0#usize _ (decoded_spec _ threshold_valid).1)
    (read_cell fixture.source 0#usize (by change 0 < 1; decide)), source_cell]
  rw [suffix_next fixture 0#usize 1#usize 0#usize (stored source_word) (stored 0#u64)
    (decoded threshold_word) ⟨zeroDuration, single 0#u64⟩ (by change ¬0#usize ≥ 2#usize; decide)
    (read_slab fixture 0#usize (by change 0 < 2; decide)) first_call (increment_call _ _ rfl) (single_read _)]
  rw [suffix_next fixture 1#usize 2#usize 0#usize (stored 0#u64) (stored 0#u64)
    (decoded threshold_word) ⟨zeroDuration, single 0#u64⟩ (by change ¬1#usize ≥ 2#usize; decide)
    (read_slab fixture 1#usize (by change 1 < 2; decide)) last_call (increment_call _ _ rfl) (single_read _)]
  exact suffix_terminal fixture 2#usize 0#usize (stored 0#u64) (decoded threshold_word)
    (by change 2#usize ≥ 2#usize; decide)

/-- Signed zero is admitted and the least positive subnormal remains strictly above every captured zero. -/
theorem signed_zero_subnormal :
    PolygonBound.check_cell_guard (twoBound 9223372036854775808#u64 0#u64 0#u64 zeroRadius zeroRadius)
      0#usize (threshold 1#u64) ⟨1#usize⟩ =
      ok (.Ok (reportOf (twoBound 9223372036854775808#u64 0#u64 0#u64 zeroRadius zeroRadius)
        0#usize (threshold 1#u64) none), ⟨0#usize⟩) := by
  apply check_success_equation _ _ _ _ _ _
    ((GuardBudgets.cell_charge_success_iff _ _).mpr (by decide))
  exact zero_chain_decision 9223372036854775808#u64 1#u64 (by decide) (by decide)
    negative_zero_value (by rw [subnormal_value]; positivity)

/-- Bounds win before nonfinite admission, and the paid error leaves the next attempt exhausted. -/
theorem paid_error_then_exhaustion :
    PolygonBound.check_cell_guard
      (twoBound 9218868437227405312#u64 9218868437227405312#u64 9218868437227405312#u64 zeroRadius zeroRadius)
      1#usize (threshold 9218868437227405312#u64) ⟨1#usize⟩ =
      ok (.Err (.Cell 1#usize 1#usize), ⟨0#usize⟩) ∧
    PolygonBound.check_cell_guard
      (twoBound 9218868437227405312#u64 9218868437227405312#u64 9218868437227405312#u64 zeroRadius zeroRadius)
      1#usize (threshold 9218868437227405312#u64) ⟨0#usize⟩ =
      ok (.Err .Exhausted, ⟨0#usize⟩) := by
  apply PolygonCellGuard.paid_error_then_exhaustion
  exact decision_bounds_refusal _ _ _ (by change 1#usize ≥ 1#usize; decide)

theorem threshold_before_source :
    PolygonBound.check_cell_guard
      (twoBound 9218868437227405312#u64 9218868437227405312#u64 9218868437227405312#u64 zeroRadius zeroRadius)
      0#usize (threshold 9218868437227405312#u64) ⟨1#usize⟩ =
      ok (.Err (.Nonfinite .Threshold 0#usize), ⟨0#usize⟩) := by
  apply check_refusal _ _ _ _ _ _ ((GuardBudgets.cell_charge_success_iff _ _).mpr (by decide))
  exact decision_threshold_refusal _ _ _ _ (by change ¬0#usize ≥ 1#usize; decide)
    (AffineFiniteGuard.finite_refused _ .Threshold 0#usize (by decide))

/-- All five public observers return the exact original report values after the paid caller succeeds. -/
theorem original_report_observers :
    let fixture := twoBound 0#u64 0#u64 0#u64 zeroRadius zeroRadius
    let report := reportOf fixture 0#usize (threshold 4607182418800017408#u64) none
    PolygonBound.check_cell_guard fixture 0#usize (threshold 4607182418800017408#u64) ⟨2#usize⟩ =
      ok (.Ok report, ⟨1#usize⟩) ∧
    PolygonCellGuard.impl.bound report = ok fixture ∧
    PolygonCellGuard.impl.cell report = ok 0#usize ∧
    PolygonCellGuard.impl.threshold report = ok (threshold 4607182418800017408#u64) ∧
    PolygonCellGuard.impl.conclusion report = ok .StrictlyBelow ∧
    PolygonCellGuard.unresolved_slab report = ok none := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  apply check_success_equation _ _ _ _ _ _
    ((GuardBudgets.cell_charge_success_iff _ _).mpr (by decide))
  exact zero_chain_decision 0#u64 4607182418800017408#u64 (by decide) (by decide) zero_value
    (by rw [unit_value]; norm_num)


private def zeroSlab : PolygonSlab := ⟨zeroDuration, repeated 0#u64 64 (by decide)⟩
private def unitSlab : PolygonSlab := ⟨zeroDuration, repeated 4607182418800017408#u64 64 (by decide)⟩
private def eightBound : PolygonBound :=
  makeBound (repeated 0#u64 64 (by decide))
    ⟨[zeroSlab, zeroSlab, zeroSlab, zeroSlab, zeroSlab, zeroSlab, zeroSlab, unitSlab], by
      simp only [List.length_cons, List.length_nil]; scalar_tac⟩
    (Array.repeat 8#usize zeroRadius)

private theorem all_zero_slot (slab : Std.Usize) (inside : slab.val < 8) :
    Array.index_usize (Array.repeat 8#usize zeroRadius) slab = ok zeroRadius := by
  have exact_slot : radiusAt (Array.repeat 8#usize zeroRadius) slab.val = zeroRadius := by
    simp only [radiusAt, Array.repeat_val, show (8#usize).val = 8 from rfl,
      List.getElem?_replicate, if_pos inside, Option.getD_some]
  simpa only [exact_slot] using read_radius (Array.repeat 8#usize zeroRadius) slab inside

private theorem zero_slab_call (slab : Std.Usize) (inside : slab.val < 8) :
    slab_cell_below (stored 0#u64) zeroSlab.endpoint (Array.repeat 8#usize zeroRadius)
      slab 63#usize (decoded 4607182418800017408#u64) = ok (.Ok true) :=
  pair_true 0#u64 0#u64 4607182418800017408#u64 (repeated 0#u64 64 (by decide))
    (Array.repeat 8#usize zeroRadius) slab 63#usize zeroRadius (by decide) (by decide) (by decide)
    (repeated_read _ 64 (by decide) 63#usize (by decide)) (all_zero_slot slab inside)
    (by rw [zero_value, zero_radius_value, unit_value]; norm_num)

private theorem eight_decision : PolygonBound.cell_guard_decision eightBound 63#usize
    (threshold 4607182418800017408#u64) = ok (.Ok (some 7#usize)) := by
  have source_cell : cellAt eightBound.source (63#usize).val = stored 0#u64 :=
    repeated_cell 0#u64 64 (by decide) 63 (by decide)
  rw [decision_suffix eightBound 63#usize (threshold 4607182418800017408#u64)
    (decoded 4607182418800017408#u64) (by change ¬63#usize ≥ 64#usize; decide)
    (AffineFiniteGuard.decoded_some_eq _ .Threshold 63#usize _ (decoded_spec _ (by decide)).1)
    (read_cell eightBound.source 63#usize (by change 63 < 64; decide)), source_cell]
  rw [suffix_next eightBound 0#usize 1#usize 63#usize (stored 0#u64) (stored 0#u64)
    (decoded 4607182418800017408#u64) zeroSlab (by change ¬0#usize ≥ 8#usize; decide)
    (read_slab eightBound 0#usize (by change 0 < 8; decide))
    (zero_slab_call 0#usize (by decide)) (increment_call _ _ rfl)
    (repeated_read _ 64 (by decide) 63#usize (by decide))]
  rw [suffix_next eightBound 1#usize 2#usize 63#usize (stored 0#u64) (stored 0#u64)
    (decoded 4607182418800017408#u64) zeroSlab (by change ¬1#usize ≥ 8#usize; decide)
    (read_slab eightBound 1#usize (by change 1 < 8; decide))
    (zero_slab_call 1#usize (by decide)) (increment_call _ _ rfl)
    (repeated_read _ 64 (by decide) 63#usize (by decide))]
  rw [suffix_next eightBound 2#usize 3#usize 63#usize (stored 0#u64) (stored 0#u64)
    (decoded 4607182418800017408#u64) zeroSlab (by change ¬2#usize ≥ 8#usize; decide)
    (read_slab eightBound 2#usize (by change 2 < 8; decide))
    (zero_slab_call 2#usize (by decide)) (increment_call _ _ rfl)
    (repeated_read _ 64 (by decide) 63#usize (by decide))]
  rw [suffix_next eightBound 3#usize 4#usize 63#usize (stored 0#u64) (stored 0#u64)
    (decoded 4607182418800017408#u64) zeroSlab (by change ¬3#usize ≥ 8#usize; decide)
    (read_slab eightBound 3#usize (by change 3 < 8; decide))
    (zero_slab_call 3#usize (by decide)) (increment_call _ _ rfl)
    (repeated_read _ 64 (by decide) 63#usize (by decide))]
  rw [suffix_next eightBound 4#usize 5#usize 63#usize (stored 0#u64) (stored 0#u64)
    (decoded 4607182418800017408#u64) zeroSlab (by change ¬4#usize ≥ 8#usize; decide)
    (read_slab eightBound 4#usize (by change 4 < 8; decide))
    (zero_slab_call 4#usize (by decide)) (increment_call _ _ rfl)
    (repeated_read _ 64 (by decide) 63#usize (by decide))]
  rw [suffix_next eightBound 5#usize 6#usize 63#usize (stored 0#u64) (stored 0#u64)
    (decoded 4607182418800017408#u64) zeroSlab (by change ¬5#usize ≥ 8#usize; decide)
    (read_slab eightBound 5#usize (by change 5 < 8; decide))
    (zero_slab_call 5#usize (by decide)) (increment_call _ _ rfl)
    (repeated_read _ 64 (by decide) 63#usize (by decide))]
  rw [suffix_next eightBound 6#usize 7#usize 63#usize (stored 0#u64) (stored 0#u64)
    (decoded 4607182418800017408#u64) zeroSlab (by change ¬6#usize ≥ 8#usize; decide)
    (read_slab eightBound 6#usize (by change 6 < 8; decide))
    (zero_slab_call 6#usize (by decide)) (increment_call _ _ rfl)
    (repeated_read _ 64 (by decide) 63#usize (by decide))]
  apply suffix_unresolved eightBound 7#usize 63#usize (stored 0#u64) (decoded 4607182418800017408#u64)
    unitSlab (by change ¬7#usize ≥ 8#usize; decide) (read_slab eightBound 7#usize (by change 7 < 8; decide))
  exact pair_false 0#u64 4607182418800017408#u64 4607182418800017408#u64
    (repeated 4607182418800017408#u64 64 (by decide)) (Array.repeat 8#usize zeroRadius)
    7#usize 63#usize zeroRadius (by decide) (by decide) (by decide)
    (repeated_read _ 64 (by decide) 63#usize (by decide)) (all_zero_slot 7#usize (by decide))
    (by rw [zero_value, unit_value, zero_radius_value]; norm_num)

/-- The complete paid guard reaches the final admitted slab and cell and returns absolute slot 7. -/
theorem slab_seven_cell_sixty_three : Admitted eightBound ∧
    PolygonBound.check_cell_guard eightBound 63#usize (threshold 4607182418800017408#u64) ⟨1#usize⟩ =
      ok (.Ok (reportOf eightBound 63#usize (threshold 4607182418800017408#u64) (some 7#usize)), ⟨0#usize⟩) := by
  constructor
  · refine ⟨by decide, by decide, by decide, ?_⟩
    intro index inside
    change index < 8 at inside
    interval_cases index <;> rfl
  · exact check_success_equation _ _ _ _ _ _
      ((GuardBudgets.cell_charge_success_iff _ _).mpr (by decide)) eight_decision

end Navier.SourceProofs.Arithmetic.PolygonCellGuardRegressions

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuardRegressions.differing_consecutive_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuardRegressions.differing_consecutive_endpoints

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuardRegressions.later_radius_preserves_earlier_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuardRegressions.later_radius_preserves_earlier_stop

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuardRegressions.first_unresolved_before_later_nonfinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuardRegressions.first_unresolved_before_later_nonfinite

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuardRegressions.strict_equality_unresolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuardRegressions.strict_equality_unresolved

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuardRegressions.signed_zero_subnormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuardRegressions.signed_zero_subnormal

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuardRegressions.paid_error_then_exhaustion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuardRegressions.paid_error_then_exhaustion

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuardRegressions.threshold_before_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuardRegressions.threshold_before_source

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuardRegressions.original_report_observers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuardRegressions.original_report_observers

/-- info: 'Navier.SourceProofs.Arithmetic.PolygonCellGuardRegressions.slab_seven_cell_sixty_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.PolygonCellGuardRegressions.slab_seven_cell_sixty_three
