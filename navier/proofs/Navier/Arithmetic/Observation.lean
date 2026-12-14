import Navier.Arithmetic.EndpointLimit
import Navier.Arithmetic.Signed
import Navier.Endpoint.Threshold

/-! Source-backed finite threshold comparisons and conditional window soundness. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.FiniteDecoding
open Navier.SourceProofs.Arithmetic.DecodedProduct
open reference.observation
open reference.transport.periodic.audit.affine.time.endpoint.limit

namespace Navier.SourceProofs.Arithmetic.Observation

set_option exponentiation.threshold 16384
set_option maxRecDepth 8192

def Valid (threshold : Threshold) : Prop := FiniteDecoded threshold.bits threshold.decoded

def latticeWord (word : Std.U64) : Int := Signed.signedWord word * 2 ^ 3223

def WindowOutcomes (center threshold : Int) (radius : Nat) (decision : ThresholdDecision) : Prop :=
  (decision = .Below ↔ center + (radius : Int) < threshold) ∧
  (decision = .AtOrAbove ↔ threshold ≤ center - (radius : Int)) ∧
  (decision = .Unresolved ↔ center - (radius : Int) < threshold ∧ threshold ≤ center + (radius : Int))

theorem from_bits_spec (word : Std.U64) :
    Threshold.from_bits word ⦃ returned =>
      match returned with
      | .Ok threshold => threshold.bits = word ∧ Valid threshold
      | .Err .Nonfinite => Word.exponent word = 2047 ⦄ := by
  obtain ⟨decoded, called, classified⟩ := spec_imp_exists (finite_from_bits_spec word)
  unfold Threshold.from_bits
  rw [called, bind_tc_ok]
  cases decoded <;> simp only [spec_ok, Valid]
  · exact classified
  · exact ⟨trivial, classified⟩

theorem admitted (word : Std.U64) (finite : Word.exponent word < 2047) :
    ∃ threshold, Threshold.from_bits word = ok (.Ok threshold) ∧
      threshold.bits = word ∧ Valid threshold := by
  obtain ⟨returned, called, classified⟩ := spec_imp_exists (from_bits_spec word)
  cases returned with
  | Ok threshold => exact ⟨threshold, called, classified⟩
  | Err error => cases error; omega

theorem refused (word : Std.U64) (nonfinite : Word.exponent word = 2047) :
    Threshold.from_bits word = ok (.Err .Nonfinite) := by
  simp only [Threshold.from_bits, finite_nonfinite word nonfinite, bind_tc_ok]

theorem to_bits_spec (threshold : Threshold) : Threshold.to_bits threshold = ok threshold.bits := rfl

theorem admitted_round_trip (word : Std.U64) (threshold : Threshold)
    (called : Threshold.from_bits word = ok (.Ok threshold)) :
    Threshold.to_bits threshold = ok word ∧ Valid threshold := by
  have classified := from_bits_spec word
  simp only [called, spec_ok] at classified
  exact ⟨by rw [to_bits_spec, classified.1], classified.2⟩

theorem placement_bounds (word : Std.U64) (decoded : binary64.Finite)
    (valid : FiniteDecoded word decoded) :
    decoded.magnitude.shift.val + 3223 ≤ 5268 ∧
      (decoded.magnitude.shift.val + 3223) / 64 + 1 < 132 ∧
      (decoded.magnitude.shift.val + 3223) % 64 < 64 := by
  have bounded := (decoded_valid word decoded valid).2
  omega

theorem scaled_magnitude_spec (word : Std.U64) (decoded : binary64.Finite)
    (valid : FiniteDecoded word decoded) :
    reference.observation.scaled_magnitude decoded ⦃ returned =>
      denote returned = Word.magnitude word * 2 ^ 3223 ⦄ := by
  let limit : EndpointLimit := ⟨unsigned word, decoded.magnitude⟩
  have admitted : EndpointLimits.Valid limit := valid.1
  have shared : reference.observation.scaled_magnitude decoded = EndpointLimit.threshold limit := by
    unfold reference.observation.scaled_magnitude EndpointLimit.threshold
    simp only [binary64.Finite.impl.magnitude, bind_tc_ok, limit]
  rw [shared]
  simpa only [limit, unsigned_magnitude] using EndpointLimits.threshold_spec limit admitted

theorem scaled_magnitude_bound (word : Std.U64) (decoded : binary64.Finite)
    (valid : FiniteDecoded word decoded) : Word.magnitude word * 2 ^ 3223 < 2 ^ 5321 := by
  have bounded : Word.magnitude word < 2 ^ 2098 := by
    rw [← decoded_magnitude word decoded valid]
    exact magnitude_bound decoded.magnitude (decoded_valid word decoded valid)
  calc
    _ < 2 ^ 2098 * 2 ^ 3223 := Nat.mul_lt_mul_of_pos_right bounded (Nat.two_pow_pos _)
    _ = 2 ^ 5321 := by rw [← pow_add]

theorem scaled_pair_fits (leftWord rightWord : Std.U64) (left right : binary64.Finite)
    (left_valid : FiniteDecoded leftWord left) (right_valid : FiniteDecoded rightWord right) :
    Word.magnitude leftWord * 2 ^ 3223 + Word.magnitude rightWord * 2 ^ 3223 < radix ^ 132 := by
  have left_bound := scaled_magnitude_bound leftWord left left_valid
  have right_bound := scaled_magnitude_bound rightWord right right_valid
  calc
    _ < 2 ^ 5321 + 2 ^ 5321 := Nat.add_lt_add left_bound right_bound
    _ = 2 ^ 5322 := by rw [← two_mul, ← pow_succ']
    _ < radix ^ 132 := by
      change 2 ^ 5322 < (2 ^ 64) ^ 132
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by decide)

theorem decoded_lattice (word : Std.U64) (decoded : binary64.Finite)
    (valid : FiniteDecoded word decoded) :
    latticeWord word = if decoded.negative then -((Word.magnitude word * 2 ^ 3223 : Nat) : Int)
      else ((Word.magnitude word * 2 ^ 3223 : Nat) : Int) := by
  rw [latticeWord, ← Signed.decoded_signed word decoded valid, Signed.scaledFinite,
    decoded_magnitude word decoded valid]
  cases sign : decoded.negative <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      neg_mul]

private theorem negative_magnitude_positive (word : Std.U64) (decoded : binary64.Finite)
    (valid : FiniteDecoded word decoded) (negative : decoded.negative = true) :
    0 < Word.magnitude word * 2 ^ 3223 := by
  rw [valid.2] at negative
  have nonzero := (of_decide_eq_true negative).2
  rw [← decoded_magnitude word decoded valid, scaledMagnitude]
  positivity

private def Separation (center threshold : Int) (ordering : Ordering) (distance : Nat) : Prop :=
  match ordering with
  | .lt => center < threshold ∧ center + (distance : Int) = threshold
  | .eq => center = threshold ∧ distance = 0
  | .gt => threshold < center ∧ threshold + (distance : Int) = center

private theorem compare_window (center threshold : Int) (radius distance : reference.Register 132#usize)
    (ordering : Ordering) (separated : Separation center threshold ordering (denote distance)) :
    (match ordering with
    | .lt => do
      let order ← reference.Register.compare radius distance
      match order with
      | .lt => ok ThresholdDecision.Below
      | .eq => ok ThresholdDecision.Unresolved
      | .gt => ok ThresholdDecision.Unresolved
    | .eq => do
      let order ← reference.Register.compare radius distance
      match order with
      | .lt => ok ThresholdDecision.AtOrAbove
      | .eq => ok ThresholdDecision.AtOrAbove
      | .gt => ok ThresholdDecision.Unresolved
    | .gt => do
      let order ← reference.Register.compare radius distance
      match order with
      | .lt => ok ThresholdDecision.AtOrAbove
      | .eq => ok ThresholdDecision.AtOrAbove
      | .gt => ok ThresholdDecision.Unresolved) ⦃ decision =>
      WindowOutcomes center threshold (denote radius) decision ⦄ := by
  obtain ⟨order, called, ordered⟩ := spec_imp_exists (compare_spec radius distance)
  change Ordered (denote radius) (denote distance) order at ordered
  cases ordering <;> cases order <;>
    simp [called, bind_tc_ok, spec_ok, WindowOutcomes] <;>
    simp only [Ordered, Separation] at ordered separated <;> omega

theorem classify_spec (centerWord : Std.U64) (center : binary64.Finite)
    (radius : reference.Register 132#usize) (threshold : Threshold)
    (center_valid : FiniteDecoded centerWord center) (threshold_valid : Valid threshold) :
    reference.observation.classify center radius threshold ⦃ decision =>
      WindowOutcomes (latticeWord centerWord) (latticeWord threshold.bits) (denote radius) decision ⦄ := by
  obtain ⟨a, built_left, a_value⟩ := spec_imp_exists (scaled_magnitude_spec centerWord center center_valid)
  obtain ⟨b, built_right, b_value⟩ := spec_imp_exists
    (scaled_magnitude_spec threshold.bits threshold.decoded threshold_valid)
  have c_value : latticeWord centerWord = if center.negative then -(denote a : Int) else denote a := by
    simpa only [a_value] using decoded_lattice centerWord center center_valid
  have t_value : latticeWord threshold.bits =
      if threshold.decoded.negative then -(denote b : Int) else denote b := by
    simpa only [b_value] using decoded_lattice threshold.bits threshold.decoded threshold_valid
  have c_positive : center.negative = true → 0 < denote a := by
    intro negative
    rw [a_value]
    exact negative_magnitude_positive centerWord center center_valid negative
  have t_positive : threshold.decoded.negative = true → 0 < denote b := by
    intro negative
    rw [b_value]
    exact negative_magnitude_positive threshold.bits threshold.decoded threshold_valid negative
  have chosen : ∃ ordering distance,
      (if center.negative != threshold.decoded.negative then do
          let (_, result) ← reference.Register.overflowing_add a b
          let order ← if center.negative then ok Ordering.lt else ok Ordering.gt
          ok (order, result)
        else do
          let order ← reference.Register.compare a b
          match order with
          | .lt => do
            let result ← reference.Register.subtract b a
            let selected ← if center.negative then ok Ordering.gt else ok Ordering.lt
            ok (selected, result)
          | .eq => ok (Ordering.eq, reference.Register.ZERO 132#usize)
          | .gt => do
            let result ← reference.Register.subtract a b
            let selected ← if center.negative then ok Ordering.lt else ok Ordering.gt
            ok (selected, result)) = ok (ordering, distance) ∧
      Separation (latticeWord centerWord) (latticeWord threshold.bits) ordering (denote distance) := by
    by_cases same : center.negative = threshold.decoded.negative
    · obtain ⟨order, compared, ordered⟩ := spec_imp_exists (compare_spec a b)
      change Ordered (denote a) (denote b) order at ordered
      have flag : (center.negative != threshold.decoded.negative) = false := by simp [same]
      rw [flag]
      simp only [Bool.false_eq_true, ↓reduceIte, compared, bind_tc_ok]
      rw [← same] at t_value
      cases order with
      | lt =>
        change denote a < denote b at ordered
        obtain ⟨distance, subtracted, difference⟩ := spec_imp_exists
          (subtract_exact b a (Nat.le_of_lt ordered))
        cases negative : center.negative <;>
          simp only [negative, Bool.false_eq_true, ↓reduceIte] at c_value t_value ⊢
        · exact ⟨.lt, distance, by simp [subtracted], by simp only [Separation]; omega⟩
        · exact ⟨.gt, distance, by simp [subtracted], by simp only [Separation]; omega⟩
      | eq =>
        change denote a = denote b at ordered
        have zero : denote (reference.Register.ZERO 132#usize) = 0 := by
          simpa [denote, reference.Register.ZERO] using
            Tolerance.value_repeat_zero (N := 132#usize) 132 (Nat.le_refl _)
        have equal : latticeWord centerWord = latticeWord threshold.bits := by
          rw [c_value, t_value, ordered]
        exact ⟨.eq, reference.Register.ZERO 132#usize, rfl, equal, zero⟩
      | gt =>
        change denote b < denote a at ordered
        obtain ⟨distance, subtracted, difference⟩ := spec_imp_exists
          (subtract_exact a b (Nat.le_of_lt ordered))
        cases negative : center.negative <;>
          simp only [negative, Bool.false_eq_true, ↓reduceIte] at c_value t_value ⊢
        · exact ⟨.gt, distance, by simp [subtracted], by simp only [Separation]; omega⟩
        · exact ⟨.lt, distance, by simp [subtracted], by simp only [Separation]; omega⟩
    · obtain ⟨distance, added, sum⟩ := overflowing_add_exact a b
        (by rw [a_value, b_value]; exact scaled_pair_fits _ _ _ _ center_valid threshold_valid)
      have flag : (center.negative != threshold.decoded.negative) = true := by simp [same]
      rw [flag]
      simp only [↓reduceIte, added, bind_tc_ok]
      cases left_sign : center.negative <;> cases right_sign : threshold.decoded.negative <;>
        simp only [left_sign, right_sign, Bool.false_eq_true, ↓reduceIte] at c_value t_value same ⊢
      · exact False.elim (same trivial)
      · have positive := t_positive right_sign
        exact ⟨.gt, distance, rfl, by simp only [Separation]; omega⟩
      · have positive := c_positive left_sign
        exact ⟨.lt, distance, rfl, by simp only [Separation]; omega⟩
      · exact False.elim (same trivial)
  obtain ⟨ordering, distance, selected, separation⟩ := chosen
  obtain ⟨decision, decided, outcomes⟩ := spec_imp_exists
    (compare_window (latticeWord centerWord) (latticeWord threshold.bits) radius distance ordering separation)
  have composed := congrArg (fun input : Result (Ordering × reference.Register 132#usize) => do
    let (order, gap) ← input
    match order with
    | .lt => do
      let compared ← reference.Register.compare radius gap
      match compared with
      | .lt => ok ThresholdDecision.Below
      | .eq => ok ThresholdDecision.Unresolved
      | .gt => ok ThresholdDecision.Unresolved
    | .eq => do
      let compared ← reference.Register.compare radius gap
      match compared with
      | .lt => ok ThresholdDecision.AtOrAbove
      | .eq => ok ThresholdDecision.AtOrAbove
      | .gt => ok ThresholdDecision.Unresolved
    | .gt => do
      let compared ← reference.Register.compare radius gap
      match compared with
      | .lt => ok ThresholdDecision.AtOrAbove
      | .eq => ok ThresholdDecision.AtOrAbove
      | .gt => ok ThresholdDecision.Unresolved) selected
  simp only [bind_tc_ok, decided] at composed
  have returned : reference.observation.classify center radius threshold = ok decision := by
    unfold reference.observation.classify
    simp! only [built_left, built_right, binary64.Finite.is_negative, bind_tc_ok]
    convert composed using 1
    congr 1
  simpa only [returned, spec_ok] using outcomes

def wordValue (word : Std.U64) : ℚ := (Signed.signedWord word : ℚ) / 2 ^ 1074

def window (centerWord : Std.U64) (radius : reference.Register 132#usize) : Navier.Endpoint.ObservationWindow :=
  ⟨wordValue centerWord, ⟨(denote radius : ℚ) / 2 ^ 4297, by positivity⟩⟩

theorem wordValue_lattice (word : Std.U64) :
    wordValue word = (latticeWord word : ℚ) / 2 ^ 4297 := by
  have scale : (2 : ℚ) ^ 4297 = 2 ^ 3223 * 2 ^ 1074 := by rw [← pow_add]
  unfold wordValue latticeWord
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, scale]
  field_simp

theorem window_outcomes (centerWord thresholdWord : Std.U64) (radius : reference.Register 132#usize) :
    ((window centerWord radius).upper < wordValue thresholdWord ↔
      latticeWord centerWord + (denote radius : Int) < latticeWord thresholdWord) ∧
    (wordValue thresholdWord ≤ (window centerWord radius).lower ↔
      latticeWord thresholdWord ≤ latticeWord centerWord - (denote radius : Int)) ∧
    ((window centerWord radius).lower < wordValue thresholdWord ∧
      wordValue thresholdWord ≤ (window centerWord radius).upper ↔
      latticeWord centerWord - (denote radius : Int) < latticeWord thresholdWord ∧
      latticeWord thresholdWord ≤ latticeWord centerWord + (denote radius : Int)) := by
  have upper : (window centerWord radius).upper =
      ((latticeWord centerWord : ℚ) + (denote radius : ℚ)) / 2 ^ 4297 := by
    change wordValue centerWord + (denote radius : ℚ) / 2 ^ 4297 = _
    rw [wordValue_lattice, add_div]
  have lower : (window centerWord radius).lower =
      ((latticeWord centerWord : ℚ) - (denote radius : ℚ)) / 2 ^ 4297 := by
    change wordValue centerWord - (denote radius : ℚ) / 2 ^ 4297 = _
    rw [wordValue_lattice, sub_div]
  rw [upper, lower, wordValue_lattice]
  have positive : (0 : ℚ) < 2 ^ 4297 := by positivity
  rw [div_lt_div_iff_of_pos_right positive, div_le_div_iff_of_pos_right positive,
    div_lt_div_iff_of_pos_right positive, div_le_div_iff_of_pos_right positive]
  constructor
  · exact_mod_cast Iff.rfl
  · constructor
    · exact_mod_cast Iff.rfl
    · exact_mod_cast Iff.rfl

def semanticDecision (decision : ThresholdDecision) : Navier.Endpoint.ThresholdDecision :=
  match decision with
  | .Below => .below
  | .AtOrAbove => .atOrAbove
  | .Unresolved => .unresolved

theorem classify_window_spec (centerWord : Std.U64) (center : binary64.Finite)
    (radius : reference.Register 132#usize) (threshold : Threshold)
    (center_valid : FiniteDecoded centerWord center) (threshold_valid : Valid threshold) :
    reference.observation.classify center radius threshold ⦃ decision =>
      (window centerWord radius).audit (wordValue threshold.bits) = semanticDecision decision ⦄ := by
  obtain ⟨decision, called, outcomes⟩ := spec_imp_exists
    (classify_spec centerWord center radius threshold center_valid threshold_valid)
  rw [called]
  simp only [spec_ok]
  have scale := window_outcomes centerWord threshold.bits radius
  cases decision with
  | Below =>
    exact ((window centerWord radius).audit_below _).mpr (scale.1.mpr (outcomes.1.mp rfl))
  | AtOrAbove =>
    exact ((window centerWord radius).audit_atOrAbove _).mpr (scale.2.1.mpr (outcomes.2.1.mp rfl))
  | Unresolved =>
    exact ((window centerWord radius).audit_unresolved _).mpr (scale.2.2.mpr (outcomes.2.2.mp rfl))

theorem below_sound (centerWord : Std.U64) (center : binary64.Finite)
    (radius : reference.Register 132#usize) (threshold : Threshold) (value : ℝ)
    (center_valid : FiniteDecoded centerWord center) (threshold_valid : Valid threshold)
    (called : reference.observation.classify center radius threshold = ok .Below)
    (within : (window centerWord radius).Contains value) : value < (wordValue threshold.bits : ℝ) := by
  have audited := classify_window_spec centerWord center radius threshold center_valid threshold_valid
  simp only [called, spec_ok, semanticDecision] at audited
  exact (window centerWord radius).below_sound _ value within audited

theorem atOrAbove_sound (centerWord : Std.U64) (center : binary64.Finite)
    (radius : reference.Register 132#usize) (threshold : Threshold) (value : ℝ)
    (center_valid : FiniteDecoded centerWord center) (threshold_valid : Valid threshold)
    (called : reference.observation.classify center radius threshold = ok .AtOrAbove)
    (within : (window centerWord radius).Contains value) : (wordValue threshold.bits : ℝ) ≤ value := by
  have audited := classify_window_spec centerWord center radius threshold center_valid threshold_valid
  simp only [called, spec_ok, semanticDecision] at audited
  exact (window centerWord radius).atOrAbove_sound _ value within audited

theorem unresolved_witnesses (centerWord : Std.U64) (center : binary64.Finite)
    (radius : reference.Register 132#usize) (threshold : Threshold)
    (center_valid : FiniteDecoded centerWord center) (threshold_valid : Valid threshold)
    (called : reference.observation.classify center radius threshold = ok .Unresolved) :
    ∃ below above : ℝ, (window centerWord radius).Contains below ∧ (window centerWord radius).Contains above ∧
      below < (wordValue threshold.bits : ℝ) ∧ (wordValue threshold.bits : ℝ) ≤ above := by
  have audited := classify_window_spec centerWord center radius threshold center_valid threshold_valid
  simp only [called, spec_ok, semanticDecision] at audited
  exact (window centerWord radius).unresolved_witnesses _ audited

end Navier.SourceProofs.Arithmetic.Observation

/-- info: 'Navier.SourceProofs.Arithmetic.Observation.from_bits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Observation.from_bits_spec

/-- info: 'Navier.SourceProofs.Arithmetic.Observation.admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Observation.admitted

/-- info: 'Navier.SourceProofs.Arithmetic.Observation.refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Observation.refused

/-- info: 'Navier.SourceProofs.Arithmetic.Observation.to_bits_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Observation.to_bits_spec

/-- info: 'Navier.SourceProofs.Arithmetic.Observation.admitted_round_trip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Observation.admitted_round_trip

/-- info: 'Navier.SourceProofs.Arithmetic.Observation.placement_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Observation.placement_bounds

/-- info: 'Navier.SourceProofs.Arithmetic.Observation.scaled_magnitude_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Observation.scaled_magnitude_spec

/-- info: 'Navier.SourceProofs.Arithmetic.Observation.scaled_magnitude_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Observation.scaled_magnitude_bound

/-- info: 'Navier.SourceProofs.Arithmetic.Observation.scaled_pair_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Observation.scaled_pair_fits

/-- info: 'Navier.SourceProofs.Arithmetic.Observation.decoded_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Observation.decoded_lattice

/-- info: 'Navier.SourceProofs.Arithmetic.Observation.classify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Observation.classify_spec

/-- info: 'Navier.SourceProofs.Arithmetic.Observation.wordValue_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Observation.wordValue_lattice

/-- info: 'Navier.SourceProofs.Arithmetic.Observation.window_outcomes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Observation.window_outcomes

/-- info: 'Navier.SourceProofs.Arithmetic.Observation.classify_window_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Observation.classify_window_spec

/-- info: 'Navier.SourceProofs.Arithmetic.Observation.below_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Observation.below_sound

/-- info: 'Navier.SourceProofs.Arithmetic.Observation.atOrAbove_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Observation.atOrAbove_sound

/-- info: 'Navier.SourceProofs.Arithmetic.Observation.unresolved_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.Observation.unresolved_witnesses
