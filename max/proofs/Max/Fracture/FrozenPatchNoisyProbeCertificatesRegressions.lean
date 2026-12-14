import Max.Fracture.FrozenPatchNoisyProbeCertificates

/-! Exact replay controls for raw noisy heat bounds and feasible contacts. -/

namespace Max.FrozenPatchNoisyProbeCertificatesRegressions

open FrozenPatchNoisyProbeCertificates
set_option autoImplicit false

private def regressionBudget : ReplayBudget where
  maxReads := 2
  maxAtoms := 2
  maxTermsPerInterval := 2
  maxDegree := 2
  maxEpoch := 4096
  maxInputBits := 4100
  maxArithmeticBits := 100000

def handRecord : Record := ⟨1, 1/2, #[⟨0, 0, 1/16, 1/100⟩]⟩

private def lowerCertificate : Certificate handRecord where
  multipliers := ⟨0, #v[2]⟩
  negative := { terms := [⟨3, 1, 0⟩, ⟨2, 1, 1⟩] }
  positive := { terms := [⟨3, 0, 1⟩, ⟨2, 1, 1⟩] }

private def upperCertificate : Certificate handRecord where
  multipliers := ⟨0, #v[8]⟩
  negative := { terms := [⟨8, 0, 1⟩, ⟨8, 0, 2⟩] }
  positive := { terms := [⟨8, 1, 0⟩, ⟨8, 2, 0⟩] }

def lowerAtoms : Array Atom := #[⟨0, 379/400⟩, ⟨1, 21/400⟩]
def upperAtoms : Array Atom := #[⟨0, 71/100⟩, ⟨1/2, 29/100⟩]

theorem hand_bounds_replay :
    check regressionBudget handRecord .lower lowerCertificate = .ok (21/200) ∧
    check regressionBudget handRecord .upper upperCertificate = .ok (29/50) := by
  decide +kernel

theorem hand_contacts_replay :
    checkState regressionBudget handRecord lowerAtoms = .ok (21/200) ∧
    checkState regressionBudget handRecord upperAtoms = .ok (29/50) := by
  decide +kernel

theorem hand_contacts :
    FeasibleAt handRecord (21/200) ∧ FeasibleAt handRecord (29/50) := by
  constructor
  · simpa using checkState_sound hand_contacts_replay.1
  · simpa using checkState_sound hand_contacts_replay.2

/-- Each bound is attained by a real compatible patch. -/
theorem hand_exact_interval :
    IsLeast {heat | FeasibleAt handRecord heat} (21/200) ∧
    IsGreatest {heat | FeasibleAt handRecord heat} (29/50) := by
  refine ⟨⟨hand_contacts.1, ?_⟩, ⟨hand_contacts.2, ?_⟩⟩
  · rintro _ ⟨_, _, _, fits, rfl⟩
    simpa using checkLower_sound hand_bounds_replay.1 fits
  · rintro _ ⟨_, _, _, fits, rfl⟩
    simpa using checkUpper_sound hand_bounds_replay.2 fits

private noncomputable def contactDrives : Fin 3 → ℝ := ![0, 1, 1/2]

private noncomputable def mixedConductance (s : ℝ) : Fin 3 → ℝ :=
  ![(1 - s) * (379/400) + s * (71/100), (1 - s) * (21/400), s * (29/100)]

/-- Convex mixtures of the two contact patches realize the entire interval. -/
theorem hand_feasible_values :
    {heat | FeasibleAt handRecord heat} = Set.Icc (21/200) (29/50) := by
  ext heat
  constructor
  · intro feasible
    exact ⟨hand_exact_interval.1.2 feasible, hand_exact_interval.2.2 feasible⟩
  · intro bounds
    obtain ⟨lower, upper⟩ := bounds
    let s : ℝ := (heat - 21/200) / (29/50 - 21/200)
    have span : (0 : ℝ) < 29/50 - 21/200 := by norm_num
    have s0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr lower) span.le
    have s1 : s ≤ 1 := (div_le_iff₀ span).mpr (by linarith only [upper])
    refine ⟨3, contactDrives, mixedConductance s, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i <;> norm_num [mixedConductance] <;> linarith only [s0, s1]
    · intro i
      fin_cases i <;> norm_num [Allowed, handRecord, contactDrives]
    · norm_num [handRecord, mixedConductance, Fin.sum_univ_succ]
      ring
    · intro j
      fin_cases j
      norm_num [handRecord, Record.readAt, prediction, kernel, contactDrives, mixedConductance,
        Fin.sum_univ_succ, abs_le]
      constructor <;> linarith only [s0, s1]
    · norm_num [lifetime, pointLifetime, contactDrives, mixedConductance, Fin.sum_univ_succ]
      dsimp [s]
      ring

theorem hand_cutoffs :
    UniversalComplement handRecord (29/50) ∧ Ambiguous handRecord (1/4) ∧
    ¬ UniversalStrict handRecord (21/200) := by
  refine ⟨check_complement hand_bounds_replay.2 hand_contacts_replay.2 (by norm_num),
    check_ambiguity hand_contacts_replay.1 hand_contacts_replay.2 (by norm_num) (by norm_num), ?_⟩
  intro strict
  exact (lt_irrefl (21/200 : ℝ)) (strict.2 _ hand_contacts.1)

private def repeatRecord (second : ℚ) : Record :=
  ⟨1, 1/2, #[⟨0, 0, 1/16, 1/100⟩, ⟨0, 0, second, 1/100⟩]⟩

private def repeatSeparator (second : ℚ) : Certificate (repeatRecord second) where
  multipliers := ⟨0, #v[1, -1]⟩
  negative := { terms := [] }
  positive := { terms := [] }

/-- The raw observation boxes on identical reads are disjoint. -/
theorem conflicting_repeat :
    check regressionBudget (repeatRecord (1/8)) .separator (repeatSeparator (1/8)) = .ok (-17/400) ∧
    ¬ Compatible (repeatRecord (1/8)) := by
  have accepted : check regressionBudget (repeatRecord (1/8)) .separator (repeatSeparator (1/8)) =
      .ok (-17/400) := by decide +kernel
  exact ⟨accepted, checkSeparator_incompatible accepted⟩

/-- Touching closed observation boxes admit the shared reading at equality. -/
theorem touching_repeat :
    check regressionBudget (repeatRecord (33/400)) .separator (repeatSeparator (33/400)) = .error .rejectedEvidence ∧
    FeasibleAt (repeatRecord (33/400)) (29/50) := by
  have accepted : checkState regressionBudget (repeatRecord (33/400)) upperAtoms = .ok (29/50) :=
    by decide +kernel
  exact ⟨by decide +kernel, by simpa using checkState_sound accepted⟩

private def badAtZero : Certificate handRecord where
  multipliers := ⟨-1, #v[12]⟩
  negative := { terms := [⟨12, 0, 1⟩, ⟨12, 0, 2⟩] }
  positive := { terms := [⟨12, 1, 0⟩, ⟨12, 2, 0⟩] }

/-- The proposed upper polynomial is at least two on both active intervals.
Its negative value at the isolated zero rejects the evidence. -/
theorem isolated_zero_rejection :
    check regressionBudget handRecord .upper badAtZero = .error .rejectedEvidence ∧ Compatible handRecord :=
  ⟨by decide +kernel, ⟨_, hand_contacts.1⟩⟩

private def signedRecord : Record := ⟨1, 1, #[⟨1, -1/2, 9/8, 0⟩]⟩

private def signedLower : Certificate signedRecord where
  multipliers := ⟨-4/7, #v[16/7]⟩
  negative := { terms := [] }
  positive := { terms := [] }

/-- A signed voltage at epoch one, with singleton active intervals. -/
theorem signed_epoch_read :
    check regressionBudget signedRecord .lower signedLower = .ok 2 ∧
    checkState regressionBudget signedRecord #[⟨-1, 1⟩] = .ok 2 ∧
    checkState regressionBudget signedRecord #[⟨1, 1⟩] = .error .rejectedEvidence := by
  decide +kernel

private def chronologicalRecord : Record :=
  ⟨1, 1, #[⟨0, 1, 0, 0⟩, ⟨1, -1/2, 9/8, 0⟩]⟩

private def reversedRecord : Record :=
  { chronologicalRecord with reads := chronologicalRecord.reads.reverse }

private def constantUpper (record : Record) : Certificate record where
  multipliers := ⟨2, Vector.replicate _ 0⟩
  negative := { terms := [] }
  positive := { terms := [] }

/-- Reversing two different epochs rejects the raw record in both replay paths. -/
theorem reversed_epochs_rejected :
    checkState regressionBudget chronologicalRecord #[⟨-1, 1⟩] = .ok 2 ∧
    check regressionBudget chronologicalRecord .upper (constantUpper chronologicalRecord) = .ok 2 ∧
    checkState regressionBudget reversedRecord #[⟨-1, 1⟩] = .error .rejectedEvidence ∧
    check regressionBudget reversedRecord .upper (constantUpper reversedRecord) = .error .rejectedEvidence := by
  decide +kernel

private def lateRecord : Record := ⟨1, 1/2, #[⟨100000, 0, 0, 0⟩]⟩

/-- A zero multiplier skips the high-degree read during bound replay. -/
theorem ignored_large_epoch :
    check { regressionBudget with maxArithmeticBits := 15 } lateRecord .upper
      (constantUpper lateRecord) = .ok 2 := by
  decide +kernel

theorem ignored_large_endpoint_powers :
    check { regressionBudget with maxArithmeticBits := 15 } lateRecord .upper
      { constantUpper lateRecord with positive := { terms := [⟨0, 100000, 100001⟩] } } = .ok 2 := by
  decide +kernel

private def invalidLateRecord : Record := {lateRecord with floor := 0}

/-- Reject an invalid record before expanding its positively weighted read. -/
theorem invalid_before_expansion :
    check regressionBudget invalidLateRecord .upper
      { constantUpper invalidLateRecord with multipliers := ⟨2, #v[1]⟩ } = .error .rejectedEvidence := by
  decide +kernel

private def lateUnitRecord : Record := ⟨1, 1, #[⟨4096, 1/2, (1/2)^4098, 0⟩]⟩

private def pointBudget : ReplayBudget :=
  { regressionBudget with maxDegree := 0, maxTermsPerInterval := 0 }

private def lateUnitUpper (coefficient : ℚ) : Certificate lateUnitRecord :=
  { constantUpper lateUnitRecord with
    multipliers := ⟨0, #v[coefficient]⟩
    positive := { terms := [⟨1, 100000, 100001⟩] } }

/-- The late signed read reaches two at the negative endpoint. Halving its
multiplier still covers the positive endpoint and fails at the negative one. -/
theorem unit_floor_large_epoch :
    check pointBudget lateUnitRecord .upper (lateUnitUpper (2^4099)) = .ok 2 ∧
    check pointBudget lateUnitRecord .upper (lateUnitUpper (2^4098)) = .error .rejectedEvidence := by
  decide +kernel

private def cancellingReads (epoch : ℕ) : Record :=
  ⟨1, 1/2, #[⟨epoch, 0, 0, 0⟩, ⟨epoch, 0, 0, 0⟩]⟩

private def cancellingUpper (epoch : ℕ) : Certificate (cancellingReads epoch) :=
  { constantUpper (cancellingReads epoch) with multipliers := ⟨2, #v[1, -1]⟩ }

/-- Raw polynomial degrees are admitted before cancellation and expansion. -/
theorem dense_read_degree_limit :
    check { regressionBudget with maxDegree := 4 } (cancellingReads 1) .upper
      (cancellingUpper 1) = .ok 2 ∧
    check { regressionBudget with maxDegree := 3 } (cancellingReads 1) .upper
      (cancellingUpper 1) = .error (.resourceRefusal .expandedDegree) ∧
    check regressionBudget (cancellingReads 100000) .upper
      (cancellingUpper 100000) = .error (.resourceRefusal .expandedDegree) := by
  decide +kernel

private def endpointUpper (square : List ℚ) (left right : ℕ) : Certificate lateRecord :=
  { constantUpper lateRecord with positive := { square := square, terms := [⟨1, left, right⟩] } }

/-- Even a zero polynomial identity can require a large expanded product. -/
theorem interval_degree_limits :
    check regressionBudget lateRecord .upper (endpointUpper [0] 1 1) = .ok 2 ∧
    check regressionBudget lateRecord .upper (endpointUpper [0] 100000 100001) =
      .error (.resourceRefusal .expandedDegree) ∧
    check regressionBudget lateRecord .upper (endpointUpper [0, 0, 0] 0 0) =
      .error (.resourceRefusal .expandedDegree) ∧
    check regressionBudget lateRecord .upper (endpointUpper [0, 0] 0 0) = .ok 2 ∧
    check regressionBudget lateRecord .upper (endpointUpper [0, 0] 1 0) =
      .error (.resourceRefusal .expandedDegree) := by
  decide +kernel

theorem replay_count_limits :
    check { regressionBudget with maxReads := 0 } handRecord .upper upperCertificate =
      .error (.resourceRefusal .readCount) ∧
    check { regressionBudget with maxTermsPerInterval := 1 } handRecord .upper upperCertificate =
      .error (.resourceRefusal .endpointTermCount) ∧
    checkState { regressionBudget with maxAtoms := 1 } handRecord lowerAtoms =
      .error (.resourceRefusal .atomCount) := by
  decide +kernel

theorem scalar_epoch_limits :
    check { pointBudget with maxEpoch := 4095 } lateUnitRecord .upper
      (lateUnitUpper (2^4099)) = .error (.resourceRefusal .scalarEpoch) ∧
    checkState { regressionBudget with maxEpoch := 0 } signedRecord #[⟨-1, 1⟩] =
      .error (.resourceRefusal .scalarEpoch) := by
  decide +kernel

theorem input_width_limits :
    check { regressionBudget with maxInputBits := 7 } handRecord .upper upperCertificate =
      .ok (29/50) ∧
    check { regressionBudget with maxInputBits := 6 } handRecord .upper upperCertificate =
      .error (.resourceRefusal .inputWidth) ∧
    check { regressionBudget with maxInputBits := 5 } signedRecord .lower signedLower = .ok 2 ∧
    check { regressionBudget with maxInputBits := 4 } signedRecord .lower signedLower =
      .error (.resourceRefusal .inputWidth) ∧
    checkState { regressionBudget with maxInputBits := 9 } handRecord lowerAtoms = .ok (21/200) ∧
    checkState { regressionBudget with maxInputBits := 8 } handRecord lowerAtoms =
      .error (.resourceRefusal .inputWidth) := by
  decide +kernel

private def growingStateRecord : Record := ⟨1, 1/2, #[⟨64, 0, 0, 1⟩]⟩

private def growingAtoms : Array Atom := #[⟨2/3, 1/2⟩, ⟨3/5, 1/2⟩]

/-- Distinct drive denominators compound through retention and summation. -/
theorem witness_arithmetic_limits :
    checkState { regressionBudget with maxInputBits := 7, maxArithmeticBits := 128 }
      growingStateRecord growingAtoms = .error (.resourceRefusal .arithmeticBits) ∧
    checkState { regressionBudget with maxInputBits := 7, maxArithmeticBits := 3000 }
      growingStateRecord growingAtoms = .ok 2 ∧
    128 < (prediction (growingStateRecord.readAt ⟨0, by decide⟩)
      (Atom.driveAt growingAtoms) (Atom.conductanceAt growingAtoms) : ℚ).den.log2 + 1 := by
  decide +kernel

private def growingPointRecord : Record := ⟨1, 1, #[⟨128, 0, 0, 0⟩]⟩

private def growingPointUpper : Certificate growingPointRecord :=
  { constantUpper growingPointRecord with multipliers := ⟨2, #v[1]⟩ }

theorem point_arithmetic_limits :
    check { pointBudget with maxInputBits := 8, maxArithmeticBits := 128 }
      growingPointRecord .upper growingPointUpper = .error (.resourceRefusal .arithmeticBits) ∧
    check { pointBudget with maxInputBits := 8, maxArithmeticBits := 2048 }
      growingPointRecord .upper growingPointUpper = .ok 2 := by
  decide +kernel

private def reportedRecord : Record := ⟨1/257, 1, #[⟨0, 0, 1/263, 1/251⟩]⟩

private def reportedUpper : Certificate reportedRecord :=
  { constantUpper reportedRecord with multipliers := ⟨2, #v[1/271]⟩ }

theorem reported_arithmetic_limits :
    check { pointBudget with maxInputBits := 9, maxArithmeticBits := 64 }
      reportedRecord .upper reportedUpper = .error (.resourceRefusal .arithmeticBits) ∧
    check { pointBudget with maxInputBits := 9, maxArithmeticBits := 128 }
      reportedRecord .upper reportedUpper = .ok (2/257 + 1/(271*263) + 1/(271*251)) := by
  decide +kernel

/-- Estimate generated coefficients before cancelling the two weighted reads. -/
theorem dense_arithmetic_limits :
    check { regressionBudget with maxDegree := 26, maxInputBits := 4, maxArithmeticBits := 64 }
      (cancellingReads 12) .upper (cancellingUpper 12) = .error (.resourceRefusal .arithmeticBits) ∧
    check { regressionBudget with maxDegree := 26, maxInputBits := 4, maxArithmeticBits := 160 }
      (cancellingReads 12) .upper (cancellingUpper 12) = .ok 2 := by
  decide +kernel

private def growingSquareUpper : Certificate lateRecord :=
  { constantUpper lateRecord with positive := {square := [1/257, 1/263, 1/269], terms := []} }

theorem interval_arithmetic_limits :
    check { regressionBudget with maxDegree := 16, maxArithmeticBits := 64 }
      lateRecord .upper (endpointUpper [0] 6 6) = .error (.resourceRefusal .arithmeticBits) ∧
    check { regressionBudget with maxDegree := 16, maxArithmeticBits := 96 }
      lateRecord .upper (endpointUpper [0] 6 6) = .ok 2 ∧
    check { regressionBudget with maxDegree := 4, maxArithmeticBits := 64 }
      lateRecord .upper growingSquareUpper = .error (.resourceRefusal .arithmeticBits) ∧
    check { regressionBudget with maxDegree := 4, maxArithmeticBits := 128 }
      lateRecord .upper growingSquareUpper = .ok 2 := by
  decide +kernel

private def paddedRecord : Record := ⟨1, 1/2, #[⟨2, 0, 0, 0⟩]⟩

private def paddedProof (cubic : ℚ) : IntervalProof :=
  { square := [0, 1, 0, cubic, 0, 0], terms := [⟨2, 1, 0⟩, ⟨2, 0, 1⟩] }

private def paddedUpper (cubic : ℚ) : Certificate paddedRecord :=
  ⟨⟨2, #v[1]⟩, paddedProof (-1/2), paddedProof cubic⟩

/-- Endpoint powers sum to one and the square recreates the epoch-two read,
with distinct trailing padding in the two polynomial representations. -/
theorem padded_interval_identity :
    check { regressionBudget with maxDegree := 11 } paddedRecord .upper
      (paddedUpper (-1/2)) = .ok 2 ∧
    check { regressionBudget with maxDegree := 11 } paddedRecord .upper
      (paddedUpper (-1/3)) = .error .rejectedEvidence := by
  decide +kernel

def inertRecord (readCount : ℕ) : Record :=
  ⟨1, 1, Array.replicate readCount ⟨0, 1, 1, 0⟩⟩

def inertAtoms (atomCount : ℕ) : Array Atom :=
  Array.replicate atomCount ⟨0, 1 / atomCount⟩

theorem inert_array_witness :
    checkState { regressionBudget with maxReads := 4, maxAtoms := 64 }
      (inertRecord 4) (inertAtoms 64) = .ok 0 := by
  decide +kernel

/-- Adjacent pairs repeat the same read, with two epochs and both voltage signs. -/
def pairedRecord (pairCount : ℕ) : Record :=
  ⟨1, 1, Array.ofFn (n := 2 * pairCount) fun j =>
    let pair := j.val / 2
    let voltage : ℚ := if pair % 2 = 0 then -1 else 1/2
    ⟨if pair < pairCount / 2 then 0 else 1, voltage, voltage ^ 2, 0⟩⟩

def pairedUpper (pairCount : ℕ) : Certificate (pairedRecord pairCount) :=
  { constantUpper (pairedRecord pairCount) with
    multipliers := ⟨2, Vector.ofFn fun j => if j.val % 2 = 0 then 1 else -1⟩ }

theorem paired_array_bound :
    check { pointBudget with maxReads := 64 } (pairedRecord 32) .upper
      (pairedUpper 32) = .ok 2 := by
  decide +kernel

/-- info: (Except.ok 0, Except.ok 2) -/
#guard_msgs (whitespace := lax) in
#eval
  (checkState ⟨16, 16384, 0, 0, 0, 15, 1000000⟩ (inertRecord 16) (inertAtoms 16384),
   check ⟨65536, 0, 0, 0, 1, 3, 2100000⟩ (pairedRecord 32768) .upper (pairedUpper 32768))

end Max.FrozenPatchNoisyProbeCertificatesRegressions

/-- info: 'Max.FrozenPatchNoisyProbeCertificatesRegressions.hand_feasible_values' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchNoisyProbeCertificatesRegressions.hand_feasible_values

/-- info: 'Max.FrozenPatchNoisyProbeCertificatesRegressions.hand_cutoffs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchNoisyProbeCertificatesRegressions.hand_cutoffs

/-- info: 'Max.FrozenPatchNoisyProbeCertificatesRegressions.conflicting_repeat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.FrozenPatchNoisyProbeCertificatesRegressions.conflicting_repeat
