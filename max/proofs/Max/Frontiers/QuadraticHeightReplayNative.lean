import Max.Frontiers.QuadraticHeightMidpoint

/-! Checked native execution and exact row decoding for quadratic-height replay. -/

namespace Max.QuadraticHeightReplayNative

open Aeneas Aeneas.Std Result WP MaxNearTangentSlabSource
open Max.HeightDependentMidpoint (firstMoment)
open Max.QuadraticHeightMidpoint (secondMoment)
open Max.NearTangentSlabGeometry (delta)

set_option autoImplicit false

private def rowDenominator : Int := 96 * 256 ^ 12

private def firstNumerator (c : Int) : Int :=
  7 * (rowDenominator.tdiv 4) -
    6 * (rowDenominator.tdiv (1048576 * 256)) * c +
    (rowDenominator.tdiv (4 * 256 ^ 4)) * c ^ 4

private def secondNumerator (c : Int) : Int :=
  let deltaDenominator : Int := 1048576
  let deltaNumerator : Int := 3
  (-23) * 256 ^ 12 -
    deltaNumerator * (deltaDenominator + deltaNumerator) *
      (rowDenominator.tdiv (4 * deltaDenominator ^ 2)) +
    (rowDenominator.tdiv (6 * deltaDenominator ^ 3 * 256 ^ 3)) *
      (deltaNumerator * (3 * deltaDenominator ^ 2 + 3 * deltaNumerator * deltaDenominator +
        2 * deltaNumerator ^ 2)) * c ^ 3 -
    (rowDenominator.tdiv (8 * deltaDenominator ^ 2 * 256 ^ 6)) *
      (deltaDenominator ^ 2 + 2 * deltaNumerator * deltaDenominator +
        2 * deltaNumerator ^ 2) * c ^ 6 +
    (rowDenominator.tdiv (24 * deltaDenominator * 256 ^ 9)) *
      (deltaDenominator + 2 * deltaNumerator) * c ^ 9 -
    c ^ 12

private theorem first_numerator_decode (cut : Nat) :
    (firstNumerator (cut : Int) : ℝ) / (rowDenominator : ℝ) =
      firstMoment ((cut : ℝ) / 256) := by
  norm_num [firstNumerator, rowDenominator, firstMoment, delta]
  push_cast
  ring

private theorem second_numerator_decode (cut : Nat) :
    (secondNumerator (cut : Int) : ℝ) / (rowDenominator : ℝ) =
      secondMoment ((cut : ℝ) / 256) := by
  norm_num [secondNumerator, rowDenominator, secondMoment, delta]
  push_cast
  ring

private theorem cut_cast (ty : IScalarTy) (h : 255 ≤ IScalar.max ty) (word : U8) :
    (UScalar.hcast ty word).val = (word.val : Int) := by
  have wordBound : (word.val : Int) ≤ 255 := by exact_mod_cast U8.le_max word
  simpa only [lift, WP.spec_ok] using UScalar.hcast_inBounds_spec ty word (wordBound.trans h)

private theorem cut_as_i16 (word : U8) : (UScalar.hcast .I16 word).val = (word.val : Int) :=
  cut_cast .I16 (by norm_num [I16.max_eq]) word

private theorem cut_as_i128 (word : U8) : (UScalar.hcast .I128 word).val = (word.val : Int) :=
  cut_cast .I128 (by norm_num [I128.max_eq]) word

set_option maxHeartbeats 1250000 in
@[local step] private theorem quadratic_height_row_spec (cut : U8) :
    quadratic_height_row cut ⦃ words =>
      words.1.val = rowDenominator ∧
      words.2.1.val = firstNumerator cut.val ∧ words.2.2.val = secondNumerator cut.val ⦄ := by
  have nonneg : 0 ≤ (cut.val : Int) := by positivity
  have upper : (cut.val : Int) ≤ 256 := by
    exact_mod_cast (U8.le_max cut).trans (by decide : 255 ≤ 256)
  -- Bound each cut power before checking the scaled terms and their sums.
  have powers (n : Nat) : 0 ≤ (cut.val : Int) ^ n ∧ (cut.val : Int) ^ n ≤ 256 ^ n :=
    ⟨pow_nonneg nonneg _, pow_le_pow_left₀ nonneg upper _⟩
  obtain ⟨square_nonneg, square_le⟩ := powers 2
  obtain ⟨cube_nonneg, cube_le⟩ := powers 3
  obtain ⟨fourth_nonneg, fourth_le⟩ := powers 4
  obtain ⟨sixth_nonneg, sixth_le⟩ := powers 6
  obtain ⟨ninth_nonneg, ninth_le⟩ := powers 9
  obtain ⟨twelfth_nonneg, twelfth_le⟩ := powers 12
  simp only [quadratic_height_row, lift, bind_tc_ok]

  step* -grind -simpStar -scalarTac by
    simp [*, I64.min_eq, I64.max_eq, I128.min_eq, I128.max_eq, GRID,
      DELTA_NUMERATOR, DELTA_DENOMINATOR, cut_as_i128] <;>
      first
      | positivity
      | omega
      | linarith only [nonneg, upper, square_nonneg, square_le, cube_nonneg, cube_le,
          fourth_nonneg, fourth_le, sixth_nonneg, sixth_le, ninth_nonneg, ninth_le,
          twelfth_nonneg, twelfth_le]
  simp [*, rowDenominator, firstNumerator, secondNumerator, GRID, DELTA_NUMERATOR,
    DELTA_DENOMINATOR, cut_as_i128]
  constructor <;> ring

/-- The current and field chart coefficients in their registered roles. -/
structure ChartsMatch (current field : SlabHeight) : Prop where
  current_offset : current.offset.val = 0
  current_cubic : current.cubic.val = 0
  field_offset : field.offset.val = -3
  field_cubic : field.cubic.val = 524288

/-- The assigned half-open branches cover both sides of the stored cut. -/
structure PartitionMatches (partition : SlabPartition) (row : QuadraticStoredRow) : Prop where
  left_lower : partition.left_lower.val = -256
  left_upper : partition.left_upper.val = (row.cut.val : Int)
  right_lower : partition.right_lower.val = (row.cut.val : Int)
  right_upper : partition.right_upper.val = 256

/-- The cut belongs to the supplied strip and the strict gap signs straddle the crossing. -/
structure BracketMatches (row : QuadraticStoredRow) (bracket : CrossingBracket) : Prop where
  lower_le_cut : bracket.lower.val ≤ 4 * row.cut.val
  cut_le_upper : 4 * row.cut.val ≤ bracket.upper.val
  upper_le_limit : bracket.upper.val ≤ 512
  lower_strict : bracket.lower.val ^ 3 < 6144
  upper_strict : 6144 < bracket.upper.val ^ 3

/-- Equality of all three stored words to the exact scaled moments at the assigned cut. -/
structure RowMatches (row : QuadraticStoredRow) : Prop where
  denominator : row.denominator.val = 96 * 256 ^ 12
  a : row.a.val = firstNumerator row.cut.val
  b : row.b.val = secondNumerator row.cut.val

/-- The native checks establish the chart, partition and crossing facts and the decoded moments. -/
structure ReplayFacts (current field : SlabHeight) (partition : SlabPartition)
    (row : QuadraticStoredRow) (bracket : CrossingBracket) : Prop
    extends ChartsMatch current field, PartitionMatches partition row, BracketMatches row bracket,
        RowMatches row where
  first : (row.a.val : ℝ) / (row.denominator.val : ℝ) = firstMoment ((row.cut.val : ℝ) / 256)
  second : (row.b.val : ℝ) / (row.denominator.val : ℝ) = secondMoment ((row.cut.val : ℝ) / 256)

/-- The work debit is the numerator on the fixed scale 2^41. -/
def debitNumerator (row : QuadraticStoredRow) (bracket : CrossingBracket) : Nat :=
  let cut := 4 * row.cut.val
  let radius := max (cut - bracket.lower.val) (bracket.upper.val - cut)
  3 * bracket.upper.val ^ 2 * radius ^ 2

/-- The typed error identifies the first failed replay check. Both budget outcomes
have the same geometric and arithmetic facts and the literal comparison to the budget. -/
def ReplayOutcome (current field : SlabHeight) (partition : SlabPartition)
    (row : QuadraticStoredRow) (bracket : CrossingBracket) (budget : U64) :
    core.result.Result WorkAssessment ReplayError → Prop
  | .Err .WrongCharts => ¬ ChartsMatch current field
  | .Err .InvalidPartition => ChartsMatch current field ∧ ¬ PartitionMatches partition row
  | .Err .InvalidBracket =>
    ChartsMatch current field ∧ PartitionMatches partition row ∧ ¬ BracketMatches row bracket
  | .Err .RowMismatch =>
    ChartsMatch current field ∧ PartitionMatches partition row ∧ BracketMatches row bracket ∧
      ¬ RowMatches row
  | .Ok (.Certified debit) =>
    ReplayFacts current field partition row bracket ∧
      debit.val = debitNumerator row bracket ∧ debit.val ≤ budget.val
  | .Ok (.Insufficient debit) =>
    ReplayFacts current field partition row bracket ∧
      debit.val = debitNumerator row bracket ∧ budget.val < debit.val

private theorem radius_spec (left right : U64) :
    (if left < right then ok right else ok left) ⦃ radius =>
      radius.val = max left.val right.val ⦄ := by
  by_cases h : left < right
  · simp only [if_pos h, WP.spec_ok]
    exact (max_eq_right (Nat.le_of_lt h)).symm
  · simp only [if_neg h, WP.spec_ok]
    exact (max_eq_left (Nat.le_of_not_gt h)).symm

private theorem signed_match {ty : IScalarTy} {x y : IScalar ty} (h : x.val = y.val) :
    ¬ ((x != y) = true) := fun bad => bne_iff_ne.mp bad (IScalar.eq_of_val_eq h)

private theorem signed_mismatch {ty : IScalarTy} {x y : IScalar ty} (h : x.val ≠ y.val) :
    (x != y) = true := bne_iff_ne.mpr (IScalar.ne_of_val_ne h)

set_option maxHeartbeats 1500000 in
/-- Every captured execution produces a typed result with the corresponding
replay facts. The checked machine operations succeed on every path. -/
theorem replay_spec (current field : SlabHeight) (partition : SlabPartition)
    (row : QuadraticStoredRow) (bracket : CrossingBracket) (budget : U64) :
    replay_quadratic_height current field partition row bracket budget
      ⦃ output => ReplayOutcome current field partition row bracket budget output ⦄ := by
  unfold replay_quadratic_height
  by_cases hCurrentOffset : current.offset.val = 0
  case neg =>
    rw [if_pos (signed_mismatch (x := current.offset) (y := 0#i32) (by simpa using hCurrentOffset))]
    exact (WP.spec_ok _).mpr (fun h => hCurrentOffset h.current_offset)
  rw [if_neg (signed_match (x := current.offset) (y := 0#i32) (by simpa using hCurrentOffset))]
  by_cases hCurrentCubic : current.cubic.val = 0
  case neg =>
    rw [if_pos (signed_mismatch (x := current.cubic) (y := 0#i32) (by simpa using hCurrentCubic))]
    exact (WP.spec_ok _).mpr (fun h => hCurrentCubic h.current_cubic)
  rw [if_neg (signed_match (x := current.cubic) (y := 0#i32) (by simpa using hCurrentCubic))]
  by_cases hFieldOffset : field.offset.val = -3
  case neg =>
    rw [if_pos (signed_mismatch (x := field.offset) (y := (-3)#i32) (by simpa using hFieldOffset))]
    exact (WP.spec_ok _).mpr (fun h => hFieldOffset h.field_offset)
  rw [if_neg (signed_match (x := field.offset) (y := (-3)#i32) (by simpa using hFieldOffset))]
  by_cases hFieldCubic : field.cubic.val = 524288
  case neg =>
    rw [if_pos (signed_mismatch (x := field.cubic) (y := 524288#i32) (by simpa using hFieldCubic))]
    exact (WP.spec_ok _).mpr (fun h => hFieldCubic h.field_cubic)
  rw [if_neg (signed_match (x := field.cubic) (y := 524288#i32) (by simpa using hFieldCubic))]
  have charts : ChartsMatch current field := ⟨hCurrentOffset, hCurrentCubic, hFieldOffset, hFieldCubic⟩
  simp only [lift, bind_tc_ok]
  by_cases hLeftLower : partition.left_lower.val = -256
  case neg =>
    rw [if_pos (signed_mismatch (x := partition.left_lower) (y := (-256)#i16)
      (by simpa using hLeftLower))]
    exact (WP.spec_ok _).mpr ⟨charts, fun h => hLeftLower h.left_lower⟩
  rw [if_neg (signed_match (x := partition.left_lower) (y := (-256)#i16)
    (by simpa using hLeftLower))]
  by_cases hLeftUpper : partition.left_upper.val = (row.cut.val : Int)
  case neg =>
    have bad := signed_mismatch (x := partition.left_upper) (y := UScalar.hcast .I16 row.cut)
      (by simpa only [cut_as_i16] using hLeftUpper)
    rw [if_pos bad]
    exact (WP.spec_ok _).mpr ⟨charts, fun h => hLeftUpper h.left_upper⟩
  rw [if_neg (signed_match (x := partition.left_upper) (y := UScalar.hcast .I16 row.cut)
    (by simpa only [cut_as_i16] using hLeftUpper))]
  by_cases hRightLower : partition.right_lower.val = (row.cut.val : Int)
  case neg =>
    have bad := signed_mismatch (x := partition.right_lower) (y := UScalar.hcast .I16 row.cut)
      (by simpa only [cut_as_i16] using hRightLower)
    rw [if_pos bad]
    exact (WP.spec_ok _).mpr ⟨charts, fun h => hRightLower h.right_lower⟩
  rw [if_neg (signed_match (x := partition.right_lower) (y := UScalar.hcast .I16 row.cut)
    (by simpa only [cut_as_i16] using hRightLower))]
  by_cases hRightUpper : partition.right_upper.val = 256
  case neg =>
    rw [if_pos (signed_mismatch (x := partition.right_upper) (y := 256#i16)
      (by simpa using hRightUpper))]
    exact (WP.spec_ok _).mpr ⟨charts, fun h => hRightUpper h.right_upper⟩
  rw [if_neg (signed_match (x := partition.right_upper) (y := 256#i16)
    (by simpa using hRightUpper))]
  have branches : PartitionMatches partition row :=
    ⟨hLeftLower, hLeftUpper, hRightLower, hRightUpper⟩
  step as ⟨cut, hCut⟩
  try simp only [U8.cast_U64_val_eq] at hCut
  change cut.val = 4 * row.cut.val at hCut
  by_cases hLower : cut < UScalar.cast .U64 bracket.lower
  · rw [if_pos hLower]
    have bad : 4 * row.cut.val < bracket.lower.val := by
      simpa only [UScalar.lt_equiv, hCut, U16.cast_U64_val_eq] using hLower
    exact (WP.spec_ok _).mpr ⟨charts, branches, fun h => (not_lt_of_ge h.lower_le_cut) bad⟩
  rw [if_neg hLower]
  by_cases hUpper : UScalar.cast .U64 bracket.upper < cut
  · rw [if_pos hUpper]
    have bad : bracket.upper.val < 4 * row.cut.val := by
      simpa only [UScalar.lt_equiv, hCut, U16.cast_U64_val_eq] using hUpper
    exact (WP.spec_ok _).mpr ⟨charts, branches, fun h => (not_lt_of_ge h.cut_le_upper) bad⟩
  rw [if_neg hUpper]
  have limitValue : (512#u64 : U64).val = 512 := rfl
  by_cases hLimit : 512#u64 < UScalar.cast .U64 bracket.upper
  · rw [if_pos hLimit]
    have bad : 512 < bracket.upper.val := by
      simpa only [UScalar.lt_equiv, U16.cast_U64_val_eq, limitValue] using hLimit
    exact (WP.spec_ok _).mpr ⟨charts, branches, fun h => (not_lt_of_ge h.upper_le_limit) bad⟩
  rw [if_neg hLimit]
  have lowerLe : bracket.lower.val ≤ 4 * row.cut.val := by
    simpa only [UScalar.le_equiv, hCut, U16.cast_U64_val_eq] using le_of_not_gt hLower
  have cutLe : 4 * row.cut.val ≤ bracket.upper.val := by
    simpa only [UScalar.le_equiv, hCut, U16.cast_U64_val_eq] using le_of_not_gt hUpper
  have upperLe : bracket.upper.val ≤ 512 := by
    simpa only [UScalar.le_equiv, U16.cast_U64_val_eq, limitValue] using le_of_not_gt hLimit
  -- The guard bounds both endpoints before the cubic sign tests.
  have lowerLeLimit : bracket.lower.val ≤ 512 := lowerLe.trans (cutLe.trans upperLe)
  step as ⟨lowerSquare, hLowerSquare⟩
  step as ⟨lowerCube, hLowerCube⟩
  have lowerCubeValue : lowerCube.val = bracket.lower.val ^ 3 := by
    rw [hLowerCube, hLowerSquare]
    simp only [U16.cast_U64_val_eq]
    ring
  have crossingValue : (6144#u64 : U64).val = 6144 := rfl
  by_cases hLowerStrict : 6144#u64 ≤ lowerCube
  · rw [if_pos hLowerStrict]
    have bad : 6144 ≤ bracket.lower.val ^ 3 := by
      simpa only [UScalar.le_equiv, lowerCubeValue, crossingValue] using hLowerStrict
    exact (WP.spec_ok _).mpr ⟨charts, branches, fun h => (not_le_of_gt h.lower_strict) bad⟩
  rw [if_neg hLowerStrict]
  step as ⟨upperSquare, hUpperSquare⟩
  step as ⟨upperCube, hUpperCube⟩
  have upperCubeValue : upperCube.val = bracket.upper.val ^ 3 := by
    rw [hUpperCube, hUpperSquare]
    simp only [U16.cast_U64_val_eq]
    ring
  by_cases hUpperStrict : upperCube ≤ 6144#u64
  · rw [if_pos hUpperStrict]
    have bad : bracket.upper.val ^ 3 ≤ 6144 := by
      simpa only [UScalar.le_equiv, upperCubeValue, crossingValue] using hUpperStrict
    exact (WP.spec_ok _).mpr ⟨charts, branches, fun h => (not_le_of_gt h.upper_strict) bad⟩
  rw [if_neg hUpperStrict]
  have crossing : BracketMatches row bracket :=
    ⟨lowerLe, cutLe, upperLe,
      by simpa only [UScalar.lt_equiv, lowerCubeValue, crossingValue] using lt_of_not_ge hLowerStrict,
      by simpa only [UScalar.lt_equiv, upperCubeValue, crossingValue] using lt_of_not_ge hUpperStrict⟩
  step as ⟨denominator, a, b, hDenominator, hA, hB⟩
  by_cases scaleMatch : row.denominator.val = rowDenominator
  case neg =>
    rw [if_pos (signed_mismatch (x := row.denominator) (y := denominator)
      (by rwa [hDenominator]))]
    exact (WP.spec_ok _).mpr ⟨charts, branches, crossing, fun h => scaleMatch h.denominator⟩
  rw [if_neg (signed_match (x := row.denominator) (y := denominator)
    (scaleMatch.trans hDenominator.symm))]
  by_cases aMatch : row.a.val = firstNumerator row.cut.val
  case neg =>
    rw [if_pos (signed_mismatch (x := row.a) (y := a) (by rwa [hA]))]
    exact (WP.spec_ok _).mpr ⟨charts, branches, crossing, fun h => aMatch h.a⟩
  rw [if_neg (signed_match (x := row.a) (y := a) (aMatch.trans hA.symm))]
  by_cases bMatch : row.b.val = secondNumerator row.cut.val
  case neg =>
    rw [if_pos (signed_mismatch (x := row.b) (y := b) (by rwa [hB]))]
    exact (WP.spec_ok _).mpr ⟨charts, branches, crossing, fun h => bMatch h.b⟩
  rw [if_neg (signed_match (x := row.b) (y := b) (bMatch.trans hB.symm))]
  have stored : RowMatches row := ⟨scaleMatch, aMatch, bMatch⟩
  have facts : ReplayFacts current field partition row bracket :=
    { toChartsMatch := charts, toPartitionMatches := branches, toBracketMatches := crossing,
      toRowMatches := stored
      first := by
        rw [stored.a, stored.denominator]
        exact first_numerator_decode row.cut.val
      second := by
        rw [stored.b, stored.denominator]
        exact second_numerator_decode row.cut.val }
  step as ⟨left, hLeft, _⟩
  step as ⟨right, hRight, _⟩
  step with radius_spec left right as ⟨radius, hRadius⟩
  -- Both distances are within the same bounded bracket.
  have radiusLe : radius.val ≤ 512 := by
    rw [hRadius, max_le_iff]
    simp only [hLeft, hRight, hCut, U16.cast_U64_val_eq]
    omega
  step as ⟨scaledUpper, hScaledUpper⟩
  have scaledUpperLe : scaledUpper.val ≤ 3 * 512 := by
    rw [hScaledUpper, U16.cast_U64_val_eq]
    exact Nat.mul_le_mul_left 3 upperLe
  have squareProductLe : scaledUpper.val * (UScalar.cast .U64 bracket.upper).val ≤ 3 * 512 * 512 := by
    rw [U16.cast_U64_val_eq]
    exact Nat.mul_le_mul scaledUpperLe upperLe
  have squareFits := squareProductLe.trans (by norm_num [U64.max_eq] : 3 * 512 * 512 ≤ U64.max)
  step with (U64.mul_spec squareFits) as ⟨scaledSquare, hScaledSquare⟩
  have scaledSquareLe : scaledSquare.val ≤ 3 * 512 * 512 := hScaledSquare ▸ squareProductLe
  have distanceProductLe := Nat.mul_le_mul scaledSquareLe radiusLe
  have distanceFits := distanceProductLe.trans (by norm_num [U64.max_eq] : 3 * 512 * 512 * 512 ≤ U64.max)
  step with (U64.mul_spec distanceFits) as ⟨scaledDistance, hScaledDistance⟩
  have debitFits : scaledDistance.val * radius.val ≤ U64.max := by
    rw [hScaledDistance]
    exact (Nat.mul_le_mul distanceProductLe radiusLe).trans (by norm_num [U64.max_eq])
  step with (U64.mul_spec debitFits) as ⟨debit, hDebit⟩
  have debitValue : debit.val = debitNumerator row bracket := by
    simp only [hDebit, hScaledDistance, hScaledSquare, hScaledUpper, hRadius, hLeft, hRight,
      hCut, U16.cast_U64_val_eq, debitNumerator]
    ring
  by_cases budgetComparison : debit ≤ budget
  · rw [if_pos budgetComparison]
    exact (WP.spec_ok _).mpr ⟨facts, debitValue, budgetComparison⟩
  · rw [if_neg budgetComparison]
    exact (WP.spec_ok _).mpr ⟨facts, debitValue, lt_of_not_ge budgetComparison⟩

/-- A certified replay proves the submitted evidence and the budget inequality. -/
theorem replay_certified {current field : SlabHeight} {partition : SlabPartition}
    {row : QuadraticStoredRow} {bracket : CrossingBracket} {budget debit : U64}
    (execution : replay_quadratic_height current field partition row bracket budget =
      ok (.Ok (.Certified debit))) :
    ReplayFacts current field partition row bracket ∧ debit.val = debitNumerator row bracket ∧
      debit.val ≤ budget.val := by
  have result := replay_spec current field partition row bracket budget
  rw [execution, WP.spec_ok] at result
  exact result

/-- An insufficient replay preserves the checked evidence and exceeds the budget. -/
theorem replay_insufficient {current field : SlabHeight} {partition : SlabPartition}
    {row : QuadraticStoredRow} {bracket : CrossingBracket} {budget debit : U64}
    (execution : replay_quadratic_height current field partition row bracket budget =
      ok (.Ok (.Insufficient debit))) :
    ReplayFacts current field partition row bracket ∧ debit.val = debitNumerator row bracket ∧
      budget.val < debit.val := by
  have result := replay_spec current field partition row bracket budget
  rw [execution, WP.spec_ok] at result
  exact result

end Max.QuadraticHeightReplayNative

/-- info: 'Max.QuadraticHeightReplayNative.replay_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.QuadraticHeightReplayNative.replay_spec
