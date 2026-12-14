import Max.Generated.NearTangentSlabSource

/-! Exact checked execution of the captured near-tangent slab emitters. -/

namespace Max.NearTangentSlabNative
open Aeneas Aeneas.Std Result WP MaxNearTangentSlabSource
set_option autoImplicit false

@[local step] private theorem grid_cube_spec : GRID_CUBE ⦃ word => word.val = 2097152 ⦄ := by
  simp only [GRID_CUBE, GRID]
  step*

@[local step] private theorem grid_fourth_spec : GRID_FOURTH ⦃ word => word.val = 268435456 ⦄ := by
  simp only [GRID_FOURTH, GRID]
  step*

@[local step] private theorem grid_sixth_spec : GRID_SIXTH ⦃ word => word.val = 4398046511104 ⦄ := by
  simp only [GRID_SIXTH]
  step*

@[local step] private theorem grid_seventh_spec : GRID_SEVENTH ⦃ word => word.val = 562949953421312 ⦄ := by
  simp only [GRID_SEVENTH, GRID]
  step*

@[local step] private theorem row_denominator_spec : ROW_DENOMINATOR ⦃ word => word.val = 189151184349560832 ⦄ := by
  simp only [ROW_DENOMINATOR]
  step*

@[local step] private theorem a_constant_spec : A_CONSTANT ⦃ word => word.val = 331014572611731456 ⦄ := by
  simp only [A_CONSTANT]
  step*

@[local step] private theorem a_linear_spec : A_LINEAR ⦃ word => word.val = 1477743627730944 ⦄ := by
  simp only [A_LINEAR, GRID]
  step*

@[local step] private theorem a_shift_spec : A_SHIFT ⦃ word => word.val = 4227858432 ⦄ := by
  simp only [A_SHIFT, GRID, DELTA_DENOMINATOR, DELTA_NUMERATOR]
  step*

@[local step] private theorem a_fourth_spec : A_FOURTH ⦃ word => word.val = 88080384 ⦄ := by
  simp only [A_FOURTH]
  step*

@[local step] private theorem b_constant_spec : B_CONSTANT ⦃ word => word.val = 94575862757720064 ⦄ := by
  simp only [B_CONSTANT, DELTA_DENOMINATOR, DELTA_NUMERATOR]
  step*

@[local step] private theorem b_cubic_spec : B_CUBIC ⦃ word => word.val = 28672 ⦄ := by
  simp only [B_CUBIC, DELTA_DENOMINATOR]
  step*

@[local step] private theorem b_fourth_spec : B_FOURTH ⦃ word => word.val = 168 ⦄ := by
  simp only [B_FOURTH, DELTA_DENOMINATOR]
  step*

@[local step] private theorem b_sixth_spec : B_SIXTH ⦃ word => word.val = 3584 ⦄ := by
  simp only [B_SIXTH]
  step*

@[local step] private theorem b_seventh_spec : B_SEVENTH ⦃ word => word.val = 24 ⦄ := by
  simp only [B_SEVENTH]
  step*

set_option maxHeartbeats 2000000 in
private theorem emit_row_spec : emit_row ⦃ words =>
    words.1.1.val = 128 ∧ words.1.2.1.val = 2 ∧ words.1.2.2.val = 3 ∧
    words.2.1.val = 189151184349560832 ∧
    words.2.2.1.val = 329536816388505600 ∧ words.2.2.2.val = -141862920114687000 ⦄ := by
  simp only [emit_row, GRID, LOWER_TICK, UPPER_TICK, DELTA_NUMERATOR, DELTA_DENOMINATOR]
  step*
  simp_all

/-- The exact captured execution returns the omitted grid bracket and the
positive-denominator exterior row. -/
theorem emit_row_exact :
    emit_row = ok ((128#i64, 2#i64, 3#i64),
      (189151184349560832#i64, 329536816388505600#i64, (-141862920114687000)#i64)) := by
  obtain ⟨⟨⟨grid, lower, upper⟩, ⟨denominator, a, b⟩⟩, execution,
    gridValue, lowerValue, upperValue, denominatorValue, aValue, bValue⟩ :=
    spec_imp_exists emit_row_spec
  have gridWord : grid = 128#i64 := IScalar.eq_of_val_eq gridValue
  have lowerWord : lower = 2#i64 := IScalar.eq_of_val_eq lowerValue
  have upperWord : upper = 3#i64 := IScalar.eq_of_val_eq upperValue
  have denominatorWord : denominator = 189151184349560832#i64 :=
    IScalar.eq_of_val_eq denominatorValue
  have aWord : a = 329536816388505600#i64 := IScalar.eq_of_val_eq aValue
  have bWord : b = (-141862920114687000)#i64 := IScalar.eq_of_val_eq bValue
  simpa only [gridWord, lowerWord, upperWord, denominatorWord, aWord, bWord] using execution

set_option maxHeartbeats 2000000 in
private theorem emit_midpoint_row_spec : emit_midpoint_row ⦃ words =>
    words.1.1.val = 128 ∧ words.1.2.1.val = 2 ∧ words.1.2.2.val = 3 ∧
    words.2.1.1.val = 5 ∧ words.2.1.2.val = 256 ∧ words.2.2.1.val = 3026418949592973312 ∧
    words.2.2.2.1.val = 5296232933659508736 ∧ words.2.2.2.2.val = -2269820706162527661 ⦄ := by
  simp only [emit_midpoint_row, GRID, LOWER_TICK, UPPER_TICK, DELTA_NUMERATOR, DELTA_DENOMINATOR]
  step* -grind by simp_all [I64.min_eq, I64.max_eq]
  simp_all

/-- The exact captured execution returns the grid bracket, its midpoint as a
numerator and denominator, and the positive-denominator midpoint row. -/
theorem emit_midpoint_row_exact :
    emit_midpoint_row = ok ((128#i64, 2#i64, 3#i64), (5#i64, 256#i64),
      (3026418949592973312#i64, 5296232933659508736#i64, (-2269820706162527661)#i64)) := by
  obtain ⟨⟨⟨grid, lower, upper⟩, ⟨cutNumerator, cutDenominator⟩, ⟨denominator, a, b⟩⟩, execution,
    gridValue, lowerValue, upperValue, cutNumeratorValue, cutDenominatorValue,
    denominatorValue, aValue, bValue⟩ := spec_imp_exists emit_midpoint_row_spec
  have gridWord : grid = 128#i64 := IScalar.eq_of_val_eq gridValue
  have lowerWord : lower = 2#i64 := IScalar.eq_of_val_eq lowerValue
  have upperWord : upper = 3#i64 := IScalar.eq_of_val_eq upperValue
  have cutNumeratorWord : cutNumerator = 5#i64 := IScalar.eq_of_val_eq cutNumeratorValue
  have cutDenominatorWord : cutDenominator = 256#i64 := IScalar.eq_of_val_eq cutDenominatorValue
  have denominatorWord : denominator = 3026418949592973312#i64 :=
    IScalar.eq_of_val_eq denominatorValue
  have aWord : a = 5296232933659508736#i64 := IScalar.eq_of_val_eq aValue
  have bWord : b = (-2269820706162527661)#i64 := IScalar.eq_of_val_eq bValue
  simpa only [gridWord, lowerWord, upperWord, cutNumeratorWord, cutDenominatorWord,
    denominatorWord, aWord, bWord] using execution

@[local step] private theorem widen_i64_spec (word : I64) :
    lift (IScalar.cast .I128 word) ⦃ wide => wide.val = word.val ⦄ := by
  simpa only [lift, WP.spec_ok] using
    IScalar.val_mod_pow_greater_numBits .I128 word (by decide)

set_option maxHeartbeats 2000000 in
private theorem emit_height_dependent_midpoint_row_spec :
    emit_height_dependent_midpoint_row ⦃ words =>
      words.1.1.val = 128 ∧ words.1.2.1.val = 2 ∧ words.1.2.2.val = 3 ∧
      words.2.1.1.val = 5 ∧ words.2.1.2.val = 256 ∧
      words.2.2.1.val = 113336795588871485128704 ∧
      words.2.2.2.1.val = 198339383737319751155712 ∧
      words.2.2.2.2.val = -42501379410198571131067 ⦄ := by
  simp only [emit_height_dependent_midpoint_row, GRID, LOWER_TICK, UPPER_TICK,
    DELTA_NUMERATOR, DELTA_DENOMINATOR]
  step* -grind by simp_all [I128.min_eq, I128.max_eq]
  simp_all

/-- The captured height-dependent emitter returns the bracket and midpoint in
64-bit words and the exact scaled row in 128-bit words. -/
theorem emit_height_dependent_midpoint_row_exact :
    emit_height_dependent_midpoint_row = ok ((128#i64, 2#i64, 3#i64), (5#i64, 256#i64),
      (113336795588871485128704#i128, 198339383737319751155712#i128,
        (-42501379410198571131067)#i128)) := by
  obtain ⟨⟨⟨grid, lower, upper⟩, ⟨cutNumerator, cutDenominator⟩, ⟨denominator, a, b⟩⟩, execution,
    gridValue, lowerValue, upperValue, cutNumeratorValue, cutDenominatorValue,
    denominatorValue, aValue, bValue⟩ := spec_imp_exists emit_height_dependent_midpoint_row_spec
  have gridWord : grid = 128#i64 := IScalar.eq_of_val_eq gridValue
  have lowerWord : lower = 2#i64 := IScalar.eq_of_val_eq lowerValue
  have upperWord : upper = 3#i64 := IScalar.eq_of_val_eq upperValue
  have cutNumeratorWord : cutNumerator = 5#i64 := IScalar.eq_of_val_eq cutNumeratorValue
  have cutDenominatorWord : cutDenominator = 256#i64 := IScalar.eq_of_val_eq cutDenominatorValue
  have denominatorWord : denominator = 113336795588871485128704#i128 :=
    IScalar.eq_of_val_eq denominatorValue
  have aWord : a = 198339383737319751155712#i128 := IScalar.eq_of_val_eq aValue
  have bWord : b = (-42501379410198571131067)#i128 := IScalar.eq_of_val_eq bValue
  simpa only [gridWord, lowerWord, upperWord, cutNumeratorWord, cutDenominatorWord,
    denominatorWord, aWord, bWord] using execution

set_option maxHeartbeats 2000000 in
private theorem emit_quadratic_height_midpoint_row_spec :
    emit_quadratic_height_midpoint_row ⦃ words =>
      words.1.1.val = 128 ∧ words.1.2.1.val = 2 ∧ words.1.2.2.val = 3 ∧
      words.2.1.1.val = 5 ∧ words.2.1.2.val = 256 ∧
      words.2.2.1.val = 7605903601369376408980219232256 ∧
      words.2.2.2.1.val = 13310330729071602904822519431168 ∧
      words.2.2.2.2.val = -1822253177981544174625138330321 ⦄ := by
  simp only [emit_quadratic_height_midpoint_row, quadratic_height_row, GRID, LOWER_TICK, UPPER_TICK,
    DELTA_NUMERATOR, DELTA_DENOMINATOR]
  step* -grind by simp_all [I128.min_eq, I128.max_eq]
  simp_all

/-- The captured quadratic-height emitter returns the grid bracket, its
midpoint, and the exact scaled row. -/
theorem emit_quadratic_height_midpoint_row_exact :
    emit_quadratic_height_midpoint_row = ok ((128#i64, 2#i64, 3#i64), (5#i64, 256#i64),
      (7605903601369376408980219232256#i128, 13310330729071602904822519431168#i128,
        (-1822253177981544174625138330321)#i128)) := by
  obtain ⟨⟨⟨grid, lower, upper⟩, ⟨cutNumerator, cutDenominator⟩, ⟨denominator, a, b⟩⟩, execution,
    gridValue, lowerValue, upperValue, cutNumeratorValue, cutDenominatorValue,
    denominatorValue, aValue, bValue⟩ := spec_imp_exists emit_quadratic_height_midpoint_row_spec
  have gridWord : grid = 128#i64 := IScalar.eq_of_val_eq gridValue
  have lowerWord : lower = 2#i64 := IScalar.eq_of_val_eq lowerValue
  have upperWord : upper = 3#i64 := IScalar.eq_of_val_eq upperValue
  have cutNumeratorWord : cutNumerator = 5#i64 := IScalar.eq_of_val_eq cutNumeratorValue
  have cutDenominatorWord : cutDenominator = 256#i64 := IScalar.eq_of_val_eq cutDenominatorValue
  have denominatorWord : denominator = 7605903601369376408980219232256#i128 :=
    IScalar.eq_of_val_eq denominatorValue
  have aWord : a = 13310330729071602904822519431168#i128 := IScalar.eq_of_val_eq aValue
  have bWord : b = (-1822253177981544174625138330321)#i128 := IScalar.eq_of_val_eq bValue
  simpa only [gridWord, lowerWord, upperWord, cutNumeratorWord, cutDenominatorWord,
    denominatorWord, aWord, bWord] using execution

theorem denominator_positive : 0 < (189151184349560832#i64 : I64).val := by decide

/-- Integer cross products check that the gap changes sign inside the emitted
bracket at the fixed offset 3 / 1048576. -/
theorem bracket_straddles :
    (2#i64 : I64).val ^ 3 * 1048576 < 6 * (128#i64 : I64).val ^ 3 ∧
      6 * (128#i64 : I64).val ^ 3 < (3#i64 : I64).val ^ 3 * 1048576 := by decide

end Max.NearTangentSlabNative

/-- info: 'Max.NearTangentSlabNative.emit_row_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabNative.emit_row_exact

/-- info: 'Max.NearTangentSlabNative.emit_midpoint_row_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabNative.emit_midpoint_row_exact

/-- info: 'Max.NearTangentSlabNative.emit_height_dependent_midpoint_row_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabNative.emit_height_dependent_midpoint_row_exact

/-- info: 'Max.NearTangentSlabNative.emit_quadratic_height_midpoint_row_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.NearTangentSlabNative.emit_quadratic_height_midpoint_row_exact
