import Navier.Stokes3FrameInitCapture.PhaseGeometry

/-! Actual word carries, all axes, physical units, and checked refusal controls. -/

open Aeneas Aeneas.Std Result
open NavierStokes3ViscosityProducerCapture
open NavierStokes3ViscosityProducerCapture.cartesian.stokes3.certificate.observation

namespace Navier.Stokes3FrameInitCapture.PhaseTurnRegressions

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open Frequency (coordinate)
open PhaseTurn (Turn Span Patch Phase)

private def three {T : Type} (a b c : T) : Array T 3#usize := Array.make 3#usize [a, b, c]
private def two {T : Type} (a b : T) : Array T 2#usize := Array.make 2#usize [a, b]
private def turn (n d : U32) : Turn := ⟨n, d⟩
private def span (n d : U32) : Span := ⟨n, d⟩
private def thirds : Array Turn 3#usize := three (turn 1#u32 3#u32) (turn 1#u32 3#u32) (turn 1#u32 3#u32)
private def ones32 : PhaseFrequency.Modes := three 1#i32 1#i32 1#i32
private def ones64 : PhaseFrequency.Frequencies := three 1#i64 1#i64 1#i64

private def thirdsPatch (axis : PhaseTurn.Axis)
    (orientation : cartesian.stokes3.stress.patch.PatchOrientation3) : Patch :=
  ⟨axis, orientation, turn 1#u32 3#u32, two (turn 1#u32 3#u32) (turn 1#u32 3#u32),
    two (span 2#u32 3#u32) (span 2#u32 3#u32)⟩

private theorem call_from_floor (k : I128) (n d out : U64) (positive : 0 < d.val)
    (value : ⌊(2^64 : ℚ) * Int.fract (PhaseWord.target k n d)⌋ = (out.val : Int)) :
    row.word k n d = ok out := by
  obtain ⟨actual, called, meaning⟩ := PhaseWord.word_returns k n d positive
  have same : actual = out := UScalar.eq_of_val_eq (by exact_mod_cast meaning.trans value)
  simpa only [same] using called

private theorem raw_thirds : row.raw_phase_word ones32 thirds = ok 18446744073709551615#u64 := by
  have calls (i : Fin 3) : PhaseTurn.Internal.rawCall ones32 thirds i = ok 6148914691236517205#u64 := by
    fin_cases i <;> unfold PhaseTurn.Internal.rawCall <;> apply call_from_floor
    all_goals norm_num [PhaseWord.target, Int.fract, PhaseTurn.Internal.signed32,
      PhaseTurn.Internal.wide32, coordinate, three, ones32, thirds, turn, Array.make]
  have actual := PhaseTurn.Internal.raw_calls ones32 thirds _ _ _ (calls 0) (calls 1) (calls 2)
  convert actual using 1
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  norm_num [core.num.U64.wrapping_add_val_eq, UScalar.size, U64.size, U64.numBits]

private theorem midpoint_thirds (axis : PhaseTurn.Axis)
    (orientation : cartesian.stokes3.stress.patch.PatchOrientation3) :
    row.midpoint_word (thirdsPatch axis orientation) ones64 = ok 12297829382473034409#u64 := by
  have plane : PhaseTurn.Internal.planeCall (thirdsPatch axis orientation) ones64 = ok 6148914691236517205#u64 := by
    cases axis <;> unfold PhaseTurn.Internal.planeCall <;> apply call_from_floor
    all_goals norm_num [PhaseWord.target, Int.fract, PhaseTurn.Internal.signed64,
      PhaseTurn.Internal.wide32, coordinate, three, ones64, thirdsPatch, turn, PhaseTurn.axisIndex, Array.make]
  have starts (t : Fin 2) : PhaseTurn.Internal.startCall axis ones64 (thirdsPatch axis orientation).starts t =
      ok 6148914691236517205#u64 := by
    cases axis <;> fin_cases t <;> unfold PhaseTurn.Internal.startCall <;> apply call_from_floor
    all_goals norm_num [PhaseWord.target, Int.fract, PhaseTurn.Internal.signed64,
      PhaseTurn.Internal.wide32, coordinate, three, ones64, thirdsPatch, turn, two,
      PhaseTurn.tangent, PhaseTurn.axisIndex, PhaseTurn.coordinateTwo, Array.make]
  have spans (t : Fin 2) : PhaseTurn.Internal.spanCall axis ones64 (thirdsPatch axis orientation).spans t =
      ok 6148914691236517205#u64 := by
    cases axis <;> fin_cases t <;> unfold PhaseTurn.Internal.spanCall <;> apply call_from_floor
    all_goals norm_num [PhaseWord.target, Int.fract, PhaseTurn.Internal.signed64,
      PhaseTurn.Internal.wide32, PhaseTurn.Internal.doubled_value, coordinate, three, ones64,
      thirdsPatch, span, two, PhaseTurn.tangent, PhaseTurn.axisIndex, PhaseTurn.coordinateTwo, Array.make]
  have actual := PhaseTurn.Internal.midpoint_calls (thirdsPatch axis orientation) ones64 _ _ _ _ _
    plane (starts 0) (spans 0) (starts 1) (spans 1)
  convert actual using 1
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  norm_num [core.num.U64.wrapping_add_val_eq, UScalar.size, U64.size, U64.numBits]

theorem eight_floor_call_all_axes (axis : PhaseTurn.Axis)
    (orientation : cartesian.stokes3.stress.patch.PatchOrientation3) :
    row.frame_turn ones32 ones64 ⟨thirdsPatch axis orientation, thirds⟩ = ok 12297829382473034408#u64 := by
  rw [row.frame_turn, raw_thirds, bind_tc_ok, midpoint_thirds, bind_tc_ok]
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  norm_num [core.num.U64.wrapping_add_val_eq, UScalar.size, U64.size, U64.numBits]

theorem eight_floor_nonzero_error (axis : PhaseTurn.Axis)
    (orientation : cartesian.stokes3.stress.patch.PatchOrientation3) :
    PhaseTurn.originalTurns ones32 ones64 ⟨thirdsPatch axis orientation, thirds⟩ = 8 / 3 ∧
      PhaseTurn.originalTurns ones32 ones64 ⟨thirdsPatch axis orientation, thirds⟩ - (2 : Int) -
        PhaseWord.represented 12297829382473034408#u64 = 8 / (3 * (2^64 : ℚ)) ∧
      0 < PhaseTurn.originalTurns ones32 ones64 ⟨thirdsPatch axis orientation, thirds⟩ - (2 : Int) -
        PhaseWord.represented 12297829382473034408#u64 ∧
      PhaseTurn.originalTurns ones32 ones64 ⟨thirdsPatch axis orientation, thirds⟩ - (2 : Int) -
        PhaseWord.represented 12297829382473034408#u64 < 8 / (2^64 : ℚ) := by
  cases axis <;> norm_num [PhaseTurn.originalTurns, PhaseTurn.inputTurns, PhaseTurn.midpointTurns,
    PhaseTurn.axisIndex, PhaseTurn.tangent, PhaseTurn.turnValue, PhaseTurn.halfSpan,
    PhaseTurn.coordinateTwo, coordinate, thirdsPatch, thirds, ones32, ones64, turn, span,
    three, two, Array.make, Fin.sum_univ_three, PhaseWord.represented]

theorem orientation_ignored (patch : Patch) (orientation : cartesian.stokes3.stress.patch.PatchOrientation3)
    (l : PhaseFrequency.Frequencies) :
    row.midpoint_word { patch with orientation := orientation } l = row.midpoint_word patch l := rfl

private def extrema32 : PhaseFrequency.Modes := three (-2147483648)#i32 2147483647#i32 0#i32
private def extrema64 : PhaseFrequency.Frequencies := three (-9223372036854775808)#i64 9223372036854775807#i64 0#i64
private def noncanonicalPhases : Array Turn 3#usize :=
  three (turn 5#u32 3#u32) (turn 4294967295#u32 1#u32) (turn 0#u32 4294967295#u32)
private def extremaPatch (axis : PhaseTurn.Axis) : Patch :=
  ⟨axis, .Negative, turn 5#u32 3#u32, two (turn 7#u32 3#u32) (turn 0#u32 1#u32),
    two (span 4294967295#u32 4294967295#u32) (span 1#u32 1#u32)⟩

theorem noncanonical_signed_extrema (axis : PhaseTurn.Axis) :
    (noncanonicalPhases.val[0]'(by decide)).denominator.val <
      (noncanonicalPhases.val[0]'(by decide)).numerator.val ∧
    ∃ word, row.frame_turn extrema32 extrema64 ⟨extremaPatch axis, noncanonicalPhases⟩ = ok word ∧
      PhaseTurn.Lifted (PhaseTurn.originalTurns extrema32 extrema64 ⟨extremaPatch axis, noncanonicalPhases⟩)
        word (8 / (2^64 : ℚ)) := by
  refine ⟨by decide, PhaseTurn.frame_turn_returns _ _ _ ?_ ?_⟩
  · intro i; fin_cases i <;> norm_num [noncanonicalPhases, coordinate, three, turn, Array.make]
  · refine ⟨by norm_num [extremaPatch, turn], ?_, ?_⟩
    all_goals intro i; fin_cases i <;> norm_num [extremaPatch, PhaseTurn.coordinateTwo, two, turn, span, Array.make]

theorem doubled_maximal_stored_denominator :
    2#u64 * PhaseTurn.Internal.wide32 4294967295#u32 = ok 8589934590#u64 := by
  have called := PhaseTurn.Internal.doubling_call 4294967295#u32
  convert called using 1
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  norm_num [PhaseTurn.Internal.doubled_value]

private def mode : PhaseFrequency.Modes := three 2#i32 (-3)#i32 1#i32
private def lattice : PhaseFrequency.Frequencies := three 2#i64 (-3)#i64 1#i64
private def identity : PhaseFrequency.Matrix := three
  (three 1#i64 0#i64 0#i64) (three 0#i64 1#i64 0#i64) (three 0#i64 0#i64 1#i64)

private theorem row_control (r : PhaseFrequency.Frequencies) (m : PhaseFrequency.Modes) (a b c : I64)
    (first : PhaseFrequency.Internal.step 0#i64 (coordinate r 0) (coordinate m 0) = some a)
    (second : PhaseFrequency.Internal.step a (coordinate r 1) (coordinate m 1) = some b)
    (third : PhaseFrequency.Internal.step b (coordinate r 2) (coordinate m 2) = some c) :
    row.frame_frequency_row r m = ok (.Ok c) := by
  rw [PhaseFrequency.Internal.row_equation]
  simp only [first, second, third]

private theorem row_refuses_first (r : PhaseFrequency.Frequencies) (m : PhaseFrequency.Modes)
    (refused : PhaseFrequency.Internal.step 0#i64 (coordinate r 0) (coordinate m 0) = none) :
    row.frame_frequency_row r m = ok (.Err cartesian.stokes3.certificate.CertificateRefusal.Capacity) := by
  rw [PhaseFrequency.Internal.row_equation, refused]

private theorem row_refuses_second (r : PhaseFrequency.Frequencies) (m : PhaseFrequency.Modes) (first : I64)
    (entered : PhaseFrequency.Internal.step 0#i64 (coordinate r 0) (coordinate m 0) = some first)
    (refused : PhaseFrequency.Internal.step first (coordinate r 1) (coordinate m 1) = none) :
    row.frame_frequency_row r m = ok (.Err cartesian.stokes3.certificate.CertificateRefusal.Capacity) := by
  rw [PhaseFrequency.Internal.row_equation]
  simp only [entered, refused]

private theorem matrix_control (matrix : PhaseFrequency.Matrix) (m : PhaseFrequency.Modes) (a b c : I64)
    (first : row.frame_frequency_row (coordinate matrix 0) m = ok (.Ok a))
    (second : row.frame_frequency_row (coordinate matrix 1) m = ok (.Ok b))
    (third : row.frame_frequency_row (coordinate matrix 2) m = ok (.Ok c)) :
    row.frame_frequency matrix m = ok (.Ok (three a b c)) := by
  unfold row.frame_frequency
  simp only [PhaseFrequency.Internal.index_zero, PhaseFrequency.Internal.index_one,
    PhaseFrequency.Internal.index_two, bind_tc_ok, first, second, third,
    core.result.Result.Insts.CoreOpsTry.branch]
  rfl

theorem actual_matrix_product : row.frame_frequency identity mode = ok (.Ok lattice) := by
  apply matrix_control
  · apply row_control (a := 2#i64) (b := 2#i64) <;> decide
  · apply row_control (a := 0#i64) (b := (-3)#i64) <;> decide
  · apply row_control (a := 0#i64) (b := 0#i64) <;> decide

theorem product_cancellation_refuses :
    PhaseFrequency.dot (three 9223372036854775807#i64 9223372036854775807#i64 0#i64)
      (three 2#i32 (-2)#i32 0#i32) = 0 ∧
    row.frame_frequency_row (three 9223372036854775807#i64 9223372036854775807#i64 0#i64)
      (three 2#i32 (-2)#i32 0#i32) = ok (.Err cartesian.stokes3.certificate.CertificateRefusal.Capacity) := by
  constructor
  · norm_num [PhaseFrequency.dot, coordinate, three, Array.make]
  · apply row_refuses_first; decide

theorem partial_sum_cancellation_refuses :
    PhaseFrequency.dot (three 9223372036854775807#i64 1#i64 (-1)#i64) ones32 = 9223372036854775807 ∧
    row.frame_frequency_row (three 9223372036854775807#i64 1#i64 (-1)#i64) ones32 =
      ok (.Err cartesian.stokes3.certificate.CertificateRefusal.Capacity) := by
  constructor
  · norm_num [PhaseFrequency.dot, coordinate, three, ones32, Array.make]
  · apply row_refuses_second (first := 9223372036854775807#i64) <;> decide

theorem disappearing_component :
    row.frame_frequency (three (three 0#i64 0#i64 0#i64)
      (three 0#i64 1#i64 0#i64) (three 0#i64 0#i64 1#i64)) mode =
        ok (.Ok (three 0#i64 (-3)#i64 1#i64)) := by
  apply matrix_control
  · apply row_control (a := 0#i64) (b := 0#i64) <;> decide
  · apply row_control (a := 0#i64) (b := (-3)#i64) <;> decide
  · apply row_control (a := 0#i64) (b := 0#i64) <;> decide

private def lengths : Frequency.Lengths := three ⟨2#i128, 1#i128⟩ ⟨3#i128, 1#i128⟩ ⟨5#i128, 1#i128⟩
private def scales : PhaseFrequency.Frequencies := three 15#i64 10#i64 6#i64
private def physicalPatch : Patch := ⟨.X, .Positive, turn 1#u32 7#u32,
  two (turn 2#u32 11#u32) (turn 3#u32 13#u32), two (span 4#u32 15#u32) (span 6#u32 25#u32)⟩

private theorem lengths_positive : Frequency.PositiveStored lengths := by intro i; fin_cases i <;> decide
private theorem common : Frequency.CommonScale lengths scales 30#i64 := by
  refine ⟨by decide, ?_⟩; intro i; fin_cases i <;> decide
private theorem physical_patch_positive : PhaseTurn.PositivePatch physicalPatch := by
  refine ⟨by decide, ?_, ?_⟩ <;> intro i <;> fin_cases i <;> decide
private theorem thirds_positive : PhaseTurn.PositivePhases thirds := by intro i; fin_cases i <;> decide

theorem physical_midpoint_coordinates :
    PhaseGeometry.midpoint lengths physicalPatch 0 = 2 / 7 ∧
      PhaseGeometry.midpoint lengths physicalPatch 1 = 52 / 55 ∧
      PhaseGeometry.midpoint lengths physicalPatch 2 = 114 / 65 := by
  norm_num [PhaseGeometry.midpoint, PhaseGeometry.physicalLength, PhaseGeometry.midpointTurn,
    physicalPatch, lengths, coordinate, PhaseTurn.axisIndex, PhaseTurn.tangent,
    PhaseTurn.coordinateTwo, PhaseTurn.turnValue, PhaseTurn.halfSpan, turn, span, three, two, Array.make, Fin.ext_iff]

theorem actual_physical_angle : PhaseGeometry.physicalAngle lengths scales 30#i64 mode lattice
    ⟨physicalPatch, thirds⟩ = -15464 * Real.pi / 25025 := by
  rw [PhaseGeometry.physical_angle_eq lengths scales 30#i64 mode lattice _ lengths_positive common]
  norm_num [PhaseTurn.originalTurns, PhaseTurn.inputTurns, PhaseTurn.midpointTurns, PhaseTurn.axisIndex,
    PhaseTurn.tangent, coordinate, PhaseTurn.coordinateTwo, PhaseTurn.turnValue, PhaseTurn.halfSpan,
    physicalPatch, mode, lattice, thirds, turn, span, three, two, Array.make, Fin.sum_univ_three]
  ring

theorem actual_physical_turn : ∃ word, row.frame_turn mode lattice ⟨physicalPatch, thirds⟩ = ok word ∧
    ∃ winding : Int, 0 ≤ -15464 * Real.pi / 25025 - 2 * Real.pi * winding -
      2 * Real.pi * (PhaseWord.represented word : ℝ) ∧
      -15464 * Real.pi / 25025 - 2 * Real.pi * winding -
        2 * Real.pi * (PhaseWord.represented word : ℝ) < 16 * Real.pi / 2^64 := by
  obtain ⟨word, called, meaning⟩ := PhaseTurn.frame_turn_returns mode lattice ⟨physicalPatch, thirds⟩
    thirds_positive physical_patch_positive
  refine ⟨word, called, ?_⟩
  have physical := PhaseGeometry.physical_angle_successful lengths scales 30#i64 mode lattice _ word
    lengths_positive common thirds_positive physical_patch_positive called
  simpa only [actual_physical_angle] using physical

end Navier.Stokes3FrameInitCapture.PhaseTurnRegressions

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTurnRegressions.eight_floor_call_all_axes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTurnRegressions.eight_floor_call_all_axes

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTurnRegressions.eight_floor_nonzero_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTurnRegressions.eight_floor_nonzero_error

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTurnRegressions.orientation_ignored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTurnRegressions.orientation_ignored

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTurnRegressions.noncanonical_signed_extrema' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTurnRegressions.noncanonical_signed_extrema

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTurnRegressions.doubled_maximal_stored_denominator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTurnRegressions.doubled_maximal_stored_denominator

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTurnRegressions.actual_matrix_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTurnRegressions.actual_matrix_product

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTurnRegressions.product_cancellation_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTurnRegressions.product_cancellation_refuses

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTurnRegressions.partial_sum_cancellation_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTurnRegressions.partial_sum_cancellation_refuses

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTurnRegressions.disappearing_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTurnRegressions.disappearing_component

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTurnRegressions.physical_midpoint_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTurnRegressions.physical_midpoint_coordinates

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTurnRegressions.actual_physical_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTurnRegressions.actual_physical_angle

/-- info: 'Navier.Stokes3FrameInitCapture.PhaseTurnRegressions.actual_physical_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3FrameInitCapture.PhaseTurnRegressions.actual_physical_turn
