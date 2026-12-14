import Max.Arithmetic.RationalEnvelopeViolationAdmission
import Max.BackwardEuler.SwitchedQuadraticReadCapture

/-! # Exact verdicts for the public rational envelope capture

Import both admission proofs to check that the captures can be used together.
-/

namespace Max.RationalEnvelopeViolationSourceControls

open Aeneas Aeneas.Std Result ControlFlow
open MaxRationalEnvelopeViolationSource.rational_envelope_violation
open Max.RationalEnvelopeViolationCapture
open Max.RemeshingQuadraticEnvelope (checkRationalGeneratorViolation)

set_option autoImplicit false

private abbrev Row := Array I64 4#usize
private abbrev Piece := Array Row 4#usize

private def row (a b c d : I64) : Row := Array.make 4#usize [a, b, c, d]

private def diagonalPiece (a b c d : I64) : Piece :=
  Array.make 4#usize [
    row a 0#i64 0#i64 0#i64, row 0#i64 b 0#i64 0#i64,
    row 0#i64 0#i64 c 0#i64, row 0#i64 0#i64 0#i64 d]

private def mixedPiece (s : I64) : Piece :=
  Array.make 4#usize [
    row 0#i64 0#i64 0#i64 0#i64, row 0#i64 (-1)#i64 s 0#i64,
    row 0#i64 s (-1)#i64 0#i64, row 0#i64 0#i64 0#i64 0#i64]

private def generator : Array (Array I64 3#usize) 3#usize :=
  Array.make 3#usize [
    Array.make 3#usize [0#i64, 0#i64, 0#i64],
    Array.make 3#usize [0#i64, 1#i64, 0#i64],
    Array.make 3#usize [0#i64, 0#i64, 1#i64]]

private def companionPiece : Piece := diagonalPiece 2#i64 (-5)#i64 (-1)#i64 0#i64

private def companionModel : Model :=
  ⟨generator, 1#u32,
    ⟨[diagonalPiece 0#i64 (-1)#i64 1#i64 0#i64, diagonalPiece (-2)#i64 3#i64 (-1)#i64 0#i64,
      companionPiece, mixedPiece (-1)#i64, mixedPiece 1#i64], by scalar_tac⟩,
    2#u32⟩

private def companionWitness : Witness :=
  ⟨2#usize, Array.make 4#usize [3#i64, 2#i64, 0#i64, 0#i64], 2#u32⟩

private def companionVector : Array I128 4#usize :=
  Array.make 4#usize [3#i128, 2#i128, 0#i128, 0#i128]

private def companionImage : Array I128 4#usize :=
  Array.make 4#usize [6#i128, (-10)#i128, 0#i128, 0#i128]

private def companionDirection : Array I128 4#usize :=
  Array.make 4#usize [0#i128, 2#i128, 0#i128, 0#i128]

private def companionTick :=
  check_activity_loop.body companionModel.pieces companionWitness.piece companionVector (-2)#i128

private theorem advance (i j : Usize) (successor : i.val + 1 = j.val) :
    i + 1#usize = ok j := by
  obtain ⟨out, ran, value⟩ := WP.spec_imp_exists
    (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  have eq : out.val = j.val := by scalar_tac
  rwa [UScalar.eq_of_val_eq eq] at ran

private theorem competitor_step (i j : Usize) (entry : Piece) (hn : Array I128 4#usize)
    (score : I128) (inRange : i < companionModel.pieces.len)
    (other : i != companionWitness.piece) (successor : i.val + 1 = j.val)
    (found : companionModel.pieces.index_usize i = ok entry)
    (evaluated : piece_score entry companionVector = ok (some (hn, score)))
    (noHigher : ¬ score > (-2)#i128) : companionTick i = ok (.cont j) := by
  simp only [companionTick, check_activity_loop.body, if_pos inRange, if_pos other,
    found, bind_tc_ok, evaluated, advance i j successor]
  change (if score > (-2)#i128 then
    ok (done (core.result.Result.Err (Error.InactivePiece i))) else ok (cont j)) = _
  rw [if_neg noHigher]

set_option maxRecDepth 8192 in
private theorem companion_activity :
    check_activity companionModel.pieces companionWitness.piece companionVector (-2)#i128 =
      ok (.Ok ()) := by
  have s0 := competitor_step 0#usize 1#usize (diagonalPiece 0#i64 (-1)#i64 1#i64 0#i64)
    (Array.make 4#usize [0#i128, (-2)#i128, 0#i128, 0#i128]) (-4)#i128
    (by decide) (by decide) (by decide) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
    (by decide)
  have s1 := competitor_step 1#usize 2#usize (diagonalPiece (-2)#i64 3#i64 (-1)#i64 0#i64)
    (Array.make 4#usize [(-6)#i128, 6#i128, 0#i128, 0#i128]) (-6)#i128
    (by decide) (by decide) (by decide) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
    (by decide)
  have s2 : companionTick 2#usize = ok (.cont 3#usize) := by
    have inside : 2#usize < Slice.len companionModel.pieces := by decide
    have same : ¬ (2#usize != companionWitness.piece : Bool) := by decide
    simp only [companionTick, check_activity_loop.body, if_pos inside, if_neg same,
      advance 2#usize 3#usize (by decide), bind_tc_ok]
  have s3 := competitor_step 3#usize 4#usize (mixedPiece (-1)#i64)
    (Array.make 4#usize [0#i128, (-2)#i128, (-2)#i128, 0#i128]) (-4)#i128
    (by decide) (by decide) (by decide) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
    (by decide)
  have s4 := competitor_step 4#usize 5#usize (mixedPiece 1#i64)
    (Array.make 4#usize [0#i128, (-2)#i128, 2#i128, 0#i128]) (-4)#i128
    (by decide) (by decide) (by decide) (by with_unfolding_all rfl) (by with_unfolding_all rfl)
    (by decide)
  have s5 : companionTick 5#usize = ok (.done (.Ok ())) := by with_unfolding_all rfl
  change loop companionTick 0#usize = _
  rw [loop.eq_1, s0]
  change loop companionTick 1#usize = _
  rw [loop.eq_1, s1]
  change loop companionTick 2#usize = _
  rw [loop.eq_1, s2]
  change loop companionTick 3#usize = _
  rw [loop.eq_1, s3]
  change loop companionTick 4#usize = _
  rw [loop.eq_1, s4]
  change loop companionTick 5#usize = _
  rw [loop.eq_1, s5]

set_option maxRecDepth 8192 in
/-- The captured replay admits the rational companion from the five-piece fixture. -/
theorem companion_admitted :
    verify companionModel companionWitness = ok (.Ok ⟨companionModel, companionWitness⟩) := by
  have hlen₀ : Slice.len companionModel.pieces ≠ 0#usize := by with_unfolding_all decide
  have hlen₁ : ¬ Slice.len companionModel.pieces > MAX_PIECES := by with_unfolding_all decide
  have hindex : ¬ companionWitness.piece ≥ Slice.len companionModel.pieces := by
    with_unfolding_all decide
  have hg : companionModel.generator_denominator ≠ 0#u32 := by decide
  have hp : companionModel.piece_denominator ≠ 0#u32 := by decide
  have hr : companionWitness.denominator ≠ 0#u32 := by decide
  have widened : widen4 companionWitness.numerators = ok companionVector := by
    with_unfolding_all rfl
  have selected : Slice.index_usize companionModel.pieces companionWitness.piece =
      ok companionPiece := by with_unfolding_all rfl
  have score : piece_score companionPiece companionVector =
      ok (some (companionImage, (-2)#i128)) := by with_unfolding_all rfl
  have action : generator_action companionModel.generator companionVector =
      ok (some companionDirection) := by with_unfolding_all rfl
  have derivative : derivative_numerator companionPiece companionVector
      companionImage companionDirection = ok (some (-40)#i128) := by with_unfolding_all rfl
  have sign : ¬ (-40)#i128 ≥ 0#i128 := by decide
  simp only [verify, if_neg hlen₀, if_neg hlen₁, if_neg hindex, if_neg hg, if_neg hp, if_neg hr,
    widened, selected, score, bind_tc_ok]
  with_unfolding_all change (do
    match ← check_activity companionModel.pieces companionWitness.piece companionVector (-2)#i128 with
    | .Ok _ =>
      match ← generator_action companionModel.generator companionVector with
      | none => ok (core.result.Result.Err Error.GeneratorActionOverflow)
      | some v =>
        match ← derivative_numerator companionPiece companionVector companionImage v with
        | none => ok (core.result.Result.Err Error.DerivativeOverflow)
        | some derivative =>
          if derivative ≥ 0#i128 then ok (core.result.Result.Err Error.NonpositiveDerivative)
          else ok (core.result.Result.Ok (Admitted.mk companionModel companionWitness))
    | .Err error => ok (core.result.Result.Err error)) = _
  simp only [companion_activity, action, derivative, if_neg sign, bind_tc_ok]

/-- The accepted companion has the same verdict in the exact rational checker. -/
theorem companion_rational_violation :
    ∃ inBounds : companionWitness.piece.val < companionModel.pieces.val.length,
      checkRationalGeneratorViolation (decodeGenerator companionModel) (decodePiece companionModel)
        ⟨companionWitness.piece.val, inBounds⟩ (decodePoint companionWitness) = true :=
  checkRationalGeneratorViolation_of_verify companion_admitted

private def maxEntry : I64 := 9223372036854775807#i64

private def overflowingModel : Model :=
  ⟨generator, 1#u32, ⟨[diagonalPiece maxEntry 0#i64 0#i64 0#i64], by scalar_tac⟩, 1#u32⟩

private def overflowingWitness : Witness :=
  ⟨0#usize, Array.make 4#usize [maxEntry, 0#i64, 0#i64, 0#i64], 1#u32⟩

set_option maxRecDepth 8192 in
/-- The cited score exceeds the signed range before the competitor scan. -/
theorem score_overflow_refused :
    verify overflowingModel overflowingWitness = ok (.Err (.PieceScoreOverflow 0#usize)) := by
  with_unfolding_all rfl

end Max.RationalEnvelopeViolationSourceControls
