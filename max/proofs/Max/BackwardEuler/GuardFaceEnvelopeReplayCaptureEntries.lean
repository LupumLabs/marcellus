import Max.BackwardEuler.GuardFaceEnvelopeReplayCaptureDecode

/-! # Entrywise meanings of the captured PSD, face correction and rate arithmetic -/

namespace Max.GuardFaceEnvelopeReplayCapture

open Aeneas Aeneas.Std Result
open MaxGuardFaceEnvelopeReplaySource MaxGuardFaceEnvelopeReplaySource.guard_face_envelope_replay
open Max.RemeshingQuadraticEnvelope.GuardFaceControls
open Max.SwitchedQuadraticReadCapture (bind_ok_iff)

set_option autoImplicit false

/-- Observe a signed integer only when the captured operation returned it. -/
private def integerReturn : Result I64 → Option ℤ
  | .ok x => some x.val
  | _ => none

private theorem fixed_piece (p : Piece) : ∀ a b,
    integerReturn (piece_entry p (slot a) (slot b)) = some (pieceNumerator (pieceIndex p) a b) := by
  cases p <;> decide +kernel

theorem piece_value {p : Piece} {a b : Aug} {z : I64}
    (h : piece_entry p (slot a) (slot b) = ok z) : z.val = pieceNumerator (pieceIndex p) a b := by
  simpa only [h, integerReturn, Option.some.injEq] using fixed_piece p a b

/-- This finite computation checks every scalar of both captured derivatives
against the symbolic derivative of the corresponding fixed quadratic form. -/
private theorem fixed_derivative (m : Mode) (p : Piece) : ∀ a b,
    integerReturn (derivative_numerator m p (slot a) (slot b)) =
      some (derivativeNumerator (modeIndex m) (pieceIndex p) a b) := by
  cases m <;> cases p <;> decide +kernel

theorem derivative_value {m : Mode} {p : Piece} {a b : Aug} {z : I64}
    (h : derivative_numerator m p (slot a) (slot b) = ok z) :
    z.val = derivativeNumerator (modeIndex m) (pieceIndex p) a b := by
  simpa only [h, integerReturn, Option.some.injEq] using fixed_derivative m p a b

private theorem product_value {f : PsdFactor} {k a b : Aug} {z : I64}
    (h : weighted_product f (slot k) (slot a) (slot b) = ok z) :
    z.val = (decodeWeights f k : ℤ) * decodeEntries f.rows k a * decodeEntries f.rows k b := by
  simp only [weighted_product, index_four, lift, bind_tc_ok, bind_ok_iff] at h
  obtain ⟨x, hx, hz⟩ := h
  rw [mul_value hz, mul_value hx, widen_unsigned, widen_signed, widen_signed]
  rfl

/-- The captured unrolled sum visits each of the four augmented coordinates. -/
private theorem sum_values {f : Usize → Result I64} {term : Aug → ℤ} {z : I64}
    (each : ∀ k v, f (slot k) = ok v → v.val = term k)
    (h : (do
      let v0 ← f 0#usize
      let v1 ← f 1#usize
      let v01 ← v0 + v1
      let v2 ← f 2#usize
      let v012 ← v01 + v2
      let v3 ← f 3#usize
      v012 + v3) = ok z) :
    z.val = ∑ k, term k := by
  simp only [bind_ok_iff] at h
  obtain ⟨_, h0, _, h1, _, h01, _, h2, _, h012, _, h3, hz⟩ := h
  rw [add_value hz, add_value h012, add_value h01, each (.inl 0) _ h0,
    each (.inl 1) _ h1, each (.inl 2) _ h2, each (.inr ()) _ h3, sum_aug_int]

theorem psd_value {f : PsdFactor} {a b : Aug} {z : I64}
    (h : psd_numerator f (slot a) (slot b) = ok z) :
    z.val = gramNumerator (decodeWeights f) (decodeEntries f.rows) a b :=
  sum_values (f := fun k => weighted_product f k (slot a) (slot b))
    (fun _ _ hk => product_value hk) h

private theorem correction_term_value {g : GuardFaceRow} {k a b : Aug} {z : I64}
    (h : correction_term g (slot k) (slot a) (slot b) = ok z) :
    z.val = (decodeWeights g.face k : ℤ) * decodeEntries g.face.rows k a *
        decodeEntries g.multiplier k b +
      decodeEntries g.multiplier k a * ((decodeWeights g.face k : ℤ) * decodeEntries g.face.rows k b) := by
  simp only [correction_term, index_four, lift, bind_tc_ok, bind_ok_iff] at h
  obtain ⟨_, hca, _, hcb, _, hleft, _, hright, hz⟩ := h
  rw [add_value hz, mul_value hleft, mul_value hright, mul_value hca, mul_value hcb]
  simp only [widen_unsigned, widen_signed, decodeWeights, decodeEntries]

theorem correction_value {g : GuardFaceRow} {a b : Aug} {z : I64}
    (h : correction_numerator g (slot a) (slot b) = ok z) :
    z.val = correctionNumerator (decodeWeights g.face) (decodeEntries g.face.rows)
      (decodeEntries g.multiplier) a b :=
  sum_values (f := fun k => correction_term g k (slot a) (slot b))
    (fun _ _ hk => correction_term_value hk) h

theorem rate_value {m : Mode} {p : Piece} {r : RateRow} {a b : Aug} {z : I64}
    (h : rate_residual_numerator m p r (slot a) (slot b) = ok z) :
    z.val = rateNumerator (modeIndex m) (pieceIndex p) (decodeRates r) a b := by
  have at0 : r.rates.index_usize 0#usize = ok (threeAt r.rates 0) := index_three r.rates 0
  have at1 : r.rates.index_usize 1#usize = ok (threeAt r.rates 1) := index_three r.rates 1
  have at2 : r.rates.index_usize 2#usize = ok (threeAt r.rates 2) := index_three r.rates 2
  simp only [rate_residual_numerator, at0, at1, at2, lift, bind_tc_ok, bind_ok_iff] at h
  obtain ⟨_, hc, _, hp0, _, hd0, _, hs0, _, hp1, _, hd1, _, hs1, _, h01,
    _, hp2, _, hd2, _, hs2, _, h012, _, hscale, _, hderiv, hz⟩ := h
  rw [sub_value hz, mul_value hscale, add_value h012, add_value h01,
    mul_value hs0, mul_value hs1, mul_value hs2, sub_value hd0, sub_value hd1, sub_value hd2,
    piece_value hc, piece_value hp0, piece_value hp1, piece_value hp2, derivative_value hderiv]
  simp only [widen_unsigned, rateNumerator, Fin.sum_univ_three, MATRIX_SCALE, decodeRates, pieceIndex]
  rfl

end Max.GuardFaceEnvelopeReplayCapture
