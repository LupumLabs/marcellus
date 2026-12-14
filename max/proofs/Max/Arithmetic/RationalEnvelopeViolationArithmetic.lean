import Max.Arithmetic.RationalEnvelopeViolationDecode

/-! # Exact values returned by the checked native arithmetic -/

namespace Max.RationalEnvelopeViolationCapture

open Aeneas Aeneas.Std Result Matrix
open MaxRationalEnvelopeViolationSource.rational_envelope_violation
open Max.SwitchedQuadraticReadCapture (bind_ok_iff checked_mul_of_some checked_add_of_some)

set_option autoImplicit false

/-- Extract a successful optional value when the continuation rejects `none`. -/
private theorem took_some {α β : Type} {m : Result (Option α)} {f : Option α → Result β}
    {y : β} (h : (m >>= f) = ok y) (reject : f none ≠ ok y) :
    ∃ a, m = ok (some a) ∧ f (some a) = ok y := by
  obtain ⟨o, hm, h⟩ := bind_ok_iff.mp h
  rcases o with _ | a
  · exact (reject h).elim
  · exact ⟨a, hm, h⟩

private theorem dot_four (l r : Aug → ℤ) :
    l ⬝ᵥ r = l (.inl 0) * r (.inl 0) + l (.inl 1) * r (.inl 1) +
      l (.inl 2) * r (.inl 2) + l (.inr ()) * r (.inr ()) := by
  simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three]

/-- Every product and every partial sum equals its mathematical value on the
successful path, including the last checked addition. -/
theorem dot4_value {l r : WideVector} {z : I128} (h : dot4 l r = ok (some z)) :
    z.val = vectorWords l ⬝ᵥ vectorWords r := by
  simp only [dot4, index4_0, index4_1, index4_2, index4_3, lift, bind_tc_ok] at h
  split at h
  · cases h
  rename_i first p0
  split at h
  · cases h
  rename_i second p1
  split at h
  · cases h
  rename_i partial1 s1
  split at h
  · cases h
  rename_i third p2
  split at h
  · cases h
  rename_i partial2 s2
  split at h
  · cases h
  rename_i fourth p3
  have sz := ok.inj h
  rw [dot_four, checked_add_of_some sz, checked_add_of_some s2, checked_add_of_some s1,
    checked_mul_of_some p0, checked_mul_of_some p1, checked_mul_of_some p2,
    checked_mul_of_some p3]
  rfl

private def widened (a : Std.Array I64 4#usize) : WideVector :=
  Std.Array.make 4#usize [IScalar.cast .I128 (readFour a (.inl 0)),
    IScalar.cast .I128 (readFour a (.inl 1)), IScalar.cast .I128 (readFour a (.inl 2)),
    IScalar.cast .I128 (readFour a (.inr ()))]

private theorem widen_eq (a : Std.Array I64 4#usize) : widen4 a = ok (widened a) := by
  simp only [widen4, index4_0, index4_1, index4_2, index4_3, lift, bind_tc_ok, widened]

private theorem cast_value (x : I64) : (IScalar.cast .I128 x).val = x.val :=
  IScalar.val_mod_pow_greater_numBits .I128 x (by decide)

private theorem wide_words (a : Std.Array I64 4#usize) :
    vectorWords (widened a) = vectorWords a := by
  funext k
  rcases k with i | ⟨⟩
  · fin_cases i <;> apply cast_value
  · apply cast_value

theorem widen4_value {a : Std.Array I64 4#usize} {w : WideVector} (h : widen4 a = ok w) :
    vectorWords w = vectorWords a := by
  rw [widen_eq] at h
  cases h
  exact wide_words a

theorem matvec4_value {a : PieceWords} {x out : WideVector}
    (h : matvec4 a x = ok (some out)) :
    vectorWords out = pieceWords a *ᵥ vectorWords x := by
  simp only [matvec4, index4_0, index4_1, index4_2, index4_3, widen_eq, bind_tc_ok] at h
  obtain ⟨w0, h0, h⟩ := took_some h (by intro e; cases e)
  obtain ⟨w1, h1, h⟩ := took_some h (by intro e; cases e)
  obtain ⟨w2, h2, h⟩ := took_some h (by intro e; cases e)
  obtain ⟨w3, h3, h⟩ := took_some h (by intro e; cases e)
  cases h
  have row (i : Aug) (w : I128) (hw : dot4 (widened (readFour a i)) x = ok (some w)) :
      w.val = (pieceWords a *ᵥ vectorWords x) i := by
    rw [dot4_value hw, wide_words]
    rfl
  funext k
  rcases k with i | ⟨⟩
  · fin_cases i
    · exact row (.inl 0) w0 h0
    · exact row (.inl 1) w1 h1
    · exact row (.inl 2) w2 h2
  · exact row (.inr ()) w3 h3

theorem piece_score_value {a : PieceWords} {x hx : WideVector} {z : I128}
    (h : piece_score a x = ok (some (hx, z))) :
    vectorWords hx = pieceWords a *ᵥ vectorWords x ∧
      z.val = bilinear (pieceWords a) (vectorWords x) (vectorWords x) := by
  unfold piece_score at h
  obtain ⟨hn, hm, h⟩ := took_some h (by intro e; cases e)
  obtain ⟨score, hd, h⟩ := took_some h (by intro e; cases e)
  cases h
  exact ⟨matvec4_value hm, by rw [dot4_value hd, matvec4_value hm, bilinear]⟩

private def widenedRow (a : Std.Array I64 3#usize) : WideVector :=
  Std.Array.make 4#usize [IScalar.cast .I128 (readThree a 0),
    IScalar.cast .I128 (readThree a 1), IScalar.cast .I128 (readThree a 2), 0#i128]

private theorem widen_row_eq (a : Std.Array I64 3#usize) :
    widen_generator_row a = ok (widenedRow a) := by
  simp only [widen_generator_row, index3_0, index3_1, index3_2, lift, bind_tc_ok, widenedRow]

private theorem widened_row_words (a : Std.Array I64 3#usize) :
    vectorWords (widenedRow a) = Sum.elim (fun i => (readThree a i).val) 0 := by
  funext k
  rcases k with i | ⟨⟩
  · fin_cases i <;> apply cast_value
  · rfl

theorem generator_action_value {g : GeneratorWords} {x v : WideVector}
    (h : generator_action g x = ok (some v)) :
    vectorWords v = velocity (generatorWords g) (vectorWords x) := by
  simp only [generator_action, index3_0, index3_1, index3_2, widen_row_eq, bind_tc_ok] at h
  obtain ⟨w0, h0, h⟩ := took_some h (by intro e; cases e)
  obtain ⟨w1, h1, h⟩ := took_some h (by intro e; cases e)
  obtain ⟨w2, h2, h⟩ := took_some h (by intro e; cases e)
  cases h
  have row (i : Coord) (w : I128) (hw : dot4 (widenedRow (readThree g i)) x = ok (some w)) :
      w.val = velocity (generatorWords g) (vectorWords x) (.inl i) := by
    rw [dot4_value hw, widened_row_words]
    simp [velocity, dotProduct, Fintype.sum_sum_type, Matrix.mulVec, generatorWords]
  funext k
  rcases k with i | ⟨⟩
  · fin_cases i
    · exact row 0 w0 h0
    · exact row 1 w1 h1
    · exact row 2 w2 h2
  · rfl

theorem derivative_numerator_value {a : PieceWords} {x hx v : WideVector} {z : I128}
    (hxv : vectorWords hx = pieceWords a *ᵥ vectorWords x)
    (h : derivative_numerator a x hx v = ok (some z)) :
    z.val = bilinear (pieceWords a) (vectorWords v) (vectorWords x) +
      bilinear (pieceWords a) (vectorWords x) (vectorWords v) := by
  unfold derivative_numerator at h
  obtain ⟨left, hl, h⟩ := took_some h (by intro e; cases e)
  obtain ⟨hv, hm, h⟩ := took_some h (by intro e; cases e)
  obtain ⟨right, hr, h⟩ := took_some h (by intro e; cases e)
  have hz := ok.inj h
  rw [checked_add_of_some hz, dot4_value hl, dot4_value hr, hxv, matvec4_value hm, bilinear,
    bilinear]

end Max.RationalEnvelopeViolationCapture
