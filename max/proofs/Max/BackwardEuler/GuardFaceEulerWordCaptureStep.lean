import Max.BackwardEuler.GuardFaceEulerWordCaptureDecode

/-! # The captured implicit Euler coordinate and duration checks -/

namespace Max.GuardFaceEulerWordCapture

open Aeneas Aeneas.Std Result
open MaxGuardFaceEulerWordSource MaxGuardFaceEulerWordSource.guard_face_euler_word
open Max.SwitchedQuadraticReadCapture (bind_ok_iff checked_mul_of_some)
open scoped NNReal

set_option autoImplicit false

private def integerReturn : Result I64 → Option ℤ
  | .ok x => some x.val
  | _ => none

private theorem fixed_entries (m : guard_face_envelope_replay.Mode) : ∀ i j,
    integerReturn (guard_face_envelope_replay.lifted_generator_numerator m (slot i) (slot j)) =
      some (driftEntry (modeValue m) i j) := by
  cases m <;> decide +kernel

private theorem entry_value {m : guard_face_envelope_replay.Mode} {i j : Fin 3} {z : I64}
    (h : guard_face_envelope_replay.lifted_generator_numerator m (slot i) (slot j) = ok z) :
    z.val = driftEntry (modeValue m) i j := by
  simpa only [h, integerReturn, Option.some.injEq] using fixed_entries m i j

private theorem dot_value {m : guard_face_envelope_replay.Mode} {a : Std.Array I64 3#usize} {i : Fin 3}
    {z : I128} (h : lifted_dot m a (slot i) = ok z) :
    z.val = driftDot (modeValue m) i (numerator a) := by
  have at0 : a.index_usize 0#usize = ok (threeAt a 0) := index_three a 0
  have at1 : a.index_usize 1#usize = ok (threeAt a 1) := index_three a 1
  have at2 : a.index_usize 2#usize = ok (threeAt a 2) := index_three a 2
  simp only [lifted_dot, at0, at1, at2, lift, bind_tc_ok, bind_ok_iff] at h
  obtain ⟨_, e0, _, m0, _, e1, _, m1, _, s01, _, e2, _, m2, result⟩ := h
  rw [add_int result, add_int s01, mul_int m0, mul_int m1, mul_int m2]
  simp only [widen_i64, entry_value (j := 0) e0, entry_value (j := 1) e1,
    entry_value (j := 2) e2, driftDot, Fin.sum_univ_three, numerator]

private theorem row_checked {x : State} {s : Step} {index : Usize} {i : Fin 3}
    (h : check_step_coordinate x s index (slot i) = ok (.Ok ())) :
    (numerator x.numerators i * s.next.denominator.val) * (25 * (s.duration.denominator.val : ℤ)) =
      (25 * (s.duration.denominator.val : ℤ) * numerator s.next.numerators i -
        (s.duration.numerator.val : ℤ) * driftDot (modeValue s.mode) i (numerator s.next.numerators)) *
        x.denominator.val := by
  simp only [check_step_coordinate, index_three, lift, bind_tc_ok, bind_ok_iff] at h
  obtain ⟨_, scale, _, xc, h⟩ := h
  split at h
  · cases h
  rename_i left leftRun
  simp only [bind_ok_iff] at h
  obtain ⟨_, dot, _, yn, _, drift, _, sub, h⟩ := h
  split at h
  · cases h
  rename_i right rightRun
  have values : left.val = right.val := by simpa using (passed_guard h).1
  rw [checked_mul_of_some leftRun, checked_mul_of_some rightRun, mul_int xc, sub_int sub,
    mul_int yn, mul_int drift, mul_int scale] at values
  simpa only [numerator, widen_i64, widen_u32, guard_face_envelope_replay.MATRIX_SCALE,
    show (25#i64 : I64).val = 25 from rfl, dot_value dot] using values

/-- Every successful native step has the submitted duration, a positive endpoint
denominator, and exactly the implicit Euler successor for the submitted mode. -/
theorem step_checked {x : State} {s : Step} {index : Usize} {δ : Ratio}
    (hx : 0 < x.denominator.val) (hδ : 0 < δ.denominator.val)
    (h : check_step x s index δ = ok (.Ok ())) :
    0 < s.next.denominator.val ∧ 0 < s.duration.denominator.val ∧
      decodeRatio s.duration ≤ decodeRatio δ ∧
      decodeState s.next = GuardFaceEuler.eulerStep (decodeStep s) (decodeState x) := by
  unfold check_step at h
  obtain ⟨durationNonzero, h⟩ := passed_guard h
  obtain ⟨stateNonzero, h⟩ := passed_guard h
  have hq := positive_u32 durationNonzero
  have hy := positive_u32 stateNonzero
  simp only [lift, bind_tc_ok, bind_ok_iff] at h
  obtain ⟨duration, durationRun, limit, limitRun, h⟩ := h
  obtain ⟨fits, h⟩ := passed_guard h
  have cross := not_lt.mp fits
  rw [UScalar.le_equiv, mul_nat durationRun, mul_nat limitRun] at cross
  simp only [U32.cast_U64_val_eq] at cross
  refine ⟨hy, hq, ?_, ?_⟩
  · change ((s.duration.numerator.val : ℝ) / s.duration.denominator.val) ≤
      ((δ.numerator.val : ℝ) / δ.denominator.val)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    exact_mod_cast cross
  · obtain ⟨r0, h0, h⟩ := bind_ok_iff.mp h
    cases r0 with
    | Err _ => cases h
    | Ok _ =>
      obtain ⟨r1, h1, h⟩ := bind_ok_iff.mp h
      cases r1 with
      | Err _ => cases h
      | Ok _ =>
        apply euler_of_rows _ _ _ _ _ _ _ hx hy hq
        intro i
        fin_cases i
        · exact row_checked (i := 0) h0
        · exact row_checked (i := 1) h1
        · exact row_checked (i := 2) h

end Max.GuardFaceEulerWordCapture
