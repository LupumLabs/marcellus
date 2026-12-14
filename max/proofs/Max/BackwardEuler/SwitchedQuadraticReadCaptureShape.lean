import Max.BackwardEuler.SwitchedQuadraticReadCaptureDecode

/-! # Shape and limit evidence from successful public stages -/

namespace Max.SwitchedQuadraticReadCapture

open Aeneas Aeneas.Std Result
open MaxSwitchedQuadraticReadSource MaxSwitchedQuadraticReadSource.switched_quadratic_read

set_option autoImplicit false

/-- Invert a successful native stage and retain its exact return. -/
local macro "passed " nm:ident " at " hyp:ident : tactic =>
  `(tactic|
    (obtain ⟨stageResult, $nm, $hyp⟩ := bind_ok_iff.mp $hyp
     cases stageResult
     case Err => exact nomatch $hyp))

theorem length_of_check_length (table : Table) {actual expected : Usize}
    (run : check_length table actual expected = ok (.Ok ())) : actual.val = expected.val := by
  by_contra different
  have ne : actual ≠ expected := fun h => different (congrArg UScalar.val h)
  simp [check_length, ne] at run

/-- The four native stages all accepted and the returned token retains its
two original inputs. A native panic or divergence cannot provide this evidence. -/
theorem verified_stages (m : Model) (b : Basis) (out : Admitted)
    (run : verify m b = ok (.Ok out)) :
    check_shapes m b = ok (.Ok ()) ∧ check_seed m b = ok (.Ok ()) ∧
    check_read m b = ok (.Ok ()) ∧ check_actions m b = ok (.Ok ()) ∧
    out.model = m ∧ out.basis = b := by
  unfold verify at run
  passed sh at run
  passed se at run
  passed rd at run
  passed ac at run
  cases run
  exact ⟨sh, se, rd, ac, rfl, rfl⟩

/-- Decode the validated scalar dimensions and connect each successfully
checked table list to the exact dimensions used by the public shape stage. -/
theorem shaped_of_rows (m : Model) (b : Basis) (run : check_shapes m b = ok (.Ok ()))
    (generators : ∀ w : Usize, check_generator_shapes m.generators w = ok (.Ok ()) →
      ∀ (i : ℕ) (g : Square), m.generators.val[i]? = some g → g.numerators.length = w.val)
    (actions : ∀ w : Usize, check_action_shapes b.actions w = ok (.Ok ()) →
      ∀ (i : ℕ) (g : Square), b.actions.val[i]? = some g → g.numerators.length = w.val) :
    Shaped m b := by
  have limit : MAX_COLUMNS = ok 64#usize := by
    unfold MAX_COLUMNS MAX_DIMENSION
    obtain ⟨v, hv, vv⟩ := Aeneas.Std.WP.spec_imp_exists
      (Usize.mul_spec (x := 8#usize) (y := 8#usize) (by scalar_tac))
    rw [hv]
    exact congrArg Result.ok (UScalar.eq_of_val_eq (by simpa using vv))
  simp only [check_shapes] at run
  split at run
  · cases run
  rename_i nonzero
  split at run
  · cases run
  rename_i small
  simp only [limit, bind_tc_ok] at run
  split at run
  · cases run
  rename_i narrow
  obtain ⟨width, widthRun, run⟩ := bind_ok_iff.mp run
  passed read at run
  passed gens at run
  obtain ⟨rn, rnRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨cols, colsRun, run⟩ := bind_ok_iff.mp run
  passed colSize at run
  passed actionsSize at run
  obtain ⟨rsq, rsqRun, act⟩ := bind_ok_iff.mp run
  have wv := usize_mul_of_ok widthRun
  have cv := usize_mul_of_ok colsRun
  have rnv := usize_mul_of_ok rnRun
  have rv := usize_mul_of_ok rsqRun
  refine ⟨?_, ?_, ?_, (length_of_check_length _ read).trans wv, ?_, ?_,
    length_of_check_length _ actionsSize, ?_⟩
  · apply Nat.pos_of_ne_zero
    intro zero
    exact nonzero (UScalar.eq_of_val_eq (by simpa [dimension] using zero))
  · simpa [dimension, MAX_DIMENSION, UScalar.le_equiv] using not_lt.mp small
  · simpa [columnCount, UScalar.le_equiv] using not_lt.mp narrow
  · intro i g h
    exact (generators width gens i g h).trans wv
  · rw [← Nat.mul_assoc]
    exact (length_of_check_length _ colSize).trans (cv.trans (by rw [rnv]; rfl))
  · intro i g h
    exact (actions rsq act i g h).trans rv

end Max.SwitchedQuadraticReadCapture
