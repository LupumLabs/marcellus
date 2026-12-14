import Max.Generated.IndependentSlabSource

/-! Exact execution of the captured independent-slab moment emitters. -/

namespace Max.IndependentSlabNative

open Aeneas Aeneas.Std Result WP

set_option autoImplicit false

def selected : Bool → Int
  | false => 0
  | true => 1

private theorem signed_quotient (l r : Int) :
    (-3 * (84 * (l + r) + 60 * (r - l))).tdiv 2 = -36 * l - 216 * r := by
  have scaled : -3 * (84 * (l + r) + 60 * (r - l)) = (-36 * l - 216 * r) * 2 := by omega
  rw [scaled, Int.mul_tdiv_cancel _ (by decide)]

private theorem emit_row_spec (keepLeft keepRight : Bool) :
    MaxIndependentSlabSource.emit_row keepLeft keepRight
      ⦃ row => row.1 = 336#i32 ∧
        row.2.1.val = 294 * (selected keepLeft + selected keepRight) ∧
        row.2.2.val = -36 * selected keepLeft - 216 * selected keepRight ⦄ := by
  have choose (keep : Bool) :
      (if keep then ok 1#i32 else ok 0#i32) = ok (if keep then 1#i32 else 0#i32) := by
    cases keep <;> rfl
  have chosenVal (keep : Bool) : (if keep then 1#i32 else 0#i32).val = selected keep := by
    cases keep <;> rfl
  have chosenBounds (keep : Bool) : 0 ≤ selected keep ∧ selected keep ≤ 1 := by
    cases keep <;> decide
  have ⟨leftLow, leftHigh⟩ := chosenBounds keepLeft
  have ⟨rightLow, rightHigh⟩ := chosenBounds keepRight
  simp only [MaxIndependentSlabSource.emit_row, choose, bind_tc_ok]
  step*
  simp only [a_numerator_post, b_numerator_post, constant_moment_post, i8_post, i7_post,
    i5_post, i6_post, count_post, cubic_balance_post, square_moment_post, cubic_magnitude_post,
    half_denominator_post, i_post, i1_post, i2_post, i3_post, i4_post, chosenVal]
  exact ⟨rfl, signed_quotient (selected keepLeft) (selected keepRight)⟩

/-- The extracted operations succeed for every owner selection. The signed
cubic moment makes the two halves have different second columns. -/
theorem emit_row_exact (keepLeft keepRight : Bool) :
    ∃ (aNumerator bNumerator : I32),
      MaxIndependentSlabSource.emit_row keepLeft keepRight = ok (336#i32, aNumerator, bNumerator) ∧
      aNumerator.val = 294 * (selected keepLeft + selected keepRight) ∧
      bNumerator.val = -36 * selected keepLeft - 216 * selected keepRight := by
  obtain ⟨⟨d, a, b⟩, execution, denominator, aVal, bVal⟩ :=
    spec_imp_exists (emit_row_spec keepLeft keepRight)
  change d = (336#i32 : I32) at denominator
  subst d
  exact ⟨a, b, execution, aVal, bVal⟩

private theorem emit_height_dependent_row_spec (keepLeft keepRight : Bool) :
    MaxIndependentSlabSource.emit_height_dependent_row keepLeft keepRight
      ⦃ row => row.1 = 48#i32 ∧
        row.2.1.val = 42 * (selected keepLeft + selected keepRight) ∧
        row.2.2.val = -11 * selected keepLeft - 7 * selected keepRight ⦄ := by
  rcases Bool.eq_false_or_eq_true keepLeft with hLeft | hLeft <;>
    rcases Bool.eq_false_or_eq_true keepRight with hRight | hRight <;>
    simp only [hLeft, hRight, MaxIndependentSlabSource.emit_height_dependent_row, selected,
      Bool.false_eq_true, ↓reduceIte, bind_tc_ok] <;>
    step*

/-- The extracted height-dependent row succeeds for every owner selection,
with second-column numerators −11 on the left and −7 on the right. -/
theorem emit_height_dependent_row_exact (keepLeft keepRight : Bool) :
    ∃ (aNumerator bNumerator : I32),
      MaxIndependentSlabSource.emit_height_dependent_row keepLeft keepRight =
        ok (48#i32, aNumerator, bNumerator) ∧
      aNumerator.val = 42 * (selected keepLeft + selected keepRight) ∧
      bNumerator.val = -11 * selected keepLeft - 7 * selected keepRight := by
  obtain ⟨⟨d, a, b⟩, execution, denominator, aVal, bVal⟩ :=
    spec_imp_exists (emit_height_dependent_row_spec keepLeft keepRight)
  change d = (48#i32 : I32) at denominator
  subst d
  exact ⟨a, b, execution, aVal, bVal⟩

theorem denominator_positive : 0 < (336#i32 : I32).val := by decide

end Max.IndependentSlabNative

/-- info: 'Max.IndependentSlabNative.emit_row_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabNative.emit_row_exact

/-- info: 'Max.IndependentSlabNative.emit_height_dependent_row_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.IndependentSlabNative.emit_height_dependent_row_exact
