import Max.BackwardEuler.BackwardEulerAnchorDataChecks

/-! # Mass checks on the submitted anchor mixing matrix -/

namespace Max.BackwardEulerAnchorChecks

open Aeneas Aeneas.Std Result ControlFlow
open MaxBackwardEulerWindowSource.euler_word.window
open MaxBackwardEulerWindowSource.euler_word.window.arithmetic
open Max.BackwardEulerWindowArithmetic
open Max.BackwardEulerWindowGrouped (Checked succeeded accepted below_slice next_value indexed_loop_post)
open Max.SwitchedQuadraticReadCapture (bind_ok_iff)
open scoped BigOperators

set_option autoImplicit false

variable {c : anchors.AnchorCertificate}

private theorem mix_column_mass_spec {anchor : Usize} {mass : Fraction}
    (run : anchors.mix_column_mass c anchor = ok (.Ok mass)) :
    fractionValue mass = ∑ j ∈ Finset.range (nodeCount c), mixAt c j anchor.val := by
  unfold anchors.mix_column_mass at run
  obtain ⟨w, widthRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨zero, zeroRun, run⟩ := bind_ok_iff.mp run
  unfold anchors.mix_column_mass_loop at run
  let P := fun k (f : Fraction) => fractionValid f ∧
    fractionValue f = ∑ j ∈ Finset.range k, mixAt c j anchor.val
  suffices P (nodeCount c) mass from this.2
  refine scan_values _ (fun q : Fraction × Usize => q.2.val) Prod.fst (nodeCount c) P
    ?_ ?_ (by simp) ?_ run
  · rintro ⟨prev, j⟩ flow inside ih step passed
    simp only [anchors.mix_column_mass_loop.body, if_pos ((below_slice c.nodes j).mpr inside)] at step
    obtain ⟨off, mul, step⟩ := bind_ok_iff.mp step
    obtain ⟨slot, add, step⟩ := bind_ok_iff.mp step
    obtain ⟨r, read, step⟩ := bind_ok_iff.mp step
    anchor_some step wt wtRun passed
    anchor_some step sum sumRun passed
    obtain ⟨next, inc, step⟩ := bind_ok_iff.mp step
    cases step
    obtain ⟨valid, valEq⟩ := new_spec wtRun
    obtain ⟨sumValid, sumEq⟩ := add_spec ih.1 valid sumRun
    have slotEq := mixAt_read (width_value widthRun) mul add read
    refine ⟨_, rfl, next_value inc, sumValid, ?_⟩
    change fractionValue sum = ∑ j ∈ Finset.range next.val, mixAt c j anchor.val
    rw [next_value inc, Finset.sum_range_succ, sumEq, ih.2, valEq, slotEq]
  · rintro ⟨f, j⟩ outside
    simp only [anchors.mix_column_mass_loop.body, if_neg ((below_slice c.nodes j).not.mpr (Nat.not_lt.mpr outside))]
  · obtain ⟨valid, valEq⟩ := whole_spec zeroRun
    exact ⟨valid, by simpa using valEq⟩

private theorem mix_row_used_spec {j : Usize} (run : anchors.mix_row_used c j = ok (.Ok true)) :
    ∃ k < width c, 0 < mixAt c j.val k := by
  unfold anchors.mix_row_used at run
  obtain ⟨w, widthRun, run⟩ := bind_ok_iff.mp run
  have hw := width_value widthRun
  unfold anchors.mix_row_used_loop at run
  let P : Checked Bool → Prop := fun y => y = .Ok true → ∃ k < width c, 0 < mixAt c j.val k
  let B := anchors.mix_row_used_loop.body
  have body (k : Usize) (flow) (step : B c.mix j w k = ok flow) :
      match flow with
      | .cont next => k.val < w.val ∧ next.val = k.val + 1
      | .done y => P y := by
    by_cases inside : k < w
    · simp only [B, anchors.mix_row_used_loop.body, if_pos inside] at step
      obtain ⟨off, mul, step⟩ := bind_ok_iff.mp step
      obtain ⟨slot, add, step⟩ := bind_ok_iff.mp step
      obtain ⟨r, read, step⟩ := bind_ok_iff.mp step
      obtain ⟨_ | wt, wtRun, step⟩ := bind_ok_iff.mp step
      · cases step
        intro h
        cases h
      obtain ⟨b, zeroRun, step⟩ := bind_ok_iff.mp step
      cases b
      · simp only [Bool.false_eq_true, if_false] at step
        cases step
        intro _
        obtain ⟨valid, valEq⟩ := new_spec wtRun
        have pos := fractionValue_pos_of_is_zero_false valid zeroRun
        rw [valEq, ← mixAt_read hw mul add read] at pos
        exact ⟨k.val, hw ▸ inside, pos⟩
      · simp only [if_true] at step
        obtain ⟨next, inc, step⟩ := bind_ok_iff.mp step
        cases step
        exact ⟨inside, next_value inc⟩
    · simp only [B, anchors.mix_row_used_loop.body, if_neg inside] at step
      cases step
      intro h
      cases h
  exact indexed_loop_post _ UScalar.val w.val (fun _ => True) P
    (fun k q _ _ step => ⟨(body k (.cont q) step).1, (body k (.cont q) step).2, trivial⟩)
    (fun k y _ _ step => body k (.done y) step) (by simp) trivial run rfl

private theorem check_mix_columns_spec (run : anchors.check_mix_columns c = ok (.Ok ())) :
    ∀ k < width c, (∑ j ∈ Finset.range (nodeCount c), mixAt c j k) = 1 := by
  unfold anchors.check_mix_columns at run
  obtain ⟨w, widthRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨one, oneRun, run⟩ := bind_ok_iff.mp run
  unfold anchors.check_mix_columns_loop at run
  have hw := width_value widthRun
  refine scan_all _ (width c) _ ?_ ?_ run
  · intro k flow inside step passed
    have hk : k < w := show k.val < w.val from hw ▸ inside
    simp only [anchors.check_mix_columns_loop.body, if_pos hk] at step
    anchor_ok step mass mr passed
    obtain ⟨b, sr, step⟩ := bind_ok_iff.mp step
    obtain ⟨rfl, step⟩ := step_true passed step
    obtain ⟨next, inc, step⟩ := bind_ok_iff.mp step
    cases step
    have eq := (mix_column_mass_spec (c := c) mr).symm.trans (same_spec sr)
    exact ⟨_, rfl, next_value inc, eq.trans (by simpa using (whole_spec oneRun).2)⟩
  · intro k outside
    have hk : ¬ k < w := show ¬ k.val < w.val from hw ▸ Nat.not_lt.mpr outside
    simp only [anchors.check_mix_columns_loop.body, if_neg hk]

private theorem check_mix_rows_spec (run : anchors.check_mix_rows c = ok (.Ok ())) :
    ∀ j < nodeCount c, ∃ k < width c, 0 < mixAt c j k := by
  unfold anchors.check_mix_rows anchors.check_mix_rows_loop at run
  refine scan_all _ (nodeCount c) _ ?_ ?_ run
  · intro j flow inside step passed
    simp only [anchors.check_mix_rows_loop.body, if_pos ((below_slice c.nodes j).mpr inside)] at step
    anchor_ok step used usedRun passed
    obtain ⟨rfl, step⟩ := step_true passed step
    obtain ⟨next, inc, step⟩ := bind_ok_iff.mp step
    cases step
    exact ⟨_, rfl, next_value inc, mix_row_used_spec (c := c) usedRun⟩
  · intro j outside
    simp only [anchors.check_mix_rows_loop.body, if_neg ((below_slice c.nodes j).not.mpr (Nat.not_lt.mpr outside))]

/-- Successful mixing checks normalize each submitted column and use every node. -/
theorem check_mixing_spec (run : anchors.check_mixing c = ok (.Ok ())) :
    (∀ j k, 0 ≤ (decoded c).mix j k) ∧ (∀ k, ∑ j, (decoded c).mix j k = 1) ∧
      ∀ j, 0 < ∑ k, (decoded c).mix j k := by
  unfold anchors.check_mixing at run
  obtain ⟨⟨⟩ | _, cols, rows⟩ := bind_ok_iff.mp run
  swap
  · cases rows
  refine ⟨fun j k => mixAt_nonneg c j.val k.val, fun k => ?_, fun j => ?_⟩
  · exact (Fin.sum_univ_eq_sum_range (fun j => mixAt c j k.val) (nodeCount c)).trans
      (check_mix_columns_spec cols k.val k.isLt)
  · obtain ⟨k, hk, pos⟩ := check_mix_rows_spec rows j.val j.isLt
    exact Finset.sum_pos' (fun k _ => mixAt_nonneg c j.val k.val) ⟨⟨k, hk⟩, Finset.mem_univ _, pos⟩

end Max.BackwardEulerAnchorChecks
