import Max.BackwardEuler.BackwardEulerAnchorPowerChecks

/-! # Exact fitted columns from captured directed endpoints -/

namespace Max.BackwardEulerAnchorChecks

open Aeneas Aeneas.Std Result ControlFlow
open MaxBackwardEulerWindowSource.euler_word.window
open MaxBackwardEulerWindowSource.euler_word.window.anchor_arithmetic
open Max.BackwardEulerAnchorArithmetic
open Max.BackwardEulerWindowGrouped (below_slice next_value)
open Max.SwitchedQuadraticReadCapture (bind_ok_iff)

set_option autoImplicit false

private theorem check_zero_coordinate_error_spec {c : anchors.AnchorCertificate}
    {coordinate : Usize} {d : ℕ} {bounds : Bounds} (nodes : nodeEnclosures c d bounds)
    (run : anchors.check_zero_coordinate_error c coordinate bounds = ok (.Ok ())) :
    ∀ k < width c, fittedAt c (coordinate.val + 1) k = mixedMoment c k d (nodeCount c) := by
  unfold anchors.check_zero_coordinate_error at run
  obtain ⟨w, widthRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨row, rowRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨start, startRun, run⟩ := bind_ok_iff.mp run
  unfold anchors.check_zero_coordinate_error_loop at run
  have hw := width_value widthRun
  refine scan_all _ (width c) _ ?_ ?_ run
  · intro anchor flow inside step passed
    have slotInside : anchor < w := show anchor.val < w.val from hw ▸ inside
    simp only [anchors.check_zero_coordinate_error_loop.body, if_pos slotInside] at step
    anchor_ok step pair mixedRun passed
    obtain ⟨lower, upper⟩ := pair
    obtain ⟨slot, slotRun, step⟩ := bind_ok_iff.mp step
    obtain ⟨raw, read, step⟩ := bind_ok_iff.mp step
    anchor_some step fitted fitRun passed
    obtain ⟨lo, unsignedLo, step⟩ := bind_ok_iff.mp step
    obtain ⟨_, sameLo, step⟩ := bind_ok_iff.mp step
    obtain ⟨rfl, step⟩ := step_true passed step
    obtain ⟨hi, unsignedHi, step⟩ := bind_ok_iff.mp step
    obtain ⟨_, sameHi, step⟩ := bind_ok_iff.mp step
    obtain ⟨rfl, step⟩ := step_true passed step
    obtain ⟨next, inc, step⟩ := bind_ok_iff.mp step
    cases step
    have boundsSpec := mixed_bounds_spec nodes mixedRun
    have slotEq : slot.val = (coordinate.val + 1) * width c + anchor.val := by
      rw [slot_value hw startRun slotRun, next_value rowRun]
    have fitEq : signedValue fitted = fittedAt c (coordinate.val + 1) anchor.val := by
      simpa only [slotEq, fittedAt] using (signed_slot read fitRun).2
    rw [← fitEq]
    have lowerEq := (signed_same_spec sameLo).trans (signed_from_unsigned_spec boundsSpec.1 unsignedLo).2
    have upperEq := (signed_same_spec sameHi).trans (signed_from_unsigned_spec boundsSpec.2.1 unsignedHi).2
    exact ⟨next, rfl, next_value inc,
      le_antisymm (lowerEq.trans_le boundsSpec.2.2.1) (boundsSpec.2.2.2.trans_eq upperEq.symm)⟩
  · intro anchor outside
    have stop : ¬ anchor < w := show ¬ anchor.val < w.val from hw ▸ Nat.not_lt.mpr outside
    simp only [anchors.check_zero_coordinate_error_loop.body, if_neg stop]

private theorem check_zero_coordinate_spec {c : anchors.AnchorCertificate} {coordinate : Usize}
    (run : anchors.check_zero_coordinate c coordinate = ok (.Ok ())) :
    ∀ k < width c, fittedAt c (coordinate.val + 1) k =
      mixedMoment c k (degreeAt c coordinate.val) (nodeCount c) := by
  unfold anchors.check_zero_coordinate at run
  obtain ⟨d, read, run⟩ := bind_ok_iff.mp run
  obtain ⟨bounds | _, boundsRun, run⟩ := bind_ok_iff.mp run
  swap
  · cases run
  simpa only [degreeAt_read read] using check_zero_coordinate_error_spec (node_bounds_spec boundsRun) run

/-- Exact replay compares both endpoints of each directed mixed power to the
signed fitted value. Each true mixed power is therefore equal to that value. -/
theorem check_zero_error_spec {c : anchors.AnchorCertificate}
    (run : anchors.check_zero_error c = ok (.Ok ())) :
    ∀ (i : Fin (degreeCount c)) (k : Fin (width c)), (decoded c).fitted i.succ k =
      ∑ j, (decoded c).mix j k * node c j ^ degree c i := by
  unfold anchors.check_zero_error anchors.check_zero_error_loop at run
  have entries : ∀ i < degreeCount c, ∀ k < width c,
      fittedAt c (i + 1) k = mixedMoment c k (degreeAt c i) (nodeCount c) := by
    refine scan_all _ (degreeCount c) _ ?_ ?_ run
    · intro coordinate flow inside step passed
      simp only [anchors.check_zero_error_loop.body,
        if_pos ((below_slice c.degrees coordinate).mpr inside)] at step
      anchor_ok step checked exactRun passed
      cases checked
      obtain ⟨next, inc, step⟩ := bind_ok_iff.mp step
      cases step
      exact ⟨next, rfl, next_value inc, check_zero_coordinate_spec exactRun⟩
    · intro coordinate outside
      simp only [anchors.check_zero_error_loop.body,
        if_neg ((below_slice c.degrees coordinate).not.mpr (Nat.not_lt.mpr outside))]
  intro i k
  rw [show (decoded c).fitted i.succ k = fittedAt c (i.val + 1) k.val from rfl,
    entries i.val i.isLt k.val k.isLt]
  exact (Fin.sum_univ_eq_sum_range
    (fun j => mixAt c j k.val * nodeAt c j ^ degree c i) (nodeCount c)).symm

end Max.BackwardEulerAnchorChecks
