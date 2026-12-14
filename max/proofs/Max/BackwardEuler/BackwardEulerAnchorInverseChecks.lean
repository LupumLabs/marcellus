import Max.BackwardEuler.BackwardEulerAnchorDataChecks

/-! # The checked fitted matrix and its exact inverse -/

namespace Max.BackwardEulerAnchorChecks

open Aeneas Aeneas.Std Result ControlFlow
open MaxBackwardEulerWindowSource.euler_word.window
open MaxBackwardEulerWindowSource.euler_word.window.anchor_arithmetic
open Max.BackwardEulerAnchorArithmetic
open Max.BackwardEulerWindowGrouped (next_value)
open Max.SwitchedQuadraticReadCapture (bind_ok_iff)
open scoped BigOperators

set_option autoImplicit false

variable {c : anchors.AnchorCertificate}

private def productEntry (c : anchors.AnchorCertificate) (row col : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (width c), fittedAt c row k * inverseAt c k col

private theorem inverse_entry_spec {row col : Usize} {out : SignedFraction}
    (run : anchors.inverse_entry c row col = ok (.Ok out)) :
    signedValue out = productEntry c row.val col.val := by
  unfold anchors.inverse_entry at run
  obtain ⟨w, widthRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨zero, zeroRun, run⟩ := bind_ok_iff.mp run
  have hw := width_value widthRun
  unfold anchors.inverse_entry_loop at run
  let P := fun k (f : SignedFraction) => signedValid f ∧
    signedValue f = ∑ j ∈ Finset.range k, fittedAt c row.val j * inverseAt c j col.val
  suffices P (width c) out from this.2
  refine scan_values _ (fun q : SignedFraction × Usize => q.2.val) Prod.fst (width c) P ?_ ?_
    (by simp) ?_ run
  · rintro ⟨prev, k⟩ flow inside ih step passed
    have hk : k < w := show k.val < w.val from hw ▸ inside
    simp only [anchors.inverse_entry_loop.body, if_pos hk] at step
    obtain ⟨offF, mulF, step⟩ := bind_ok_iff.mp step
    obtain ⟨slotF, addF, step⟩ := bind_ok_iff.mp step
    obtain ⟨rF, readF, step⟩ := bind_ok_iff.mp step
    anchor_some step f fr passed
    obtain ⟨offA, mulA, step⟩ := bind_ok_iff.mp step
    obtain ⟨slotA, addA, step⟩ := bind_ok_iff.mp step
    obtain ⟨rA, readA, step⟩ := bind_ok_iff.mp step
    anchor_some step a ar passed
    anchor_some step term tr passed
    anchor_some step sum sr passed
    obtain ⟨next, inc, step⟩ := bind_ok_iff.mp step
    cases step
    obtain ⟨vf, ef⟩ := signed_slot readF fr
    obtain ⟨va, ea⟩ := signed_slot readA ar
    obtain ⟨vt, et⟩ := signed_mul_spec vf va tr
    obtain ⟨vs, es⟩ := signed_add_spec ih.1 vt sr
    refine ⟨_, rfl, next_value inc, vs, ?_⟩
    change signedValue sum = ∑ j ∈ Finset.range next.val, fittedAt c row.val j * inverseAt c j col.val
    rw [next_value inc, Finset.sum_range_succ, es, ih.2, et, ef, ea,
      slot_value hw mulF addF, slot_value hw mulA addA]
    rfl
  · rintro ⟨f, k⟩ outside
    have hk : ¬ k < w := show ¬ k.val < w.val from hw ▸ Nat.not_lt.mpr outside
    simp only [anchors.inverse_entry_loop.body, if_neg hk]
  · obtain ⟨valid, eq⟩ := signed_whole_spec zeroRun
    exact ⟨valid, by simpa using eq⟩

private theorem check_inverse_row_spec {row : Usize} (run : anchors.check_inverse_row c row = ok (.Ok ())) :
    ∀ j < width c, productEntry c row.val j = (if row.val = j then 1 else 0) := by
  unfold anchors.check_inverse_row at run
  obtain ⟨w, widthRun, run⟩ := bind_ok_iff.mp run
  have hw := width_value widthRun
  unfold anchors.check_inverse_row_loop at run
  refine scan_all _ (width c) _ ?_ ?_ run
  · intro col flow inside step passed
    have hk : col < w := show col.val < w.val from hw ▸ inside
    simp only [anchors.check_inverse_row_loop.body, if_pos hk] at step
    anchor_ok step entry er passed
    obtain ⟨expected, exRun, step⟩ := bind_ok_iff.mp step
    obtain ⟨b, sameRun, step⟩ := bind_ok_iff.mp step
    obtain ⟨rfl, step⟩ := step_true passed step
    obtain ⟨next, inc, step⟩ := bind_ok_iff.mp step
    cases step
    have eq := (inverse_entry_spec (c := c) er).symm.trans (signed_same_spec sameRun)
    refine ⟨_, rfl, next_value inc, eq.trans ?_⟩
    by_cases equal : row = col
    · subst col
      simp only [if_true] at exRun ⊢
      simpa using (signed_whole_spec exRun).2
    · have ne : row.val ≠ col.val := fun h => equal (UScalar.eq_of_val_eq h)
      simp only [if_neg equal] at exRun
      rw [if_neg ne]
      simpa using (signed_whole_spec exRun).2
  · intro col outside
    have hk : ¬ col < w := show ¬ col.val < w.val from hw ▸ Nat.not_lt.mpr outside
    simp only [anchors.check_inverse_row_loop.body, if_neg hk]

private theorem check_inverse_product_spec (run : anchors.check_inverse_product c = ok (.Ok ())) :
    ∀ i < width c, ∀ j < width c, productEntry c i j = (if i = j then 1 else 0) := by
  unfold anchors.check_inverse_product at run
  obtain ⟨w, widthRun, run⟩ := bind_ok_iff.mp run
  have hw := width_value widthRun
  unfold anchors.check_inverse_product_loop at run
  refine scan_all _ (width c) _ ?_ ?_ run
  · intro row flow inside step passed
    have hk : row < w := show row.val < w.val from hw ▸ inside
    simp only [anchors.check_inverse_product_loop.body, if_pos hk] at step
    anchor_ok step checkedUnit rowRun passed
    cases checkedUnit
    obtain ⟨next, inc, step⟩ := bind_ok_iff.mp step
    cases step
    exact ⟨_, rfl, next_value inc, check_inverse_row_spec (c := c) rowRun⟩
  · intro row outside
    have hk : ¬ row < w := show ¬ row.val < w.val from hw ▸ Nat.not_lt.mpr outside
    simp only [anchors.check_inverse_product_loop.body, if_neg hk]

private theorem check_fitted_constants_spec (run : anchors.check_fitted_constants c = ok (.Ok ())) :
    ∀ j < width c, fittedAt c 0 j = 1 := by
  unfold anchors.check_fitted_constants at run
  obtain ⟨w, widthRun, run⟩ := bind_ok_iff.mp run
  obtain ⟨one, oneRun, run⟩ := bind_ok_iff.mp run
  have hw := width_value widthRun
  unfold anchors.check_fitted_constants_loop at run
  refine scan_all _ (width c) _ ?_ ?_ run
  · intro col flow inside step passed
    have hk : col < w := show col.val < w.val from hw ▸ inside
    simp only [anchors.check_fitted_constants_loop.body, if_pos hk] at step
    obtain ⟨r, read, step⟩ := bind_ok_iff.mp step
    anchor_some step q qr passed
    obtain ⟨b, sameRun, step⟩ := bind_ok_iff.mp step
    obtain ⟨rfl, step⟩ := step_true passed step
    obtain ⟨next, inc, step⟩ := bind_ok_iff.mp step
    cases step
    have eq := (signed_slot read qr).2.symm.trans (signed_same_spec sameRun)
    refine ⟨_, rfl, next_value inc, ?_⟩
    simpa only [fittedAt, Nat.zero_mul, Nat.zero_add] using
      eq.trans (show signedValue one = 1 by simpa using (signed_whole_spec oneRun).2)
  · intro col outside
    have hk : ¬ col < w := show ¬ col.val < w.val from hw ▸ Nat.not_lt.mpr outside
    simp only [anchors.check_fitted_constants_loop.body, if_neg hk]

/-- The submitted fitted columns have constant coordinate one and the submitted inverse multiplies to the identity. -/
theorem check_inverse_spec (run : anchors.check_inverse c = ok (.Ok ())) :
    (∀ j, (decoded c).fitted 0 j = 1) ∧ (decoded c).fitted * (decoded c).inverse = 1 := by
  unfold anchors.check_inverse at run
  obtain ⟨⟨⟩ | _, first, rest⟩ := bind_ok_iff.mp run
  swap
  · cases rest
  refine ⟨fun j => check_fitted_constants_spec first j.val j.isLt, ?_⟩
  ext i j
  have eq := check_inverse_product_spec rest i.val i.isLt j.val j.isLt
  rw [Matrix.mul_apply, Matrix.one_apply]
  refine (Fin.sum_univ_eq_sum_range (fun k => fittedAt c i.val k * inverseAt c k j.val) (width c)).trans
    (eq.trans ?_)
  by_cases same : i = j
  · subst j
    simp
  · have ne : i.val ≠ j.val := fun h => same (Fin.ext h)
    simp [same, ne]

end Max.BackwardEulerAnchorChecks
