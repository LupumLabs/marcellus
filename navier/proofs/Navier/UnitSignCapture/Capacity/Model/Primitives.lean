import Navier.UnitSignCapture.Arithmetic
import Navier.UnitSignCapture.Capacity.Wide

/-! Word-dependent link, primitives. The files under `Capacity/Model/` are the only part of the
capacity theorems that reads the extracted code, and the only part to re-prove when `Word`
changes. The word range is `WordRange`, `|x| < 2^2240`.

`step_result`: `step` returns `some r` iff `StepFits WordRange` (shift guard and every slot in
range), and then `r` holds `stepCoef` below 33 in canonical words. `pow2_result`:
`some (2 ^ depth)`, canonical, if `depth ≤ 2239`, `none` if `2240 ≤ depth`.
`first_difference_result` (canonical words): `none` iff the words agree below 33.
`first_bad_control_result` (for `degree.val < 33`, canonical controls): `none` iff the control
test holds. Each result is stated as a specification, so the call returns `ok`. -/

namespace Navier.UnitSignCapture.Capacity

open Aeneas Aeneas.Std Result WP ControlFlow NavierUnitSignCapture

set_option autoImplicit false

-- The word bound `2^2240` is evaluated by the arithmetic tactics.
set_option exponentiation.threshold 2300

/-- The 35-limb range contains the symmetric range `|x| ≤ 2^2240 − 1` of `Capacity/Wide`. -/
theorem wordRange_of_within {x : ℤ} (h : Within wideBound x) : WordRange x := by
  unfold Within wideBound at h
  unfold WordRange
  omega

theorem within_of_wordRange {x : ℤ} (h : WordRange x) : Within wideBound x := by
  unfold WordRange at h
  unfold Within wideBound
  omega

theorem wordRange_of_abs {x : ℤ} {e : ℕ} (he : e ≤ 2239) (hx : |x| ≤ 2 ^ e) : WordRange x := by
  unfold WordRange
  have : (2 : ℤ) ^ e < 2 ^ 2240 := pow_lt_pow_right₀ (by norm_num) (by omega)
  linarith

/-! `step`. -/

/-- `none ↦ ¬ StepFits WordRange ...`; `some r ↦ StepFits WordRange ...`, `r` holds `stepCoef`
below 33 and its words are canonical. -/
abbrev StepOutcome (poly : Words) (low high factor : kernel.Word) (other : Words) :
    Option Words → Prop
  | none => ¬ StepFits WordRange (coef poly) (wval low) (wval high) (wval factor) (coef other)
  | some r => StepFits WordRange (coef poly) (wval low) (wval high) (wval factor) (coef other) ∧
      (∀ k < 33, coef r k = stepCoef (coef poly) (wval low) (wval high) (wval factor)
        (coef other) k) ∧ Canon r

private theorem step_loop_result (poly : Words) (low high factor : kernel.Word) (other : Words)
    (fits : wval high = 0 ∨ coef poly 32 = 0) :
    kernel.step_loop poly low high factor other (Array.repeat 33#usize kernel.ZERO) kernel.ZERO
      0#usize ⦃ out => StepOutcome poly low high factor other out ⦄ := by
  unfold kernel.step_loop
  apply loop.spec_decr_nat
    (measure := fun state : Words × kernel.Word × Usize => 33 - state.2.2.val)
    (inv := fun state : Words × kernel.Word × Usize =>
      state.2.2.val ≤ 33 ∧ wval state.2.1 = prev (coef poly) state.2.2.val ∧
      (∀ i < state.2.2.val, SlotFits WordRange (coef poly) (wval low) (wval high) (wval factor)
        (coef other) i ∧
        coef state.1 i = stepCoef (coef poly) (wval low) (wval high) (wval factor)
          (coef other) i) ∧ Canon state.1)
  · rintro ⟨out, previous, k⟩ ⟨bounded, carried, filled, canon⟩
    dsimp only at bounded carried filled canon
    simp only [kernel.step_loop.body, N_eq]
    by_cases running : k < 33#usize
    · rw [if_pos running]
      have inside : k.val < 33 := by scalar_tac
      have refuse : ¬ SlotFits WordRange (coef poly) (wval low) (wval high) (wval factor)
          (coef other) k.val →
          ¬ StepFits WordRange (coef poly) (wval low) (wval high) (wval factor) (coef other) :=
        fun bad all => bad (all.2 k.val inside)
      obtain ⟨current, readPoly, currentVal⟩ := read_words poly k inside
      obtain ⟨term, readOther, termVal⟩ := read_words other k inside
      simp only [readPoly, readOther, word_mul_eq, word_add_eq, bind_tc_ok]
      cases shiftedCall : mulW high previous with
      | none =>
        simp only [spec_ok, StepOutcome]
        exact refuse fun slot => mul_none shiftedCall (carried ▸ slot.1)
      | some shifted =>
      cases keptCall : mulW low current with
      | none =>
        simp only [spec_ok, StepOutcome]
        exact refuse fun slot => mul_none keptCall (currentVal ▸ slot.2.1)
      | some kept =>
      cases addedCall : mulW factor term with
      | none =>
        simp only [spec_ok, StepOutcome]
        exact refuse fun slot => mul_none addedCall (termVal ▸ slot.2.2.1)
      | some added =>
      cases partialCall : addW kept shifted with
      | none =>
        simp only [partialCall, spec_ok, StepOutcome]
        refine refuse fun slot => add_none partialCall ?_
        rw [mul_some keptCall, mul_some shiftedCall, currentVal, carried]
        exact slot.2.2.2.1
      | some partialSum =>
      cases sumCall : addW partialSum added with
      | none =>
        simp only [partialCall, sumCall, spec_ok, StepOutcome]
        refine refuse fun slot => add_none sumCall ?_
        rw [add_some partialCall, mul_some keptCall, mul_some shiftedCall, mul_some addedCall,
          currentVal, carried, termVal]
        exact slot.2.2.2.2
      | some sum =>
      obtain ⟨next, nextCall, nextVal⟩ := spec_imp_exists
        (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have nextIs : next.val = k.val + 1 := by scalar_tac
      simp only [partialCall, sumCall, update_words out k sum inside, nextCall, bind_tc_ok,
        spec_ok]
      refine ⟨⟨by scalar_tac, ?_, ?_, canon_set canon k (add_canonical sumCall) inside⟩,
        by scalar_tac⟩
      · rw [nextIs, prev, if_neg (by omega), Nat.add_sub_cancel, currentVal]
      · intro i below
        rw [nextIs] at below
        by_cases same : i = k.val
        · subst same
          have hs := mul_fits shiftedCall
          have hk := mul_fits keptCall
          have ha := mul_fits addedCall
          have hp := add_fits partialCall
          have hsum := add_fits sumCall
          rw [mul_some keptCall, mul_some shiftedCall] at hp
          rw [add_some partialCall, mul_some keptCall, mul_some shiftedCall,
            mul_some addedCall] at hsum
          rw [carried] at hs hp hsum
          rw [currentVal] at hk hp hsum
          rw [termVal] at ha hsum
          refine ⟨⟨hs, hk, ha, hp, hsum⟩, ?_⟩
          · rw [coef_set out k sum _ inside, if_pos rfl, add_some sumCall, add_some partialCall,
              mul_some keptCall, mul_some shiftedCall, mul_some addedCall, currentVal, carried,
              termVal, stepCoef]
        · refine ⟨(filled i (by omega)).1, ?_⟩
          rw [coef_set out k sum i inside, if_neg (Ne.symm same)]
          exact (filled i (by omega)).2
    · rw [if_neg running]
      simp only [spec_ok, StepOutcome]
      have finished : k.val = 33 := by scalar_tac
      refine ⟨⟨fits, fun i inside => (filled i (by omega)).1⟩, fun i inside =>
        (filled i (by omega)).2, canon⟩
  · refine ⟨by simp, by simp [prev, wval_ZERO], ?_, canon_repeat⟩
    intro i below
    simp at below

/-- `step` returns `some r` iff
`StepFits WordRange (coef poly) (wval low) (wval high) (wval factor) (coef other)`, and then
`coef r k = stepCoef (coef poly) (wval low) (wval high) (wval factor) (coef other) k` for
`k < 33` and `Canon r`. -/
theorem step_result (poly : Words) (low high factor : kernel.Word) (other : Words) :
    kernel.step poly low high factor other
      ⦃ out => StepOutcome poly low high factor other out ⦄ := by
  unfold kernel.step kernel.shift_fits
  rw [word_is_zero_eq, bind_tc_ok]
  by_cases zero : wval high = 0
  · rw [decide_eq_true zero]
    simp only [↓reduceIte, bind_tc_ok]
    exact step_loop_result poly low high factor other (Or.inl zero)
  · rw [decide_eq_false zero]
    simp only [Bool.false_eq_true, ↓reduceIte, N_eq]
    obtain ⟨last, lastCall, lastVal⟩ := spec_imp_exists
      (Usize.sub_spec (x := 33#usize) (y := 1#usize) (by scalar_tac))
    have inside : last.val < 33 := by scalar_tac
    have lastIs : last.val = 32 := by scalar_tac
    simp only [lastCall, read_word poly last inside, word_is_zero_eq, bind_tc_ok]
    by_cases vanishes : wval (wordAt poly last.val) = 0
    · rw [decide_eq_true vanishes]
      simp only [↓reduceIte]
      apply step_loop_result poly low high factor other (Or.inr _)
      rw [coef, ← lastIs]
      exact vanishes
    · rw [decide_eq_false vanishes]
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, StepOutcome]
      rintro ⟨shift, -⟩
      rcases shift with h | h
      · exact zero h
      · apply vanishes
        rw [lastIs]
        exact h

/-- Under `StepFits WordRange`, `step` returns `some r` with `r` holding `stepCoef` below 33 in
canonical words. -/
theorem step_some {poly : Words} {low high factor : kernel.Word} {other : Words}
    (fits : StepFits WordRange (coef poly) (wval low) (wval high) (wval factor) (coef other)) :
    ∃ r, kernel.step poly low high factor other = ok (some r) ∧
      (∀ k < 33, coef r k = stepCoef (coef poly) (wval low) (wval high) (wval factor)
        (coef other) k) ∧ Canon r := by
  obtain ⟨o, call, post⟩ := spec_imp_exists (step_result poly low high factor other)
  cases o with
  | none => exact absurd fits post
  | some r => exact ⟨r, call, post.2⟩

/-- Without `StepFits WordRange`, `step` returns `none`. -/
theorem step_none {poly : Words} {low high factor : kernel.Word} {other : Words}
    (bad : ¬ StepFits WordRange (coef poly) (wval low) (wval high) (wval factor) (coef other)) :
    kernel.step poly low high factor other = ok none := by
  obtain ⟨o, call, post⟩ := spec_imp_exists (step_result poly low high factor other)
  cases o with
  | none => exact call
  | some r => exact absurd post.1 bad

/-! `pow2`. -/

/-- `pow2 depth` returns `some v` with `depth.val ≤ 2239`, `wval v = 2 ^ depth.val` and `v`
canonical, or `none` with `2240 ≤ depth.val`. -/
theorem pow2_result (depth : U32) :
    kernel.pow2 depth ⦃ out => match out with
      | none => 2240 ≤ depth.val
      | some v => depth.val ≤ 2239 ∧ wval v = 2 ^ depth.val ∧ Canonical v ⦄ := by
  unfold kernel.pow2 kernel.pow2_loop
  apply loop.spec_decr_nat
    (measure := fun state : kernel.Word × U32 => depth.val - state.2.val)
    (inv := fun state : kernel.Word × U32 => state.2.val ≤ depth.val ∧ state.2.val ≤ 2239 ∧
      wval state.1 = 2 ^ state.2.val ∧ Canonical state.1)
  · rintro ⟨value, d⟩ ⟨bounded, small, current, canonical⟩
    dsimp only at bounded small current canonical
    simp only [kernel.pow2_loop.body, word_mul_eq]
    by_cases running : d < depth
    · rw [if_pos running]
      have below : d.val < depth.val := by scalar_tac
      simp only [bind_tc_ok]
      have product : wval value * wval kernel.TWO = 2 ^ (d.val + 1) := by
        rw [current, wval_TWO, pow_succ]
      cases doubled : mulW value kernel.TWO with
      | none =>
        simp only [spec_ok]
        have bad := mul_none doubled
        rw [product] at bad
        by_contra deep
        apply bad
        exact wordRange_of_abs (e := d.val + 1) (by omega) (by rw [abs_of_nonneg (by positivity)])
      | some next =>
        obtain ⟨nextD, nextCall, nextVal⟩ := spec_imp_exists
          (U32.add_spec (x := d) (y := 1#u32) (by scalar_tac))
        have nextIs : nextD.val = d.val + 1 := by scalar_tac
        simp only [nextCall, bind_tc_ok, spec_ok]
        have fit := mul_fits doubled
        rw [product] at fit
        have small' : d.val + 1 ≤ 2239 := by
          by_contra big
          have h2240 : (2 : ℤ) ^ 2240 ≤ 2 ^ (d.val + 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          unfold WordRange at fit
          rw [abs_of_nonneg (by positivity)] at fit
          linarith
        refine ⟨⟨by omega, by omega, ?_, mul_canonical doubled⟩, by omega⟩
        rw [nextIs, mul_some doubled, product]
    · rw [if_neg running]
      simp only [spec_ok]
      have finished : d.val = depth.val := by scalar_tac
      exact ⟨by omega, by rw [current, finished], canonical⟩
  · exact ⟨by simp, by simp, by simp [wval_ONE], canonical_ONE⟩

/-! Coefficient comparison and the control test. -/

/-- For canonical words, `first_difference a b` returns `none` iff `coef a k = coef b k` for
every `k < 33`. -/
theorem first_difference_result (a b : Words) (ca : Canon a) (cb : Canon b) :
    kernel.first_difference a b ⦃ out => out = none ↔ ∀ k < 33, coef a k = coef b k ⦄ := by
  unfold kernel.first_difference kernel.first_difference_loop
  apply loop.spec_decr_nat
    (measure := fun k : Usize => 33 - k.val)
    (inv := fun k : Usize => k.val ≤ 33 ∧ ∀ i < k.val, coef a i = coef b i)
  · rintro k ⟨bounded, same⟩
    simp only [kernel.first_difference_loop.body, N_eq]
    by_cases running : k < 33#usize
    · rw [if_pos running]
      have inside : k.val < 33 := by scalar_tac
      simp only [read_word a k inside, read_word b k inside, word_eq_eq, bind_tc_ok]
      by_cases equal : eqW (wordAt a k.val) (wordAt b k.val) = true
      · obtain ⟨next, nextCall, nextVal⟩ := spec_imp_exists
          (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        have nextIs : next.val = k.val + 1 := by scalar_tac
        simp only [equal, ↓reduceIte, nextCall, bind_tc_ok, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro i below
        rw [nextIs] at below
        by_cases last : i = k.val
        · rw [last]
          exact eq_of_eqW equal
        · exact same i (by omega)
      · simp only [equal, Bool.false_eq_true, ↓reduceIte, spec_ok]
        simp only [reduceCtorEq, false_iff, not_forall]
        refine ⟨k.val, inside, fun h => equal (eqW_of_val (ca k.val) (cb k.val) h)⟩
    · rw [if_neg running]
      simp only [spec_ok, true_iff]
      intro i below
      exact same i (by scalar_tac)
  · exact ⟨by simp, by simp⟩

/-- For `degree.val < 33` and canonical controls: `first_bad_control controls degree` returns
`none` iff `0 < coef controls 0`, `0 < coef controls degree.val` and `0 ≤ coef controls k` for
`k < 33`. -/
theorem first_bad_control_result (controls : Words) (degree : Usize) (inside : degree.val < 33)
    (canon : Canon controls) :
    kernel.first_bad_control controls degree ⦃ out => out = none ↔
      (0 < coef controls 0 ∧ 0 < coef controls degree.val ∧
        ∀ k < 33, 0 ≤ coef controls k) ⦄ := by
  unfold kernel.first_bad_control
  simp only [read_word controls 0#usize (by simp), word_is_positive_eq, bind_tc_ok]
  by_cases low : 0 < wval (wordAt controls (0#usize).val)
  swap
  · rw [decide_eq_false low]
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, reduceCtorEq, false_iff, not_and]
    intro pos
    exact absurd pos low
  rw [decide_eq_true low]
  simp only [↓reduceIte]
  have firstPos : 0 < coef controls 0 := low
  simp only [read_word controls degree inside, bind_tc_ok]
  by_cases lowLast : 0 < wval (wordAt controls degree.val)
  swap
  · rw [decide_eq_false lowLast]
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, reduceCtorEq, false_iff, not_and]
    intro _ pos
    exact absurd pos lowLast
  rw [decide_eq_true lowLast]
  simp only [↓reduceIte]
  have lastPos : 0 < coef controls degree.val := lowLast
  unfold kernel.first_bad_control_loop
  apply loop.spec_decr_nat
    (measure := fun k : Usize => 33 - k.val)
    (inv := fun k : Usize => k.val ≤ 33 ∧ ∀ i < k.val, 0 ≤ coef controls i)
  · rintro k ⟨bounded, signs⟩
    simp only [kernel.first_bad_control_loop.body, N_eq]
    by_cases running : k < 33#usize
    · rw [if_pos running]
      have kInside : k.val < 33 := by scalar_tac
      simp only [read_word controls k kInside, word_is_negative_eq, bind_tc_ok]
      cases negative : (wordAt controls k.val).negative with
      | true =>
        simp only [↓reduceIte, spec_ok, reduceCtorEq, false_iff, not_and]
        intro _ _ all
        have := (negative_iff (canon k.val)).mp negative
        have := all k.val kInside
        exact absurd this (by unfold coef; omega)
      | false =>
      obtain ⟨next, nextCall, _⟩ := spec_imp_exists
        (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have nextIs : next.val = k.val + 1 := by scalar_tac
      simp only [Bool.false_eq_true, ↓reduceIte, nextCall, bind_tc_ok, spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro i below
      by_cases last : i = k.val
      · rw [last]
        exact nonneg_of_not_negative negative
      · exact signs i (by omega)
    · rw [if_neg running]
      simp only [spec_ok, true_iff]
      exact ⟨firstPos, lastPos, fun i below => signs i (by scalar_tac)⟩
  · refine ⟨by simp, ?_⟩
    intro i below
    have zero : i = 0 := by simp at below; omega
    rw [zero]
    exact firstPos.le

end Navier.UnitSignCapture.Capacity
