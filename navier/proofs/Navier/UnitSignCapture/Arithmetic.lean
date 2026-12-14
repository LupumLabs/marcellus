import Navier.UnitSignCapture.Word
import Mathlib.Algebra.Polynomial.Coeff

/-! Stored words as integer polynomials, and the checked primitives of the emitted kernel. -/

namespace Navier.UnitSignCapture

open Aeneas Aeneas.Std Result WP ControlFlow NavierUnitSignCapture Polynomial

set_option autoImplicit false

/-- The fixed-capacity coefficient words of the kernel. -/
abbrev Words := Array kernel.Word 33#usize

theorem N_eq : kernel.N = 33#usize := by
  unfold kernel.N kernel.UNIT_SIGN_COEFFICIENTS
  rfl

/-- The `i128` zero of the input slices. -/
@[simp] theorem val_zero : (0#i128 : I128).val = 0 := by rfl

/-- Word `k` of stored words, the zero word beyond the array. -/
def wordAt (a : Words) (k : ℕ) : kernel.Word := (a.val[k]?).getD kernel.ZERO

/-- Coefficient `k` of stored words, zero beyond the array. -/
def coef (a : Words) (k : ℕ) : ℤ := wval (wordAt a k)

/-- Every stored word is canonical. -/
def Canon (a : Words) : Prop := ∀ k, Canonical (wordAt a k)

theorem length_words (a : Words) : a.val.length = 33 := a.property

theorem wordAt_lt (a : Words) {k : ℕ} (inside : k < 33) :
    wordAt a k = a.val[k]'(by rw [length_words]; exact inside) := by
  have bound : k < a.val.length := by rw [length_words]; exact inside
  simp [wordAt, List.getElem?_eq_getElem bound]

theorem wordAt_ge (a : Words) {k : ℕ} (outside : 33 ≤ k) : wordAt a k = kernel.ZERO := by
  have bound : a.val.length ≤ k := by rw [length_words]; exact outside
  simp [wordAt, List.getElem?_eq_none bound]

theorem coef_lt (a : Words) {k : ℕ} (inside : k < 33) :
    coef a k = wval (a.val[k]'(by rw [length_words]; exact inside)) := by
  rw [coef, wordAt_lt a inside]

theorem coef_ge (a : Words) {k : ℕ} (outside : 33 ≤ k) : coef a k = 0 := by
  rw [coef, wordAt_ge a outside, wval_ZERO]

theorem wordAt_set (a : Words) (i : Usize) (x : kernel.Word) (k : ℕ) (inside : i.val < 33) :
    wordAt (a.set i x) k = if i.val = k then x else wordAt a k := by
  simp only [wordAt, Array.set_val_eq, List.getElem?_set, length_words]
  split_ifs <;> simp_all

theorem coef_set (a : Words) (i : Usize) (x : kernel.Word) (k : ℕ) (inside : i.val < 33) :
    coef (a.set i x) k = if i.val = k then wval x else coef a k := by
  rw [coef, wordAt_set a i x k inside]
  split_ifs <;> rfl

theorem wordAt_repeat (k : ℕ) : wordAt (Array.repeat 33#usize kernel.ZERO) k = kernel.ZERO := by
  rw [wordAt, Array.repeat_val, List.getElem?_replicate]
  split <;> rfl

theorem coef_repeat (k : ℕ) : coef (Array.repeat 33#usize kernel.ZERO) k = 0 := by
  rw [coef, wordAt_repeat, wval_ZERO]

theorem canon_repeat : Canon (Array.repeat 33#usize kernel.ZERO) := by
  intro k
  rw [wordAt_repeat]
  exact canonical_ZERO

theorem canon_set {a : Words} (canon : Canon a) (i : Usize) {x : kernel.Word}
    (canonical : Canonical x) (inside : i.val < 33) : Canon (a.set i x) := by
  intro k
  rw [wordAt_set a i x k inside]
  split_ifs
  · exact canonical
  · exact canon k

theorem read_word (a : Words) (k : Usize) (inside : k.val < 33) :
    Array.index_usize a k = ok (wordAt a k.val) := by
  obtain ⟨x, call, value⟩ := spec_imp_exists
    (Array.index_usize_spec a k (by simp; exact inside))
  rw [call, value, wordAt_lt a inside]

theorem read_words (a : Words) (k : Usize) (inside : k.val < 33) :
    ∃ x, Array.index_usize a k = ok x ∧ wval x = coef a k.val :=
  ⟨wordAt a k.val, read_word a k inside, rfl⟩

theorem update_words (a : Words) (k : Usize) (x : kernel.Word) (inside : k.val < 33) :
    Array.update a k x = ok (a.set k x) := by
  obtain ⟨b, call, value⟩ := spec_imp_exists
    (Array.update_spec a k x (by simp; exact inside))
  rw [call, value]

/-- The polynomial of stored words. -/
noncomputable def toPoly (a : Words) : ℤ[X] :=
  ∑ k ∈ Finset.range 33, C (coef a k) * X ^ k

theorem coeff_toPoly (a : Words) (k : ℕ) : (toPoly a).coeff k = coef a k := by
  simp only [toPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases inside : k < 33
  · rw [Finset.sum_eq_single k]
    · simp
    · intro i _ different
      simp [Ne.symm different]
    · intro absent
      simp_all
  · rw [coef_ge a (by omega)]
    apply Finset.sum_eq_zero
    intro i member
    simp only [Finset.mem_range] at member
    simp [show k ≠ i by omega]

theorem toPoly_eq_of_coef (a : Words) (target : ℤ[X])
    (low : ∀ k < 33, coef a k = target.coeff k) (high : ∀ k, 33 ≤ k → target.coeff k = 0) :
    toPoly a = target := by
  ext k
  rw [coeff_toPoly]
  by_cases inside : k < 33
  · exact low k inside
  · rw [coef_ge a (by omega), high k (by omega)]

theorem toPoly_repeat : toPoly (Array.repeat 33#usize kernel.ZERO) = 0 := by
  apply toPoly_eq_of_coef
  · intro k _
    simp [coef_repeat]
  · intro k _
    simp

theorem toPoly_congr {a b : Words} (same : ∀ k < 33, coef a k = coef b k) :
    toPoly a = toPoly b := by
  apply toPoly_eq_of_coef
  · intro k inside
    rw [coeff_toPoly, same k inside]
  · intro k outside
    rw [coeff_toPoly, coef_ge b outside]

theorem coeff_mul_X' (p : ℤ[X]) (k : ℕ) :
    (p * X).coeff k = if k = 0 then 0 else p.coeff (k - 1) := by
  cases k with
  | zero => simp
  | succ k => simp [coeff_mul_X]

/-- The polynomial that one `step` call computes. -/
noncomputable def stepPoly (poly : Words) (low high factor : ℤ) (other : Words) : ℤ[X] :=
  toPoly poly * (C low + C high * X) + C factor * toPoly other

theorem stepPoly_coeff (poly : Words) (low high factor : ℤ) (other : Words) (k : ℕ) :
    (stepPoly poly low high factor other).coeff k =
      low * coef poly k + high * (toPoly poly * X).coeff k + factor * coef other k := by
  have split : stepPoly poly low high factor other =
      C low * toPoly poly + C high * (toPoly poly * X) + C factor * toPoly other := by
    unfold stepPoly
    ring
  rw [split, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_toPoly,
    coeff_toPoly]

private theorem step_loop_spec (poly : Words) (low high factor : kernel.Word) (other : Words)
    (fits : wval high = 0 ∨ coef poly 32 = 0) :
    kernel.step_loop poly low high factor other (Array.repeat 33#usize kernel.ZERO) kernel.ZERO
      0#usize ⦃ out => ∀ r, out = some r →
        toPoly r = stepPoly poly (wval low) (wval high) (wval factor) other ⦄ := by
  unfold kernel.step_loop
  apply loop.spec_decr_nat
    (measure := fun state : Words × kernel.Word × Usize => 33 - state.2.2.val)
    (inv := fun state : Words × kernel.Word × Usize =>
      state.2.2.val ≤ 33 ∧ wval state.2.1 = (toPoly poly * X).coeff state.2.2.val ∧
      ∀ i < state.2.2.val,
        coef state.1 i = (stepPoly poly (wval low) (wval high) (wval factor) other).coeff i)
  · rintro ⟨out, previous, k⟩ ⟨bounded, carried, filled⟩
    dsimp only at bounded carried filled
    simp only [kernel.step_loop.body, N_eq]
    by_cases running : k < 33#usize
    · rw [if_pos running]
      have inside : k.val < 33 := by scalar_tac
      obtain ⟨current, readPoly, currentVal⟩ := read_words poly k inside
      obtain ⟨term, readOther, termVal⟩ := read_words other k inside
      simp only [readPoly, readOther, word_mul_eq, word_add_eq, bind_tc_ok]
      cases shiftedCall : mulW high previous with
      | none => simp
      | some shifted =>
      cases keptCall : mulW low current with
      | none => simp
      | some kept =>
      cases addedCall : mulW factor term with
      | none => simp
      | some added =>
      cases partialCall : addW kept shifted with
      | none => simp [partialCall]
      | some partialSum =>
      cases sumCall : addW partialSum added with
      | none => simp [partialCall, sumCall]
      | some sum =>
      obtain ⟨next, nextCall, nextVal⟩ := spec_imp_exists
        (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have nextIs : next.val = k.val + 1 := by scalar_tac
      simp only [partialCall, sumCall, update_words out k sum inside, nextCall, bind_tc_ok,
        spec_ok]
      refine ⟨⟨by scalar_tac, ?_, ?_⟩, by scalar_tac⟩
      · rw [nextIs, coeff_mul_X', if_neg (by omega), Nat.add_sub_cancel, coeff_toPoly,
          currentVal]
      · intro i below
        rw [coef_set out k sum i inside]
        split_ifs with same
        · rw [← same, stepPoly_coeff, add_some sumCall, add_some partialCall,
            mul_some keptCall, mul_some shiftedCall, mul_some addedCall, currentVal, termVal,
            carried]
        · exact filled i (by scalar_tac)
    · rw [if_neg running]
      simp only [spec_ok]
      intro r same
      cases same
      have finished : k.val = 33 := by scalar_tac
      apply toPoly_eq_of_coef
      · intro i inside
        exact filled i (by omega)
      · intro i outside
        rw [stepPoly_coeff, coef_ge poly outside, coef_ge other outside, coeff_mul_X',
          if_neg (by omega), coeff_toPoly]
        by_cases top : i = 33
        · subst top
          rcases fits with zero | zero <;> simp [zero]
        · rw [coef_ge poly (by omega)]
          ring
  · refine ⟨by simp, by simp [wval_ZERO], ?_⟩
    intro i below
    simp at below

/-- One `step` call is exact polynomial arithmetic. -/
theorem step_spec (poly : Words) (low high factor : kernel.Word) (other : Words) :
    kernel.step poly low high factor other ⦃ out => ∀ r, out = some r →
      toPoly r = toPoly poly * (C (wval low) + C (wval high) * X) +
        C (wval factor) * toPoly other ⦄ := by
  unfold kernel.step kernel.shift_fits
  rw [word_is_zero_eq, bind_tc_ok]
  by_cases zero : wval high = 0
  · rw [decide_eq_true zero]
    simp only [↓reduceIte, bind_tc_ok]
    exact step_loop_spec poly low high factor other (Or.inl zero)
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
      apply step_loop_spec poly low high factor other (Or.inr _)
      rw [coef, ← lastIs]
      exact vanishes
    · simp [vanishes]

/-- Coefficient `k` of a slice, zero beyond its length. -/
def sliceCoef (s : Slice I128) (k : ℕ) : ℤ := ((s.val[k]?).getD 0#i128).val

theorem sliceCoef_ge (s : Slice I128) {k : ℕ} (outside : s.length ≤ k) : sliceCoef s k = 0 := by
  have bound : s.val.length ≤ k := outside
  simp [sliceCoef, List.getElem?_eq_none bound]

theorem sliceCoef_lt (s : Slice I128) {k : ℕ} (inside : k < s.val.length) :
    sliceCoef s k = (s.val[k]'inside).val := by
  simp [sliceCoef, List.getElem?_eq_getElem inside]

private theorem load_loop_spec (s : Slice I128) (fits : s.length ≤ 33) :
    kernel.load_loop s (Array.repeat 33#usize kernel.ZERO) 0#usize
      ⦃ out => (∀ k, coef out k = sliceCoef s k) ∧ Canon out ⦄ := by
  unfold kernel.load_loop
  apply loop.spec_decr_nat
    (measure := fun state : Words × Usize => s.length - state.2.val)
    (inv := fun state : Words × Usize =>
      state.2.val ≤ s.length ∧
        (∀ k, coef state.1 k = if k < state.2.val then sliceCoef s k else 0) ∧ Canon state.1)
  · rintro ⟨out, k⟩ ⟨bounded, filled, canon⟩
    dsimp only at bounded filled canon
    simp only [kernel.load_loop.body]
    by_cases running : k < Slice.len s
    · rw [if_pos running]
      have below : k.val < s.length := by
        have := (UScalar.lt_equiv k (Slice.len s)).1 running
        rwa [Slice.len_val] at this
      have inside : k.val < 33 := by omega
      obtain ⟨x, read, value⟩ := spec_imp_exists (Slice.index_usize_spec s k below)
      obtain ⟨next, nextCall, nextVal⟩ := spec_imp_exists
        (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have nextIs : next.val = k.val + 1 := by scalar_tac
      simp only [read, word_from_i128_eq, update_words out k (ofI128 x) inside, nextCall,
        bind_tc_ok, spec_ok]
      refine ⟨⟨by omega, ?_, canon_set canon k (canonical_ofI128 x) inside⟩, by omega⟩
      intro i
      rw [coef_set out k (ofI128 x) i inside, nextIs]
      split_ifs with same before before
      · rw [← same, wval_ofI128, value, sliceCoef_lt s below]
      · omega
      · rw [filled i, if_pos (by omega)]
      · rw [filled i, if_neg (by omega)]
    · rw [if_neg running]
      simp only [spec_ok]
      have finished : k.val = s.length := by
        have := (UScalar.lt_equiv k (Slice.len s)).not.1 running
        rw [Slice.len_val] at this
        omega
      refine ⟨fun i => ?_, canon⟩
      rw [filled i]
      split_ifs with before
      · rfl
      · rw [sliceCoef_ge s (by omega)]
  · refine ⟨by simp, ?_, canon_repeat⟩
    intro k
    simp [coef_repeat]

/-- Loading pads the slice with canonical zero words, or refuses beyond 33 coefficients. -/
theorem load_spec (s : Slice I128) :
    kernel.load s ⦃ out => match out with
      | none => 33 < s.length
      | some r => s.length ≤ 33 ∧ (∀ k, coef r k = sliceCoef s k) ∧ Canon r ⦄ := by
  unfold kernel.load
  by_cases over : Slice.len s > kernel.N
  · rw [if_pos over]
    simp only [spec_ok]
    have := (UScalar.lt_equiv kernel.N (Slice.len s)).1 over
    rw [Slice.len_val, N_eq] at this
    simpa using this
  · rw [if_neg over]
    have fits : s.length ≤ 33 := by
      have := (UScalar.lt_equiv kernel.N (Slice.len s)).not.1 over
      rw [Slice.len_val, N_eq] at this
      simp at this
      omega
    obtain ⟨r, call, post⟩ := spec_imp_exists (load_loop_spec s fits)
    simp only [call, bind_tc_ok, spec_ok]
    exact ⟨fits, post.1, post.2⟩

/-- No reported difference means equal words. -/
theorem first_difference_spec (a b : Words) :
    kernel.first_difference a b ⦃ out => out = none → ∀ k < 33, coef a k = coef b k ⦄ := by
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
      · simp [equal]
    · rw [if_neg running]
      simp only [spec_ok]
      intro _ i below
      exact same i (by scalar_tac)
  · exact ⟨by simp, by simp⟩

/-- `pow2` returns the exact power when it fits. -/
theorem pow2_spec (depth : U32) :
    kernel.pow2 depth ⦃ out => ∀ v, out = some v → wval v = 2 ^ depth.val ⦄ := by
  unfold kernel.pow2 kernel.pow2_loop
  apply loop.spec_decr_nat
    (measure := fun state : kernel.Word × U32 => depth.val - state.2.val)
    (inv := fun state : kernel.Word × U32 => state.2.val ≤ depth.val ∧
      wval state.1 = 2 ^ state.2.val)
  · rintro ⟨value, d⟩ ⟨bounded, current⟩
    dsimp only at bounded current
    simp only [kernel.pow2_loop.body, word_mul_eq]
    by_cases running : d < depth
    · rw [if_pos running]
      have below : d.val < depth.val := by scalar_tac
      simp only [bind_tc_ok]
      cases doubled : mulW value kernel.TWO with
      | none => simp
      | some next =>
        obtain ⟨nextD, nextCall, nextVal⟩ := spec_imp_exists
          (U32.add_spec (x := d) (y := 1#u32) (by scalar_tac))
        have nextIs : nextD.val = d.val + 1 := by scalar_tac
        simp only [nextCall, bind_tc_ok, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [mul_some doubled, current, nextIs, pow_succ, wval_TWO]
    · rw [if_neg running]
      simp only [spec_ok]
      intro v same
      cases same
      have finished : d.val = depth.val := by scalar_tac
      rw [current, finished]
  · exact ⟨by simp, by simp [wval_ONE]⟩

end Navier.UnitSignCapture
