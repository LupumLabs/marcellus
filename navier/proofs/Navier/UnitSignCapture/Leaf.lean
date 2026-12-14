import Navier.UnitSignCapture.Arithmetic
import Navier.UnitSignCapture.Bernstein

/-! The emitted leaf test and the ordered dyadic cover: `check_leaves` accepts only when the
factor is positive on `[0, 1]`. -/

namespace Navier.UnitSignCapture

open Aeneas Aeneas.Std Result WP ControlFlow NavierUnitSignCapture Polynomial

set_option autoImplicit false

/-- The factor `h` of formal degree `n` as a real function. -/
noncomputable def factorValue (factor : Words) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (coef factor j : ℝ) * x ^ j

theorem toPoly_single (x : kernel.Word) :
    toPoly ((Array.repeat 33#usize kernel.ZERO).set 0#usize x) = C (wval x) := by
  apply toPoly_eq_of_coef
  · intro k inside
    rw [coef_set _ _ _ _ (by simp), coeff_C, coef_repeat]
    by_cases zero : k = 0
    · simp [zero]
    · simp [Ne.symm zero, zero]
  · intro k outside
    rw [coeff_C, if_neg (by omega)]

private theorem horner_sum (h : ℕ → ℤ) (L M : ℤ[X]) (d j : ℕ) (below : j + 1 ≤ d) :
    ∑ m ∈ Finset.range (d - j + 1), C (h (j + m)) * L ^ m * M ^ (d - j - m) =
      (∑ m ∈ Finset.range (d - (j + 1) + 1), C (h (j + 1 + m)) * L ^ m *
        M ^ (d - (j + 1) - m)) * L + C (h j) * M ^ (d - j) := by
  rw [show d - j + 1 = (d - (j + 1) + 1) + 1 by omega, Finset.sum_range_succ', Finset.sum_mul]
  simp only [add_zero, pow_zero, mul_one, Nat.sub_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [show j + (m + 1) = j + 1 + m by omega, show d - j - (m + 1) = d - (j + 1) - m by omega,
    pow_succ]
  ring

/-- The leaf loop forms the coefficients of `G` exactly. -/
theorem leaf_controls_spec (factor : Words) (degree : Usize) (index scale : kernel.Word)
    (inside : degree.val < 33) :
    kernel.leaf_controls factor degree index scale ⦃ out => ∀ r, out = some r →
      toPoly r = leafPoly (coef factor) degree.val (wval index) (wval scale) ⦄ := by
  unfold kernel.leaf_controls
  simp only [word_add_eq, bind_tc_ok]
  cases nextCall : addW index kernel.ONE with
  | none => simp
  | some next =>
  have nextVal : wval next = wval index + 1 := by rw [add_some nextCall, wval_ONE]
  obtain ⟨top, readTop, topVal⟩ := read_words factor degree inside
  simp only [update_words _ 0#usize _ (by simp), readTop, bind_tc_ok]
  unfold kernel.leaf_controls_loop
  set L : ℤ[X] := C (wval index) + C (wval index + 1) * X with hL
  set M : ℤ[X] := C (wval scale) + C (wval scale) * X with hM
  apply loop.spec_decr_nat
    (measure := fun state : Words × Words × Usize => state.2.2.val)
    (inv := fun state : Words × Words × Usize => state.2.2.val ≤ degree.val ∧
      toPoly state.1 = M ^ (degree.val - state.2.2.val) ∧
      toPoly state.2.1 = ∑ m ∈ Finset.range (degree.val - state.2.2.val + 1),
        C (coef factor (state.2.2.val + m)) * L ^ m * M ^ (degree.val - state.2.2.val - m))
  · rintro ⟨power, acc, j⟩ ⟨bounded, powerIs, accIs⟩
    dsimp only at bounded powerIs accIs
    simp only [kernel.leaf_controls_loop.body]
    by_cases running : j > 0#usize
    · rw [if_pos running]
      have positive : 0 < j.val := by scalar_tac
      obtain ⟨previous, previousCall, _⟩ := spec_imp_exists
        (Usize.sub_spec (x := j) (y := 1#usize) (by scalar_tac))
      have previousIs : previous.val + 1 = j.val := by scalar_tac
      simp only [previousCall, bind_tc_ok]
      obtain ⟨o, powerCall, powerPost⟩ := spec_imp_exists
        (step_spec power scale scale kernel.ZERO (Array.repeat 33#usize kernel.ZERO))
      rw [powerCall, bind_tc_ok]
      cases o with
      | none => simp
      | some nextPower =>
      obtain ⟨c, readC, cVal⟩ := read_words factor previous (by omega)
      simp only [readC, bind_tc_ok]
      obtain ⟨o, accCall, accPost⟩ := spec_imp_exists
        (step_spec acc index next c nextPower)
      rw [accCall, bind_tc_ok]
      cases o with
      | none => simp
      | some nextAcc =>
      simp only [spec_ok]
      have newPower : toPoly nextPower = M ^ (degree.val - previous.val) := by
        rw [powerPost nextPower rfl, powerIs, toPoly_repeat, wval_ZERO, map_zero, zero_mul,
          add_zero, show degree.val - previous.val = degree.val - j.val + 1 by omega, pow_succ]
      refine ⟨⟨by omega, newPower, ?_⟩, by omega⟩
      rw [accPost nextAcc rfl, accIs, newPower, nextVal, cVal, ← previousIs,
        horner_sum (coef factor) L M degree.val previous.val (by omega)]
    · rw [if_neg running]
      simp only [spec_ok]
      intro r same
      cases same
      have finished : j.val = 0 := by scalar_tac
      rw [accIs, finished, leafPoly]
      apply Finset.sum_congr (by simp)
      intro m _
      simp only [Nat.zero_add, Nat.sub_zero, hL, hM]
  · refine ⟨le_rfl, by rw [toPoly_single, Nat.sub_self, pow_zero, wval_ONE, map_one], ?_⟩
    rw [toPoly_single, Nat.sub_self, topVal]
    simp

/-- No failing control means the leaf test passes. -/
theorem first_bad_control_spec (controls : Words) (degree : Usize) (inside : degree.val < 33) :
    kernel.first_bad_control controls degree ⦃ out => out = none →
      0 < coef controls 0 ∧ 0 < coef controls degree.val ∧
        ∀ k < 33, 0 ≤ coef controls k ⦄ := by
  unfold kernel.first_bad_control
  simp only [read_word controls 0#usize (by simp), word_is_positive_eq, bind_tc_ok]
  by_cases low : 0 < wval (wordAt controls (0#usize).val)
  swap
  · rw [decide_eq_false low]
    simp
  rw [decide_eq_true low]
  simp only [↓reduceIte]
  have firstPos : 0 < coef controls 0 := low
  simp only [read_word controls degree inside, bind_tc_ok]
  by_cases lowLast : 0 < wval (wordAt controls degree.val)
  swap
  · rw [decide_eq_false lowLast]
    simp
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
      | true => simp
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
      simp only [spec_ok]
      intro _
      exact ⟨firstPos, lastPos, fun i below => signs i (by scalar_tac)⟩
  · refine ⟨by simp, ?_⟩
    intro i below
    have zero : i = 0 := by simp at below; omega
    rw [zero]
    exact firstPos.le

/-- A passing leaf test proves `h > 0` on the closed leaf. -/
theorem leaf_cover (factor : Words) (degree : ℕ) (a D : ℕ) (controls : Words)
    (controlsIs : toPoly controls = leafPoly (coef factor) degree a (2 ^ D))
    (first : 0 < coef controls 0) (last : 0 < coef controls degree)
    (signs : ∀ k < 33, 0 ≤ coef controls k) :
    ∀ x ∈ Set.Icc ((a : ℝ) / 2 ^ D) (((a : ℝ) + 1) / 2 ^ D), 0 < factorValue factor degree x := by
  apply leaf_positive (coef factor) degree a D
  · intro k
    rw [← controlsIs, coeff_toPoly]
    by_cases inside : k < 33
    · exact signs k inside
    · rw [coef_ge controls (by omega)]
  · rw [← controlsIs, coeff_toPoly]
    exact first
  · rw [← controlsIs, coeff_toPoly]
    exact last

/-- The cursor invariant of the leaf loop: `h > 0` left of the cursor, and at the cursor once
a leaf has been read. -/
def Covered (factor : Words) (degree : ℕ) (cursor : ℤ) (cursorScale : ℤ) (started : Prop) :
    Prop :=
  0 ≤ cursor ∧ (∃ e : ℕ, cursorScale = 2 ^ e) ∧
    (∀ x : ℝ, 0 ≤ x → x < (cursor : ℝ) / cursorScale → 0 < factorValue factor degree x) ∧
    (started → 0 < factorValue factor degree ((cursor : ℝ) / cursorScale))

private theorem covered_step (factor : Words) (degree : ℕ) (cursor cursorScale : ℤ)
    (started : Prop) (covered : Covered factor degree cursor cursorScale started)
    (a D : ℕ) (meets : (a : ℤ) * cursorScale = cursor * 2 ^ D)
    (leaf : ∀ x ∈ Set.Icc ((a : ℝ) / 2 ^ D) (((a : ℝ) + 1) / 2 ^ D),
      0 < factorValue factor degree x) :
    Covered factor degree ((a : ℤ) + 1) (2 ^ D) True := by
  obtain ⟨_, ⟨e, scaleIs⟩, before, _⟩ := covered
  have scalePos : (0 : ℝ) < (cursorScale : ℝ) := by rw [scaleIs]; positivity
  have powPos : (0 : ℝ) < 2 ^ D := by positivity
  have left : (a : ℝ) / 2 ^ D = (cursor : ℝ) / cursorScale := by
    rw [div_eq_div_iff powPos.ne' scalePos.ne']
    have := congrArg (fun z : ℤ => (z : ℝ)) meets
    push_cast at this
    linarith
  refine ⟨by positivity, ⟨D, rfl⟩, ?_, ?_⟩
  · intro x nonneg below
    push_cast at below
    by_cases early : x < (a : ℝ) / 2 ^ D
    · exact before x nonneg (left ▸ early)
    · exact leaf x ⟨le_of_not_gt early, below.le⟩
  · intro _
    push_cast
    exact leaf _ ⟨div_le_div_of_nonneg_right (by linarith) powPos.le, le_rfl⟩

private theorem covered_end (factor : Words) (degree : ℕ) (cursor : ℤ)
    (covered : Covered factor degree cursor cursor True) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < factorValue factor degree x := by
  obtain ⟨_, ⟨e, scaleIs⟩, before, at_cursor⟩ := covered
  have one : (cursor : ℝ) / cursor = 1 := by
    rw [div_self]
    rw [scaleIs]
    positivity
  intro x ⟨nonneg, le_one⟩
  rcases le_one.lt_or_eq with below | top
  · exact before x nonneg (one ▸ below)
  · rw [top, ← one]
    exact at_cursor trivial

/-- An accepted cover proves `h > 0` on `[0, 1]`. -/
theorem check_leaves_spec (factor : Words) (degree : Usize) (leaves : Slice kernel.DyadicLeaf)
    (inside : degree.val < 33) :
    kernel.check_leaves factor degree leaves ⦃ r => r = .Ok () →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < factorValue factor degree.val x ⦄ := by
  unfold kernel.check_leaves
  simp only [core.slice.Slice.is_empty, bind_tc_ok]
  by_cases empty : leaves.length = 0
  · simp [empty]
  simp only [empty, decide_false, Bool.false_eq_true, if_false]
  by_cases many : Slice.len leaves > kernel.UNIT_SIGN_MAX_LEAVES
  · simp [many]
  rw [if_neg many]
  have nonempty : 0 < leaves.length := by omega
  unfold kernel.check_leaves_loop
  apply loop.spec_decr_nat
    (measure := fun state : kernel.Word × kernel.Word × Usize => leaves.length - state.2.2.val)
    (inv := fun state : kernel.Word × kernel.Word × Usize => state.2.2.val ≤ leaves.length ∧
      Covered factor degree.val (wval state.1) (wval state.2.1) (0 < state.2.2.val))
  · rintro ⟨cursor, cursorScale, i⟩ ⟨bounded, covered⟩
    dsimp only at bounded covered
    simp only [kernel.check_leaves_loop.body]
    by_cases running : i < Slice.len leaves
    · rw [if_pos running]
      have below : i.val < leaves.length := by
        have := (UScalar.lt_equiv i (Slice.len leaves)).1 running
        rwa [Slice.len_val] at this
      obtain ⟨leaf, readLeaf, _⟩ := spec_imp_exists (Slice.index_usize_spec leaves i below)
      simp only [readLeaf, bind_tc_ok]
      by_cases deep : leaf.depth > kernel.UNIT_SIGN_MAX_DEPTH
      · simp [deep]
      rw [if_neg deep]
      obtain ⟨o, powCall, powPost⟩ := spec_imp_exists (pow2_spec leaf.depth)
      rw [powCall, bind_tc_ok]
      cases o with
      | none => simp
      | some scale =>
      have scaleVal := powPost scale rfl
      have indexVal : wval (ofU64 leaf.index) = leaf.index.val := wval_ofU64 leaf.index
      simp only [word_from_u64_eq, word_lt_eq, bind_tc_ok]
      cases inRange : ltW (ofU64 leaf.index) scale with
      | false => simp
      | true =>
      simp only [↓reduceIte, word_mul_eq, word_add_eq, bind_tc_ok]
      cases leftCall : mulW (ofU64 leaf.index) cursorScale with
      | none => simp
      | some left =>
      cases rightCall : mulW cursor scale with
      | none => simp
      | some right =>
      cases gap : ltW right left with
      | true => simp [gap]
      | false =>
      simp only [gap, Bool.false_eq_true, ↓reduceIte]
      cases overlap : ltW left right with
      | true => simp
      | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨o, controlsCall, controlsPost⟩ := spec_imp_exists
        (leaf_controls_spec factor degree (ofU64 leaf.index) scale inside)
      rw [controlsCall, bind_tc_ok]
      cases o with
      | none => simp
      | some controls =>
      obtain ⟨o, badCall, badPost⟩ := spec_imp_exists
        (first_bad_control_spec controls degree inside)
      simp only [badCall, bind_tc_ok]
      cases o with
      | some k => simp
      | none =>
      cases nextCall : addW (ofU64 leaf.index) kernel.ONE with
      | none => simp
      | some next =>
      obtain ⟨nextI, nextICall, _⟩ := spec_imp_exists
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have nextIIs : nextI.val = i.val + 1 := by scalar_tac
      simp only [nextICall, bind_tc_ok, spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      obtain ⟨firstPos, lastPos, signs⟩ := badPost rfl
      have meets : (leaf.index.val : ℤ) * wval cursorScale =
          wval cursor * 2 ^ leaf.depth.val := by
        have equal : wval left = wval right := by
          have notGap := (ltW_iff (mul_canonical rightCall) (mul_canonical leftCall)).not.1
            (by rw [gap]; simp)
          have notOverlap := (ltW_iff (mul_canonical leftCall) (mul_canonical rightCall)).not.1
            (by rw [overlap]; simp)
          omega
        rw [mul_some leftCall, mul_some rightCall, indexVal, scaleVal] at equal
        exact equal
      have controlsIs : toPoly controls =
          leafPoly (coef factor) degree.val leaf.index.val (2 ^ leaf.depth.val) := by
        rw [controlsPost controls rfl, indexVal, scaleVal]
      have leafPos := leaf_cover factor degree.val leaf.index.val leaf.depth.val controls
        controlsIs firstPos lastPos signs
      have step := covered_step factor degree.val (wval cursor) (wval cursorScale) _ covered
        leaf.index.val leaf.depth.val meets leafPos
      rw [add_some nextCall, wval_ONE, indexVal, scaleVal]
      refine ⟨step.1, step.2.1, step.2.2.1, fun _ => step.2.2.2 trivial⟩
    · rw [if_neg running]
      have finished : i.val = leaves.length := by
        have := (UScalar.lt_equiv i (Slice.len leaves)).not.1 running
        rw [Slice.len_val] at this
        omega
      simp only [word_eq_eq, bind_tc_ok]
      cases short : eqW cursor cursorScale with
      | false => simp
      | true =>
      simp only [↓reduceIte, spec_ok]
      intro _
      have same : wval cursor = wval cursorScale := eq_of_eqW short
      rw [← same] at covered
      exact covered_end factor degree.val (wval cursor)
        ⟨covered.1, covered.2.1, covered.2.2.1, fun _ => covered.2.2.2 (by omega)⟩
  · refine ⟨by simp, by simp [wval_ZERO], ⟨0, by simp [wval_ONE]⟩, ?_, ?_⟩
    · intro x nonneg below
      simp [wval_ZERO, wval_ONE] at below
      linarith
    · intro started
      simp at started

end Navier.UnitSignCapture
