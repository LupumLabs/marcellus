import Navier.UnitSignCapture.Leaf
import Navier.UnitSignCapture.Capacity.Model.Primitives
import Navier.UnitSignCapture.Capacity.Bridge
import Navier.Semantics.UnitSign.Greedy

/-! Word-dependent link, the leaf loop and the cover loop (see `Model/Primitives.lean`).

`leaf_controls_result` (for `degree.val < 33`): `leaf_controls` returns `some r` iff
`LeafFits WordRange (coef factor) degree.val (wval index) (wval scale)`, and then `r` holds
`accCoef` after `degree.val` rounds below 33 in canonical words. `check_leaves_result` (for
`degree.val < 33`): `check_leaves` returns `Ok ()` iff `CoverAccepts factor degree.val leaves`,
and a `WidthCap` refusal names a leaf of depth at most 60, index below `2^depth`, on which
`LeafFits WordRange` fails. -/

namespace Navier.UnitSignCapture.Capacity

open Aeneas Aeneas.Std Result WP ControlFlow NavierUnitSignCapture Polynomial
  Navier.Semantics.UnitSign

set_option autoImplicit false

/-! The loop. -/

/-- `none ↦ ¬ LeafFits WordRange ...`; `some r ↦ LeafFits WordRange ...`, `r` holds `accCoef`
after `degree.val` rounds below 33 and its words are canonical. -/
abbrev LeafOutcome (factor : Words) (degree : Usize) (index scale : kernel.Word) :
    Option Words → Prop
  | none => ¬ LeafFits WordRange (coef factor) degree.val (wval index) (wval scale)
  | some r => LeafFits WordRange (coef factor) degree.val (wval index) (wval scale) ∧
      (∀ k < 33, coef r k = accCoef (coef factor) degree.val (wval index) (wval scale)
        degree.val k) ∧ Canon r

private theorem coef_single (x : kernel.Word) (k : ℕ) :
    coef ((Array.repeat 33#usize kernel.ZERO).set 0#usize x) k = if k = 0 then wval x else 0 := by
  rw [coef_set _ _ _ _ (by simp), coef_repeat]
  by_cases zero : k = 0
  · simp [zero]
  · simp [Ne.symm zero, zero]

/-- For `degree.val < 33`: `leaf_controls factor degree index scale` returns `some r` iff
`LeafFits WordRange (coef factor) degree.val (wval index) (wval scale)`, and then
`coef r k = accCoef (coef factor) degree.val (wval index) (wval scale) degree.val k` for `k < 33`
and `Canon r`. -/
theorem leaf_controls_result (factor : Words) (degree : Usize) (index scale : kernel.Word)
    (inside : degree.val < 33) (canon : Canon factor) :
    kernel.leaf_controls factor degree index scale
      ⦃ out => LeafOutcome factor degree index scale out ⦄ := by
  unfold kernel.leaf_controls
  simp only [word_add_eq, bind_tc_ok]
  cases nextCall : addW index kernel.ONE with
  | none =>
    simp only [spec_ok, LeafOutcome]
    intro fits
    exact add_none nextCall (by simpa [wval_ONE] using fits.1)
  | some next =>
  have nextVal : wval next = wval index + 1 := by rw [add_some nextCall, wval_ONE]
  have nextFits : WordRange (wval index + 1) := by simpa [wval_ONE] using add_fits nextCall
  obtain ⟨top, readTop, topVal⟩ := read_words factor degree inside
  have topCanonical : Canonical top := by
    rw [read_word factor degree inside] at readTop
    rw [← Result.ok.inj readTop]
    exact canon degree.val
  simp only [update_words _ 0#usize _ (by simp), readTop, bind_tc_ok]
  unfold kernel.leaf_controls_loop
  set n := degree.val with hn
  set h := coef factor with hh
  set a := wval index with ha
  set s := wval scale with hs
  apply loop.spec_decr_nat
    (measure := fun state : Words × Words × Usize => state.2.2.val)
    (inv := fun state : Words × Words × Usize => state.2.2.val ≤ n ∧
      (∀ k < 33, coef state.1 k = powerCoef s (n - state.2.2.val) k) ∧
      (∀ k < 33, coef state.2.1 k = accCoef h n a s (n - state.2.2.val) k) ∧
      (∀ m < n - state.2.2.val, StepFits WordRange (powerCoef s m) s s 0 (fun _ => 0) ∧
        StepFits WordRange (accCoef h n a s m) a (a + 1) (h (n - (m + 1)))
          (powerCoef s (m + 1))) ∧ Canon state.2.1)
  · rintro ⟨power, acc, j⟩ ⟨bounded, powerIs, accIs, rounds, accCanon⟩
    dsimp only at bounded powerIs accIs rounds accCanon
    simp only [kernel.leaf_controls_loop.body]
    by_cases running : j > 0#usize
    · rw [if_pos running]
      have positive : 0 < j.val := by scalar_tac
      obtain ⟨previous, previousCall, _⟩ := spec_imp_exists
        (Usize.sub_spec (x := j) (y := 1#usize) (by scalar_tac))
      have previousIs : previous.val + 1 = j.val := by scalar_tac
      simp only [previousCall, bind_tc_ok]
      set m := n - j.val with hm
      have mLt : m < n := by omega
      have zeroCoef : ∀ k < 33, coef (Array.repeat 33#usize kernel.ZERO) k =
          (fun _ => (0 : ℤ)) k := fun k _ => coef_repeat k
      obtain ⟨o, powerCall, powerPost⟩ := spec_imp_exists
        (step_result power scale scale kernel.ZERO (Array.repeat 33#usize kernel.ZERO))
      rw [powerCall, bind_tc_ok]
      have powerFits : StepFits WordRange (coef power) (wval scale) (wval scale)
          (wval kernel.ZERO) (coef (Array.repeat 33#usize kernel.ZERO)) ↔
          StepFits WordRange (powerCoef s m) s s 0 (fun _ => 0) := by
        rw [wval_ZERO]
        exact stepFits_congr WordRange s s 0 powerIs zeroCoef
      cases o with
      | none =>
        simp only [spec_ok, LeafOutcome]
        exact fun fits => powerPost (powerFits.2 (fits.2 m mLt).1)
      | some nextPower =>
      obtain ⟨powerOk, powerVal, _⟩ := powerPost
      have nextPowerIs : ∀ k < 33, coef nextPower k = powerCoef s (m + 1) k := by
        intro k inside'
        rw [powerVal k inside', wval_ZERO, powerCoef,
          stepCoef_congr s s 0 powerIs zeroCoef inside']
      have factorIndex : previous.val = n - (m + 1) := by omega
      obtain ⟨c, readC, cVal⟩ := read_words factor previous (by omega)
      simp only [readC, bind_tc_ok]
      obtain ⟨o, accCall, accPost⟩ := spec_imp_exists
        (step_result acc index next c nextPower)
      rw [accCall, bind_tc_ok]
      have accFits : StepFits WordRange (coef acc) (wval index) (wval next) (wval c)
          (coef nextPower) ↔
          StepFits WordRange (accCoef h n a s m) a (a + 1) (h (n - (m + 1)))
            (powerCoef s (m + 1)) := by
        rw [nextVal, cVal, factorIndex]
        exact stepFits_congr WordRange a (a + 1) _ accIs nextPowerIs
      cases o with
      | none =>
        simp only [spec_ok, LeafOutcome]
        exact fun fits => accPost (accFits.2 (fits.2 m mLt).2)
      | some nextAcc =>
      obtain ⟨accOk, accVal, nextCanon⟩ := accPost
      simp only [spec_ok]
      refine ⟨⟨by omega, ?_, ?_, ?_, nextCanon⟩, by omega⟩
      · rw [show n - previous.val = m + 1 by omega]
        exact nextPowerIs
      · rw [show n - previous.val = m + 1 by omega]
        intro k inside'
        rw [accVal k inside', nextVal, cVal, factorIndex, accCoef,
          stepCoef_congr a (a + 1) _ accIs nextPowerIs inside']
      · intro m' below
        rw [show n - previous.val = m + 1 by omega] at below
        by_cases last : m' = m
        · subst last
          exact ⟨powerFits.1 powerOk, accFits.1 accOk⟩
        · exact rounds m' (by omega)
    · rw [if_neg running]
      simp only [spec_ok, LeafOutcome]
      have finished : j.val = 0 := by scalar_tac
      rw [finished, Nat.sub_zero] at accIs rounds
      exact ⟨⟨nextFits, rounds⟩, accIs, accCanon⟩
  · refine ⟨le_rfl, ?_, ?_, ?_, canon_set canon_repeat 0#usize topCanonical (by simp)⟩
    · intro k _
      rw [coef_single, Nat.sub_self, powerCoef, wval_ONE]
    · intro k _
      rw [coef_single, Nat.sub_self, accCoef, topVal]
    · intro m below
      dsimp only at below
      omega

/-- For `degree.val < 33` and `LeafFits WordRange`: `leaf_controls` returns `some r` with `r`
holding `accCoef` below 33 and `toPoly r = leafPoly`. -/
theorem leaf_controls_some {factor : Words} {degree : Usize} {index scale : kernel.Word}
    (inside : degree.val < 33) (canon : Canon factor)
    (fits : LeafFits WordRange (coef factor) degree.val (wval index) (wval scale)) :
    ∃ r, kernel.leaf_controls factor degree index scale = ok (some r) ∧
      (∀ k < 33, coef r k = accCoef (coef factor) degree.val (wval index) (wval scale)
        degree.val k) ∧
      toPoly r = leafPoly (coef factor) degree.val (wval index) (wval scale) := by
  obtain ⟨o, call, post⟩ := spec_imp_exists
    (leaf_controls_result factor degree index scale inside canon)
  cases o with
  | none => exact absurd fits post
  | some r =>
    have spec := leaf_controls_spec factor degree index scale inside
    rw [call, spec_ok] at spec
    exact ⟨r, call, post.2.1, spec r rfl⟩

/-- For `degree.val < 33` without `LeafFits WordRange`: `leaf_controls` returns `none`. -/
theorem leaf_controls_none {factor : Words} {degree : Usize} {index scale : kernel.Word}
    (inside : degree.val < 33) (canon : Canon factor)
    (bad : ¬ LeafFits WordRange (coef factor) degree.val (wval index) (wval scale)) :
    kernel.leaf_controls factor degree index scale = ok none := by
  obtain ⟨o, call, post⟩ := spec_imp_exists
    (leaf_controls_result factor degree index scale inside canon)
  cases o with
  | none => exact call
  | some r => exact absurd post.1 bad

/-! The cover loop. -/

/-- The dyadic cell a kernel leaf denotes. -/
def toLeaf (l : kernel.DyadicLeaf) : Leaf := ⟨l.depth.val, l.index.val⟩

/-- `l.depth.val ≤ 60`, `LeafFits WordRange (coef factor) n l.index.val (2 ^ l.depth.val)` and
`ControlsPass (accCoef (coef factor) n l.index.val (2 ^ l.depth.val) n) n`. -/
def LeafAccepts (factor : Words) (n : ℕ) (l : kernel.DyadicLeaf) : Prop :=
  l.depth.val ≤ 60 ∧ LeafFits WordRange (coef factor) n l.index.val (2 ^ l.depth.val) ∧
    ControlsPass (accCoef (coef factor) n l.index.val (2 ^ l.depth.val) n) n

/-- `0 < leaves.length`, `leaves.length ≤ 4096`, `DyadicTiling (leaves.val.map toLeaf)` and
`LeafAccepts factor n l` for every leaf `l`. -/
def CoverAccepts (factor : Words) (n : ℕ) (leaves : Slice kernel.DyadicLeaf) : Prop :=
  0 < leaves.length ∧ leaves.length ≤ 4096 ∧ DyadicTiling (leaves.val.map toLeaf) ∧
    ∀ l ∈ leaves.val, LeafAccepts factor n l

private theorem max_leaves_val : kernel.UNIT_SIGN_MAX_LEAVES.val = 4096 := by
  unfold kernel.UNIT_SIGN_MAX_LEAVES
  rfl

private theorem max_depth_val : kernel.UNIT_SIGN_MAX_DEPTH.val = 60 := by
  unfold kernel.UNIT_SIGN_MAX_DEPTH
  rfl

private theorem cell_eq {i c : ℤ} {d e : ℕ} (hc : 0 < (2 : ℝ) ^ e) :
    i * 2 ^ e = c * 2 ^ d ↔ (i : ℝ) / 2 ^ d = (c : ℝ) / 2 ^ e := by
  rw [div_eq_div_iff (by positivity) hc.ne']
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

/-- A leaf of the slice, passing the depth and index checks, on which the leaf arithmetic
leaves the word range. -/
def WidthWitness (factor : Words) (n : ℕ) (leaves : Slice kernel.DyadicLeaf) : Prop :=
  ∃ l ∈ leaves.val, l.depth.val ≤ 60 ∧ l.index.val < 2 ^ l.depth.val ∧
    ¬ LeafFits WordRange (coef factor) n l.index.val (2 ^ l.depth.val)

/-- What `check_leaves` decides: `Ok ()` iff the cover accepts, and a `WidthCap` refusal only with
a `WidthWitness`. -/
def CheckOutcome (factor : Words) (n : ℕ) (leaves : Slice kernel.DyadicLeaf)
    (r : core.result.Result Unit kernel.UnitSignRefusal) : Prop :=
  (r = .Ok () ↔ CoverAccepts factor n leaves) ∧
    ∀ stage, r = .Err (.WidthCap stage) → WidthWitness factor n leaves

/-- For `degree.val < 33` and canonical factor words: `check_leaves factor degree leaves` returns
`Ok ()` iff `CoverAccepts factor degree.val leaves`, and `WidthCap` only with a
`WidthWitness`. -/
theorem check_leaves_result (factor : Words) (degree : Usize) (leaves : Slice kernel.DyadicLeaf)
    (inside : degree.val < 33) (canon : Canon factor) :
    kernel.check_leaves factor degree leaves ⦃ r => CheckOutcome factor degree.val leaves r ⦄ := by
  unfold kernel.check_leaves
  simp only [core.slice.Slice.is_empty, bind_tc_ok]
  by_cases empty : leaves.length = 0
  · simp [empty, CheckOutcome, CoverAccepts]
  simp only [empty, decide_false, Bool.false_eq_true, if_false]
  by_cases many : Slice.len leaves > kernel.UNIT_SIGN_MAX_LEAVES
  · have : 4096 < leaves.length := by
      have := (UScalar.lt_equiv kernel.UNIT_SIGN_MAX_LEAVES (Slice.len leaves)).1 many
      rwa [Slice.len_val, max_leaves_val] at this
    simp only [many, if_true, spec_ok, CheckOutcome, reduceCtorEq, false_iff, CoverAccepts]
    refine ⟨by omega, fun _ h => by cases h⟩
  rw [if_neg many]
  have count : 0 < leaves.length ∧ leaves.length ≤ 4096 := by
    have := (UScalar.lt_equiv kernel.UNIT_SIGN_MAX_LEAVES (Slice.len leaves)).not.1 many
    rw [Slice.len_val, max_leaves_val] at this
    omega
  set n := degree.val with hn
  set Good : Prop := DyadicTiling (leaves.val.map toLeaf) ∧ ∀ l ∈ leaves.val, LeafAccepts factor n l
  have goal : CoverAccepts factor n leaves ↔ Good := by
    unfold CoverAccepts
    exact ⟨fun h => h.2.2, fun h => ⟨count.1, count.2, h⟩⟩
  unfold CheckOutcome
  rw [goal]
  unfold kernel.check_leaves_loop
  apply loop.spec_decr_nat
    (measure := fun state : kernel.Word × kernel.Word × Usize => leaves.length - state.2.2.val)
    (inv := fun state : kernel.Word × kernel.Word × Usize => state.2.2.val ≤ leaves.length ∧
      (∃ e ≤ 60, wval state.2.1 = 2 ^ e) ∧ 0 ≤ wval state.1 ∧ wval state.1 ≤ wval state.2.1 ∧
      Canonical state.1 ∧ Canonical state.2.1 ∧
      (Good ↔ Contiguous ((wval state.1 : ℝ) / wval state.2.1)
          ((leaves.val.drop state.2.2.val).map toLeaf) 1 ∧
        ∀ l ∈ leaves.val.drop state.2.2.val, LeafAccepts factor n l))
  · rintro ⟨cursor, cursorScale, i⟩ ⟨bounded, ⟨e, eLe, scaleIs⟩, cursor0, cursorLe,
      cursorCanonical, scaleCanonical, good⟩
    dsimp only at bounded scaleIs cursor0 cursorLe cursorCanonical scaleCanonical good
    simp only [kernel.check_leaves_loop.body]
    have csPos : (0 : ℝ) < (wval cursorScale : ℝ) := by rw [scaleIs]; positivity
    by_cases running : i < Slice.len leaves
    · rw [if_pos running]
      have below : i.val < leaves.length := by
        have := (UScalar.lt_equiv i (Slice.len leaves)).1 running
        rwa [Slice.len_val] at this
      obtain ⟨leaf, readLeaf, leafIs⟩ := spec_imp_exists (Slice.index_usize_spec leaves i below)
      have member : leaf ∈ leaves.val := by
        rw [leafIs]
        exact List.getElem_mem _
      have dropIs : leaves.val.drop i.val = leaf :: leaves.val.drop (i.val + 1) := by
        rw [leafIs]
        exact List.drop_eq_getElem_cons below
      rw [dropIs] at good
      simp only [List.map_cons, Contiguous, List.forall_mem_cons] at good
      set x : ℝ := (wval cursor : ℝ) / wval cursorScale with hx
      have head : Good → (toLeaf leaf).low = x ∧ LeafAccepts factor n leaf ∧
          (toLeaf leaf).high ≤ 1 := by
        intro g
        obtain ⟨⟨low, rest⟩, acc, -⟩ := good.1 g
        exact ⟨low, acc, Greedy.contiguous_le rest⟩
      have notWidth : ∀ {r : kernel.UnitSignRefusal}, (∀ s, r ≠ .WidthCap s) →
          ∀ s, (core.result.Result.Err r : core.result.Result Unit kernel.UnitSignRefusal) =
            .Err (.WidthCap s) → WidthWitness factor n leaves := by
        intro r ne s h
        cases h
        exact absurd rfl (ne s)
      simp only [readLeaf, bind_tc_ok]
      by_cases deep : leaf.depth > kernel.UNIT_SIGN_MAX_DEPTH
      · simp only [deep, if_true, spec_ok, reduceCtorEq, false_iff]
        refine ⟨fun g => ?_, notWidth (fun j h => by cases h)⟩
        have := (head g).2.1.1
        have := (UScalar.lt_equiv kernel.UNIT_SIGN_MAX_DEPTH leaf.depth).1 deep
        rw [max_depth_val] at this
        omega
      rw [if_neg deep]
      have depthLe : leaf.depth.val ≤ 60 := by
        have := (UScalar.lt_equiv kernel.UNIT_SIGN_MAX_DEPTH leaf.depth).not.1 deep
        rw [max_depth_val] at this
        omega
      obtain ⟨o, powCall, powPost⟩ := spec_imp_exists (pow2_result leaf.depth)
      rw [powCall, bind_tc_ok]
      cases o with
      | none =>
        exfalso
        have : 2240 ≤ leaf.depth.val := powPost
        omega
      | some scale =>
      obtain ⟨-, scaleVal, scaleCanonical'⟩ := powPost
      have indexVal : wval (ofU64 leaf.index) = leaf.index.val := wval_ofU64 leaf.index
      have p60 : (2 : ℤ) ^ leaf.depth.val ≤ 2 ^ 60 := pow_le_pow_right₀ (by norm_num) depthLe
      have e60 : (2 : ℤ) ^ e ≤ 2 ^ 60 := pow_le_pow_right₀ (by norm_num) eLe
      simp only [word_from_u64_eq, word_lt_eq, bind_tc_ok]
      cases inRange : ltW (ofU64 leaf.index) scale with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, reduceCtorEq, false_iff]
        refine ⟨fun g => ?_, notWidth (fun j h => by cases h)⟩
        have high := (head g).2.2
        have big := (ltW_iff (canonical_ofU64 leaf.index) scaleCanonical').not.1
          (by rw [inRange]; simp)
        rw [indexVal, scaleVal] at big
        unfold toLeaf at high
        rw [Leaf.high_eq, div_le_one (by positivity)] at high
        have : ((leaf.index.val : ℤ) + 1 : ℤ) ≤ 2 ^ leaf.depth.val := by exact_mod_cast high
        omega
      | true =>
      have indexLt : (leaf.index.val : ℤ) < 2 ^ leaf.depth.val := by
        have := (ltW_iff (canonical_ofU64 leaf.index) scaleCanonical').mp inRange
        rw [indexVal, scaleVal] at this
        exact this
      simp only [↓reduceIte, word_mul_eq, word_add_eq, bind_tc_ok]
      cases leftCall : mulW (ofU64 leaf.index) cursorScale with
      | none =>
        exfalso
        apply mul_none leftCall
        rw [indexVal, scaleIs]
        refine wordRange_of_abs (e := 120) (by norm_num) ?_
        rw [abs_of_nonneg (mul_nonneg (Int.natCast_nonneg _) (pow_nonneg (by norm_num) _))]
        calc (leaf.index.val : ℤ) * 2 ^ e ≤ 2 ^ 60 * 2 ^ 60 := by gcongr; linarith
          _ = 2 ^ 120 := by norm_num
      | some left =>
      cases rightCall : mulW cursor scale with
      | none =>
        exfalso
        apply mul_none rightCall
        rw [scaleVal]
        refine wordRange_of_abs (e := 120) (by norm_num) ?_
        rw [abs_of_nonneg (mul_nonneg cursor0 (pow_nonneg (by norm_num) _))]
        calc wval cursor * 2 ^ leaf.depth.val ≤ 2 ^ 60 * 2 ^ 60 := by
              gcongr; linarith [scaleIs ▸ cursorLe]
          _ = 2 ^ 120 := by norm_num
      | some right =>
      have leftVal : wval left = leaf.index.val * wval cursorScale := by
        rw [mul_some leftCall, indexVal]
      have rightVal : wval right = wval cursor * 2 ^ leaf.depth.val := by
        rw [mul_some rightCall, scaleVal]
      have lowIff : wval left = wval right ↔ (toLeaf leaf).low = x := by
        rw [leftVal, rightVal, hx, scaleIs]
        unfold toLeaf Leaf.low
        simp only
        rw [scaleIs] at csPos
        have := @cell_eq (leaf.index.val : ℤ) (wval cursor) leaf.depth.val e (by positivity)
        push_cast at this ⊢
        exact this
      have leftCanonical := mul_canonical leftCall
      have rightCanonical := mul_canonical rightCall
      cases gap : ltW right left with
      | true =>
        simp only [gap, ↓reduceIte, spec_ok, reduceCtorEq, false_iff]
        refine ⟨fun g => ?_, notWidth (fun j h => by cases h)⟩
        have := lowIff.2 (head g).1
        have := (ltW_iff rightCanonical leftCanonical).mp gap
        omega
      | false =>
      simp only [gap, Bool.false_eq_true, ↓reduceIte]
      cases overlap : ltW left right with
      | true =>
        simp only [↓reduceIte, spec_ok, reduceCtorEq, false_iff]
        refine ⟨fun g => ?_, notWidth (fun j h => by cases h)⟩
        have := lowIff.2 (head g).1
        have := (ltW_iff leftCanonical rightCanonical).mp overlap
        omega
      | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have meets : (toLeaf leaf).low = x := by
        apply lowIff.1
        have := (ltW_iff rightCanonical leftCanonical).not.1 (by rw [gap]; simp)
        have := (ltW_iff leftCanonical rightCanonical).not.1 (by rw [overlap]; simp)
        omega
      obtain ⟨o, controlsCall, controlsPost⟩ := spec_imp_exists
        (leaf_controls_result factor degree (ofU64 leaf.index) scale inside canon)
      rw [controlsCall, bind_tc_ok]
      cases o with
      | none =>
        simp only [spec_ok, reduceCtorEq, false_iff]
        have bad : ¬ LeafFits WordRange (coef factor) n leaf.index.val (2 ^ leaf.depth.val) := by
          rw [← indexVal, ← scaleVal]
          exact controlsPost
        refine ⟨fun g => bad (head g).2.1.2.1, fun s _ => ⟨leaf, member, depthLe, ?_, bad⟩⟩
        exact_mod_cast indexLt
      | some controls =>
      obtain ⟨fits, controlsIs, controlsCanon⟩ := controlsPost
      rw [indexVal, scaleVal] at fits controlsIs
      obtain ⟨o, badCall, badPost⟩ := spec_imp_exists
        (first_bad_control_result controls degree inside controlsCanon)
      simp only [badCall, bind_tc_ok]
      have passIff : (0 < coef controls 0 ∧ 0 < coef controls degree.val ∧
          ∀ k < 33, 0 ≤ coef controls k) ↔
          ControlsPass (accCoef (coef factor) n leaf.index.val (2 ^ leaf.depth.val) n) n := by
        unfold ControlsPass
        rw [controlsIs 0 (by norm_num), controlsIs degree.val inside]
        constructor
        · rintro ⟨a, b, c⟩
          exact ⟨a, b, fun k hk => (controlsIs k hk) ▸ c k hk⟩
        · rintro ⟨a, b, c⟩
          exact ⟨a, b, fun k hk => (controlsIs k hk).symm ▸ c k hk⟩
      cases o with
      | some k =>
        simp only [spec_ok, reduceCtorEq, false_iff]
        refine ⟨fun g => ?_, notWidth (fun j h => by cases h)⟩
        have := (badPost.2 (passIff.2 (head g).2.1.2.2))
        exact absurd this (by simp)
      | none =>
      have pass := passIff.1 (badPost.1 rfl)
      cases nextCall : addW (ofU64 leaf.index) kernel.ONE with
      | none =>
        exfalso
        apply add_none nextCall
        rw [indexVal, wval_ONE]
        refine wordRange_of_abs (e := 61) (by norm_num) ?_
        have := Int.natCast_nonneg leaf.index.val
        rw [abs_of_nonneg (by omega)]
        linarith [show (2 : ℤ) ^ 60 ≤ 2 ^ 61 - 1 by norm_num]
      | some next =>
      obtain ⟨nextI, nextICall, _⟩ := spec_imp_exists
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have nextIIs : nextI.val = i.val + 1 := by scalar_tac
      simp only [nextICall, bind_tc_ok, spec_ok]
      have nextVal : wval next = leaf.index.val + 1 := by
        rw [add_some nextCall, wval_ONE, indexVal]
      have accepted : LeafAccepts factor n leaf := ⟨depthLe, fits, pass⟩
      refine ⟨⟨by omega, ⟨leaf.depth.val, depthLe, scaleVal⟩,
        by rw [nextVal]; have := Int.natCast_nonneg leaf.index.val; omega,
        by rw [nextVal, scaleVal]; linarith, add_canonical nextCall, scaleCanonical', ?_⟩,
        by omega⟩
      rw [nextIIs, good]
      have highIs : (toLeaf leaf).high = (wval next : ℝ) / wval scale := by
        unfold toLeaf
        rw [Leaf.high_eq, nextVal, scaleVal]
        push_cast
        rfl
      rw [← highIs]
      constructor
      · rintro ⟨⟨_, rest⟩, _, all⟩
        exact ⟨rest, all⟩
      · rintro ⟨rest, all⟩
        exact ⟨⟨meets, rest⟩, accepted, all⟩
    · rw [if_neg running]
      have finished : i.val = leaves.length := by
        have := (UScalar.lt_equiv i (Slice.len leaves)).not.1 running
        rw [Slice.len_val] at this
        omega
      rw [finished, List.drop_eq_nil_of_le (le_refl _)] at good
      simp only [List.map_nil, Contiguous, List.not_mem_nil, false_imp_iff, imp_true_iff,
        and_true] at good
      simp only [word_eq_eq, bind_tc_ok]
      cases short : eqW cursor cursorScale with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, reduceCtorEq, false_iff]
        refine ⟨fun g => ?_, fun j h => by cases h⟩
        have one := good.1 g
        rw [div_eq_one_iff_eq csPos.ne'] at one
        have : wval cursor = wval cursorScale := by exact_mod_cast one
        have := eqW_of_val cursorCanonical scaleCanonical this
        rw [short] at this
        cases this
      | true =>
        simp only [↓reduceIte, spec_ok, true_iff]
        refine ⟨?_, fun j h => by cases h⟩
        apply good.2
        rw [eq_of_eqW short, div_self csPos.ne']
  · refine ⟨by simp, ⟨0, by norm_num, by simp [wval_ONE]⟩, by simp [wval_ZERO],
      by simp [wval_ZERO, wval_ONE], canonical_ZERO, canonical_ONE, ?_⟩
    simp only [wval_ZERO, wval_ONE, Int.cast_zero, Int.cast_one, zero_div]
    rfl

end Navier.UnitSignCapture.Capacity
