import Navier.Stokes3MixedCoreCapture.FixtureOperands

/-! Emitted integer admission and stored wave norm on the fixed near lattice. -/

open Aeneas Aeneas.Std Result WP
open Navier.Stokes3Analytic Navier.Stokes3Analytic.Observation

namespace NavierStokes3MixedCoreCapture

open cartesian.stokes3.certificate.observation.row

set_option autoImplicit false

private def wordAt {α : Type} (a : Array α 3#usize) (i : Fin 3) : α :=
  a.val[i.val]'(by rw [a.length_eq]; exact i.isLt)

private theorem read_word {α : Type} (a : Array α 3#usize) (i : Usize) (j : Fin 3)
    (same : i.val = j.val) :
    Array.index_usize a i = ok (wordAt a j) := by
  have inside : i.val < a.length := by
    change i.val < a.val.length
    rw [a.length_eq, same]
    exact j.isLt
  obtain ⟨out, called, value⟩ := spec_imp_exists (Array.index_usize_spec a i inside)
  refine called.trans (congrArg ok ?_)
  unfold wordAt
  rw [value]
  congr

private theorem array_three {α : Type} (a : Array α 3#usize) :
    a.val = [wordAt a 0, wordAt a 1, wordAt a 2] := by
  apply List.ext_getElem
  · change a.val.length = 3
    exact a.length_eq
  · intro i h _
    have length : a.val.length = 3 := a.length_eq
    have hi : i < 3 := by omega
    interval_cases i <;> rfl

private theorem zero_test (a : ModeWords) (nonzero : modeOfWords a ≠ 0) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqI32 a (Array.repeat 3#usize 0#i32) =
      ok false := by
  have h : ¬ ((wordAt a 0).val = 0 ∧ (wordAt a 1).val = 0 ∧ (wordAt a 2).val = 0) := by
    rintro ⟨x, y, z⟩
    apply nonzero
    funext i
    fin_cases i
    · exact x
    · exact y
    · exact z
  unfold core.array.equality.PartialEqArray.eq
  have length : a.length = (Array.repeat 3#usize 0#i32).length := a.length_eq.trans
    (Array.length_eq (Array.repeat 3#usize 0#i32)).symm
  rw [if_pos length, array_three a]
  by_cases x : (wordAt a 0).val = 0 <;> by_cases y : (wordAt a 1).val = 0 <;>
    by_cases z : (wordAt a 2).val = 0 <;>
    simp [Array.repeat, List.allM, liftFun2, x, y, z] at h ⊢ <;> rfl

private def Fits (z : Int) : Prop := I128.min ≤ z ∧ z ≤ I128.max

private theorem wideMul (x y : I128) (fit : Fits (x.val * y.val)) :
    ∃ z, mixed_core.mul x y = ok (.Ok z) ∧ z.val = x.val * y.val := by
  obtain ⟨z, call, value⟩ := spec_imp_exists (I128.mul_spec (x := x) (y := y) fit.1 fit.2)
  change IScalar.mul x y = ok z at call
  refine ⟨z, ?_, value⟩
  rw [mixed_core.mul, I128.checked_mul, Aeneas.Std.core.num.checked_mul_IScalar, call]
  rfl

private theorem wideAdd (x y : I128) (fit : Fits (x.val + y.val)) :
    ∃ z, mixed_core.add x y = ok (.Ok z) ∧ z.val = x.val + y.val := by
  obtain ⟨z, call, value⟩ := spec_imp_exists (I128.add_spec (x := x) (y := y) fit.1 fit.2)
  refine ⟨z, ?_, value⟩
  rw [mixed_core.add, I128.checked_add, Aeneas.Std.core.num.checked_add_IScalar, call]
  rfl

/-- The exact same emitted dot covers shifted wave and core amplitude products. -/
private theorem dot_returns_of_fit (a b : WaveWords)
    (product : ∀ i, Fits (waveCoordinate a i * waveCoordinate b i))
    (intermediate : Fits (waveCoordinate a 0 * waveCoordinate b 0 +
      waveCoordinate a 1 * waveCoordinate b 1)) (final : Fits (waveDot a b)) :
    ∃ w, mixed_core.dot a b = ok (.Ok w) ∧ w.val = waveDot a b := by
  obtain ⟨p0, c0, v0⟩ := wideMul (wordAt a 0) (wordAt b 0) (product 0)
  obtain ⟨p1, c1, v1⟩ := wideMul (wordAt a 1) (wordAt b 1) (product 1)
  obtain ⟨p2, c2, v2⟩ := wideMul (wordAt a 2) (wordAt b 2) (product 2)
  have prefixFit : Fits (p0.val + p1.val) := by
    rw [v0, v1]
    exact intermediate
  obtain ⟨prefixWord, c3, v3⟩ := wideAdd p0 p1 prefixFit
  have finalFit : Fits (prefixWord.val + p2.val) := by
    rw [v3, v0, v1, v2]
    exact final
  obtain ⟨w, c4, v4⟩ := wideAdd prefixWord p2 finalFit
  refine ⟨w, ?_, ?_⟩
  · simp only [mixed_core.dot, read_word a 0#usize 0 rfl, read_word a 1#usize 1 rfl,
      read_word a 2#usize 2 rfl, read_word b 0#usize 0 rfl, read_word b 1#usize 1 rfl,
      read_word b 2#usize 2 rfl, bind_tc_ok, c0, c1, c2, c3, c4,
      Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch]
  · rw [v4, v3, v0, v1, v2]
    rfl

private theorem fits_of_abs {z : Int} (small : |z| ≤ (2 : Int) ^ 100) : Fits z := by
  obtain ⟨lo, hi⟩ := abs_le.mp small
  norm_num [Fits, I128.min_eq, I128.max_eq] at lo hi ⊢
  omega

/-- Source dot totality covers the original mode, its shifted output, and its core words. -/
theorem dot_returns_120 (a b : WaveWords) (ha : ∀ i, |waveCoordinate a i| ≤ 120)
    (hb : ∀ i, |waveCoordinate b i| ≤ 120) :
    ∃ w, mixed_core.dot a b = ok (.Ok w) ∧ w.val = waveDot a b := by
  have pp (i : Fin 3) : |waveCoordinate a i * waveCoordinate b i| ≤ 14400 := by
    rw [abs_mul]
    exact mul_le_mul (ha i) (hb i) (abs_nonneg _) (by decide)
  have pair : |waveCoordinate a 0 * waveCoordinate b 0 +
      waveCoordinate a 1 * waveCoordinate b 1| ≤ 28800 :=
    (abs_add_le _ _).trans (add_le_add (pp 0) (pp 1))
  refine dot_returns_of_fit a b (fun i => fits_of_abs ((pp i).trans (by decide)))
    (fits_of_abs (pair.trans (by decide))) (fits_of_abs ?_)
  exact (abs_add_le _ _).trans ((add_le_add pair (pp 2)).trans (by decide))

private theorem box_wave (a : ModeWords) (w : WaveWords)
    (box : InBox SharpNormal.fixtureBox (modeOfWords a))
    (value : ∀ i, waveCoordinate w i =
      EnergyBasis.wave EnergyBasis.fixtureScale (modeOfWords a) i) :
    ∀ i, |waveCoordinate w i| ≤ 90 := by
  intro i
  rw [value, EnergyBasis.wave, abs_mul]
  have h := box i
  fin_cases i
  · change 15 * |modeOfWords a 0| ≤ 90
    change |modeOfWords a 0| ≤ 6 at h
    omega
  · change 10 * |modeOfWords a 1| ≤ 90
    change |modeOfWords a 1| ≤ 9 at h
    omega
  · change 6 * |modeOfWords a 2| ≤ 90
    change |modeOfWords a 2| ≤ 15 at h
    omega

private theorem wave_square (a : ModeWords) (w : WaveWords)
    (value : ∀ i, waveCoordinate w i =
      EnergyBasis.wave EnergyBasis.fixtureScale (modeOfWords a) i) :
    waveDot w w = SharpNormal.fixtureWaveSq (modeOfWords a) := by
  simp [waveDot, value, EnergyBasis.wave, EnergyBasis.fixtureScale,
    SharpNormal.fixtureWaveSq, pow_two]

private theorem square_positive (a : ModeWords) (nonzero : modeOfWords a ≠ 0) :
    0 < SharpNormal.fixtureWaveSq (modeOfWords a) := by
  rw [SharpNormal.fixtureWaveSq_eq, EnergyBasis.normSq, EnergyBasis.dotZ]
  let w := EnergyBasis.wave EnergyBasis.fixtureScale (modeOfWords a)
  change 0 < ∑ i, w i * w i
  refine Finset.sum_pos' (fun i _ => mul_self_nonneg _) ?_
  have ne := EnergyBasis.wave_ne_zero EnergyBasis.fixture_scaled nonzero
  have existsNonzero : ∃ i, w i ≠ 0 := by
    by_contra! all
    exact ne (funext all)
  obtain ⟨i, hi⟩ := existsNonzero
  exact ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

private theorem cutoff_literal :
    mixed_core.CUTOFF_SQ = ok 900000000000000#i128 := by
  unfold mixed_core.CUTOFF_SQ mixed_core.CUTOFF mixed_core.PI_DENOMINATOR
  rfl

private theorem upper_literal :
    mixed_core.PI_UPPER * mixed_core.PI_UPPER = ok 98696505600#i128 := by
  unfold mixed_core.PI_UPPER
  rfl

private theorem cut_arithmetic (a : ModeWords) (q : I128)
    (box : InBox SharpNormal.fixtureBox (modeOfWords a))
    (sq : q.val = SharpNormal.fixtureWaveSq (modeOfWords a))
    (cut : SharpNormal.piUpper ^ 2 * SharpNormal.fixtureWaveSq (modeOfWords a) ≤ SharpNormal.cutoffSq) :
    ∃ upper, mixed_core.mul 98696505600#i128 q = ok (.Ok upper) ∧
      ¬ upper > 900000000000000#i128 := by
  have limits := SharpNormal.fixtureWaveSq_bound box
  have fits : Fits ((98696505600#i128).val * q.val) := by
    norm_num [Fits, I128.min_eq, I128.max_eq, sq]
    omega
  obtain ⟨value, call, meaning⟩ := wideMul 98696505600#i128 q fits
  refine ⟨value, call, ?_⟩
  change ¬ (900000000000000#i128 : I128) < value
  rw [IScalar.lt_equiv, meaning, sq]
  exact not_lt_of_ge cut

private theorem word_bounds (a : ModeWords) (box : InBox SharpNormal.fixtureBox (modeOfWords a)) :
    (-6 ≤ (wordAt a 0).val ∧ (wordAt a 0).val ≤ 6) ∧
    (-9 ≤ (wordAt a 1).val ∧ (wordAt a 1).val ≤ 9) ∧
    (-15 ≤ (wordAt a 2).val ∧ (wordAt a 2).val ≤ 15) :=
  ⟨abs_le.mp (box 0), abs_le.mp (box 1), abs_le.mp (box 2)⟩

private theorem before_lattice (a : ModeWords)
    (box : InBox SharpNormal.fixtureBox (modeOfWords a)) :
    ¬ wordAt a 0 < (-6)#i32 ∧ ¬ wordAt a 0 > 6#i32 ∧
    ¬ wordAt a 1 < (-9)#i32 ∧ ¬ wordAt a 1 > 9#i32 ∧
    ¬ wordAt a 2 < (-15)#i32 ∧ ¬ wordAt a 2 > 15#i32 := by
  have ⟨hx, hy, hz⟩ := word_bounds a box
  simp only [IScalar.lt_equiv]
  exact ⟨not_lt_of_ge hx.1, not_lt_of_ge hx.2, not_lt_of_ge hy.1, not_lt_of_ge hy.2,
    not_lt_of_ge hz.1, not_lt_of_ge hz.2⟩


private def Fits32 (n : Int) : Prop := I32.min ≤ n ∧ n ≤ I32.max

private theorem neg32 (x : I32) (fit : I32.min < x.val) :
    ∃ z, -. x = ok z ∧ z.val = -x.val := by
  have same : IScalar.min .I32 = I32.min := by simp [I32.min_eq]
  exact spec_imp_exists (HNeg.hNeg.step x (same.symm ▸ ne_of_gt fit))

private theorem add32 (x y : I32) (fit : Fits32 (x.val + y.val)) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val :=
  spec_imp_exists (I32.add_spec fit.1 fit.2)

private theorem mul32 (x y : I32) (fit : Fits32 (x.val * y.val)) :
    ∃ z, x * y = ok z ∧ z.val = x.val * y.val :=
  spec_imp_exists (I32.mul_spec fit.1 fit.2)

private theorem sub32 (x y : I32) (fit : Fits32 (x.val - y.val)) :
    ∃ z, x - y = ok z ∧ z.val = x.val - y.val :=
  spec_imp_exists (I32.sub_spec fit.1 fit.2)

private theorem rem7 (x : I32) (modulo : x.val % 7 = 0) :
    x % (7#i32 : I32) = ok 0#i32 := by
  obtain ⟨z, call, value⟩ := spec_imp_exists (I32.rem_spec x (y := 7#i32) (by decide))
  have tmod : Int.tmod x.val 7 = 0 :=
    Int.tmod_eq_zero_of_dvd (Int.dvd_of_emod_eq_zero modulo)
  have zero : z = 0#i32 := IScalar.eq_of_val_eq (value.trans tmod)
  exact zero ▸ call

/-- Actual screen success for every nonzero physical near input on the original lattice.
The squared input wave and the branch that admits it use the original signed words. -/
theorem screen_returns_of_near (a : ModeWords)
    (member : modeOfWords a ∈ SharpNormal.candidateInputs) :
    ∃ input, mixed_core.screen a = ok (.Ok (some input)) ∧
      input.mode = a ∧
      (∀ i, waveCoordinate input.wave i =
        EnergyBasis.wave EnergyBasis.fixtureScale (modeOfWords a) i) ∧
      input.square.val = waveDot input.wave input.wave ∧
      input.square.val = SharpNormal.fixtureWaveSq (modeOfWords a) ∧
      0 < input.square.val ∧ (∀ i, |waveCoordinate input.wave i| ≤ 90) := by
  rw [SharpNormal.candidateInputs_eq_replay, List.mem_filter, SharpNormal.mem_coordinateBox,
    SharpNormal.acceptsInput, decide_eq_true_eq] at member
  obtain ⟨box, nonzero, lattice, cut⟩ := member
  obtain ⟨bx0, bx1, by0, by1, bz0, bz1⟩ := before_lattice a box
  obtain ⟨hx, hy, hz⟩ := word_bounds a box
  change ((-(wordAt a 0).val + 5 * (wordAt a 1).val + 3 * (wordAt a 2).val) % 7 = 0) ∧
      ((2 * (wordAt a 0).val - 3 * (wordAt a 1).val + (wordAt a 2).val) % 7 = 0) ∧
      ((3 * (wordAt a 0).val - (wordAt a 1).val - 2 * (wordAt a 2).val) % 7 = 0) at lattice
  obtain ⟨m0, m1, m2⟩ := lattice
  have c2 : (2#i32 : I32).val = 2 := rfl
  have c3 : (3#i32 : I32).val = 3 := rfl
  have c5 : (5#i32 : I32).val = 5 := rfl
  obtain ⟨nx, nxCall, nxVal⟩ := neg32 (wordAt a 0) (by norm_num [I32.min_eq]; omega)
  obtain ⟨py, pyCall, pyVal⟩ := mul32 5#i32 (wordAt a 1) (by
    simp only [Fits32, c5, I32.min_eq, I32.max_eq]; omega)
  obtain ⟨t0, t0Call, t0Val⟩ := add32 nx py (by
    simp only [Fits32, nxVal, pyVal, c5, I32.min_eq, I32.max_eq]; omega)
  obtain ⟨pz, pzCall, pzVal⟩ := mul32 3#i32 (wordAt a 2) (by
    simp only [Fits32, c3, I32.min_eq, I32.max_eq]; omega)
  obtain ⟨s0, s0Call, s0Val⟩ := add32 t0 pz (by
    simp only [Fits32, t0Val, nxVal, pyVal, pzVal, c5, c3, I32.min_eq, I32.max_eq]; omega)
  have r0 := rem7 s0 (by simp only [s0Val, t0Val, nxVal, pyVal, pzVal, c5, c3, m0])
  obtain ⟨px, pxCall, pxVal⟩ := mul32 2#i32 (wordAt a 0) (by
    simp only [Fits32, c2, I32.min_eq, I32.max_eq]; omega)
  obtain ⟨qy, qyCall, qyVal⟩ := mul32 3#i32 (wordAt a 1) (by
    simp only [Fits32, c3, I32.min_eq, I32.max_eq]; omega)
  obtain ⟨t1, t1Call, t1Val⟩ := sub32 px qy (by
    simp only [Fits32, pxVal, qyVal, c2, c3, I32.min_eq, I32.max_eq]; omega)
  obtain ⟨s1, s1Call, s1Val⟩ := add32 t1 (wordAt a 2) (by
    simp only [Fits32, t1Val, pxVal, qyVal, c2, c3, I32.min_eq, I32.max_eq]; omega)
  have r1 := rem7 s1 (by simp only [s1Val, t1Val, pxVal, qyVal, c2, c3, m1])
  obtain ⟨rx, rxCall, rxVal⟩ := mul32 3#i32 (wordAt a 0) (by
    simp only [Fits32, c3, I32.min_eq, I32.max_eq]; omega)
  obtain ⟨t2, t2Call, t2Val⟩ := sub32 rx (wordAt a 1) (by
    simp only [Fits32, rxVal, c3, I32.min_eq, I32.max_eq]; omega)
  obtain ⟨rz, rzCall, rzVal⟩ := mul32 2#i32 (wordAt a 2) (by
    simp only [Fits32, c2, I32.min_eq, I32.max_eq]; omega)
  obtain ⟨s2, s2Call, s2Val⟩ := sub32 t2 rz (by
    simp only [Fits32, t2Val, rxVal, rzVal, c2, c3, I32.min_eq, I32.max_eq]; omega)
  have r2 := rem7 s2 (by simp only [s2Val, t2Val, rxVal, rzVal, c2, c3, m2])
  obtain ⟨w, wCall, wVal⟩ := wave_returns a
  have waveBound := box_wave a w box wVal
  have small (i : Fin 3) : |waveCoordinate w i| ≤ 120 := (waveBound i).trans (by decide)
  obtain ⟨sq, sqCall, sqValue⟩ := dot_returns_120 w w small small
  have square : sq.val = SharpNormal.fixtureWaveSq (modeOfWords a) :=
    sqValue.trans (wave_square a w wVal)
  obtain ⟨upper, upperCall, upperAdmit⟩ := cut_arithmetic a sq box square cut
  refine ⟨⟨a, w, sq⟩, ?_, rfl, wVal, sqValue, square, square ▸ square_positive a nonzero,
    waveBound⟩
  have widths (i : Fin 3) :
      wordAt mixed_core.HALF_WIDTHS i = (![6#i32, 9#i32, 15#i32] : Fin 3 → I32) i := by
    unfold mixed_core.HALF_WIDTHS
    fin_cases i <;> rfl
  have neg6 : -. (6#i32 : I32) = ok (-6)#i32 := rfl
  have neg9 : -. (9#i32 : I32) = ok (-9)#i32 := rfl
  have neg15 : -. (15#i32 : I32) = ok (-15)#i32 := rfl
  have widths0 : wordAt mixed_core.HALF_WIDTHS 0 = 6#i32 := widths 0
  have widths1 : wordAt mixed_core.HALF_WIDTHS 1 = 9#i32 := widths 1
  have widths2 : wordAt mixed_core.HALF_WIDTHS 2 = 15#i32 := widths 2
  unfold mixed_core.screen
  simp only [read_word a 0#usize 0 rfl, read_word a 1#usize 1 rfl,
    read_word a 2#usize 2 rfl, read_word mixed_core.HALF_WIDTHS 0#usize 0 rfl,
    read_word mixed_core.HALF_WIDTHS 1#usize 1 rfl, read_word mixed_core.HALF_WIDTHS 2#usize 2 rfl,
    bind_tc_ok, widths0, widths1, widths2, neg6, neg9, neg15,
    if_neg bx0, if_neg bx1, if_neg by0, if_neg by1, if_neg bz0, if_neg bz1,
    zero_test a nonzero, Bool.false_eq_true, if_false, nxCall, pyCall, t0Call, pzCall, s0Call, r0]
  have boolZero : ((0#i32 : I32) != 0#i32) = false := rfl
  simp only [boolZero, Bool.false_eq_true, if_false, bind_tc_ok, pxCall, qyCall, t1Call, s1Call, r1,
    rxCall, t2Call, rzCall, s2Call, r2, wCall, sqCall,
    Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch,
    upper_literal, upperCall, cutoff_literal, if_neg upperAdmit]

end NavierStokes3MixedCoreCapture

/-- info: 'NavierStokes3MixedCoreCapture.screen_returns_of_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedCoreCapture.screen_returns_of_near

namespace NavierStokes3MixedCoreCapture

open cartesian.stokes3.certificate.observation.row

private theorem zero_mode_test (a : ModeWords) (zero : modeOfWords a = 0) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqI32 a (Array.repeat 3#usize 0#i32) =
      ok true := by
  have wordZero (i : Fin 3) : wordAt a i = 0#i32 :=
    IScalar.eq_of_val_eq (congrFun zero i)
  have same : a = Array.repeat 3#usize 0#i32 := by
    apply Subtype.ext
    rw [array_three a, wordZero 0, wordZero 1, wordZero 2]
    rfl
  rw [same]
  with_unfolding_all rfl

private theorem rem7_test (x : I32) :
    ∃ r, x % (7#i32 : I32) = ok r ∧ ((r != 0#i32) = false ↔ x.val % 7 = 0) := by
  obtain ⟨r, call, value⟩ := spec_imp_exists (I32.rem_spec x (y := 7#i32) (by decide))
  refine ⟨r, call, ?_⟩
  rw [bne_eq_false_iff_eq]
  change r.val = Int.tmod x.val 7 at value
  constructor
  · intro zero
    have exactZero : Int.tmod x.val 7 = 0 := by rw [← value, zero]; rfl
    exact Int.emod_eq_zero_of_dvd (Int.dvd_of_tmod_eq_zero exactZero)
  · intro zero
    apply IScalar.eq_of_val_eq
    exact value.trans (Int.tmod_eq_zero_of_dvd (Int.dvd_of_emod_eq_zero zero))

private theorem lower_literal :
    mixed_core.PI_LOWER * mixed_core.PI_LOWER = ok 98695877281#i128 := by
  unfold mixed_core.PI_LOWER
  rfl

/-- Each excluded coordinate in the fixed box takes an actual successful miss.
The signed remainder tests and both directed cutoff products use the emitted words. -/
private theorem screen_none_of_not_candidate (a : ModeWords)
    (box : InBox SharpNormal.fixtureBox (modeOfWords a))
    (omitted : modeOfWords a ∉ SharpNormal.candidateInputs) :
    mixed_core.screen a = ok (.Ok none) := by
  rw [SharpNormal.candidateInputs_eq_replay, List.mem_filter, SharpNormal.mem_coordinateBox,
    SharpNormal.acceptsInput, decide_eq_true_eq] at omitted
  obtain ⟨bx0, bx1, by0, by1, bz0, bz1⟩ := before_lattice a box
  have widths (i : Fin 3) :
      wordAt mixed_core.HALF_WIDTHS i = (![6#i32, 9#i32, 15#i32] : Fin 3 → I32) i := by
    unfold mixed_core.HALF_WIDTHS
    fin_cases i <;> rfl
  have widths0 : wordAt mixed_core.HALF_WIDTHS 0 = 6#i32 := widths 0
  have widths1 : wordAt mixed_core.HALF_WIDTHS 1 = 9#i32 := widths 1
  have widths2 : wordAt mixed_core.HALF_WIDTHS 2 = 15#i32 := widths 2
  have neg6 : -. (6#i32 : I32) = ok (-6)#i32 := rfl
  have neg9 : -. (9#i32 : I32) = ok (-9)#i32 := rfl
  have neg15 : -. (15#i32 : I32) = ok (-15)#i32 := rfl
  unfold mixed_core.screen
  simp only [read_word a 0#usize 0 rfl, read_word a 1#usize 1 rfl,
    read_word a 2#usize 2 rfl, read_word mixed_core.HALF_WIDTHS 0#usize 0 rfl,
    read_word mixed_core.HALF_WIDTHS 1#usize 1 rfl, read_word mixed_core.HALF_WIDTHS 2#usize 2 rfl,
    bind_tc_ok, widths0, widths1, widths2, neg6, neg9, neg15,
    if_neg bx0, if_neg bx1, if_neg by0, if_neg by1, if_neg bz0, if_neg bz1]
  by_cases atOrigin : modeOfWords a = 0
  · rw [zero_mode_test a atOrigin, bind_tc_ok]
    rfl
  simp only [zero_test a atOrigin, bind_tc_ok, Bool.false_eq_true, if_false]
  obtain ⟨hx, hy, hz⟩ := word_bounds a box
  have c2 : (2#i32 : I32).val = 2 := rfl
  have c3 : (3#i32 : I32).val = 3 := rfl
  have c5 : (5#i32 : I32).val = 5 := rfl
  obtain ⟨nx, nxCall, nxVal⟩ := neg32 (wordAt a 0) (by norm_num [I32.min_eq]; omega)
  obtain ⟨py, pyCall, pyVal⟩ := mul32 5#i32 (wordAt a 1) (by
    simp only [Fits32, c5, I32.min_eq, I32.max_eq]; omega)
  obtain ⟨t0, t0Call, t0Val⟩ := add32 nx py (by
    simp only [Fits32, nxVal, pyVal, c5, I32.min_eq, I32.max_eq]; omega)
  obtain ⟨pz, pzCall, pzVal⟩ := mul32 3#i32 (wordAt a 2) (by
    simp only [Fits32, c3, I32.min_eq, I32.max_eq]; omega)
  obtain ⟨s0, s0Call, s0Val⟩ := add32 t0 pz (by
    simp only [Fits32, t0Val, nxVal, pyVal, pzVal, c5, c3, I32.min_eq, I32.max_eq]; omega)
  obtain ⟨r0, r0Call, r0Zero⟩ := rem7_test s0
  simp only [nxCall, pyCall, t0Call, pzCall, s0Call, r0Call, bind_tc_ok]
  by_cases bad0 : (r0 != 0#i32) = true
  · rw [if_pos bad0]
  rw [if_neg bad0]
  obtain ⟨px, pxCall, pxVal⟩ := mul32 2#i32 (wordAt a 0) (by
    simp only [Fits32, c2, I32.min_eq, I32.max_eq]; omega)
  obtain ⟨qy, qyCall, qyVal⟩ := mul32 3#i32 (wordAt a 1) (by
    simp only [Fits32, c3, I32.min_eq, I32.max_eq]; omega)
  obtain ⟨t1, t1Call, t1Val⟩ := sub32 px qy (by
    simp only [Fits32, pxVal, qyVal, c2, c3, I32.min_eq, I32.max_eq]; omega)
  obtain ⟨s1, s1Call, s1Val⟩ := add32 t1 (wordAt a 2) (by
    simp only [Fits32, t1Val, pxVal, qyVal, c2, c3, I32.min_eq, I32.max_eq]; omega)
  obtain ⟨r1, r1Call, r1Zero⟩ := rem7_test s1
  simp only [pxCall, qyCall, t1Call, s1Call, r1Call, bind_tc_ok]
  by_cases bad1 : (r1 != 0#i32) = true
  · rw [if_pos bad1]
  rw [if_neg bad1]
  obtain ⟨rx, rxCall, rxVal⟩ := mul32 3#i32 (wordAt a 0) (by
    simp only [Fits32, c3, I32.min_eq, I32.max_eq]; omega)
  obtain ⟨t2, t2Call, t2Val⟩ := sub32 rx (wordAt a 1) (by
    simp only [Fits32, rxVal, c3, I32.min_eq, I32.max_eq]; omega)
  obtain ⟨rz, rzCall, rzVal⟩ := mul32 2#i32 (wordAt a 2) (by
    simp only [Fits32, c2, I32.min_eq, I32.max_eq]; omega)
  obtain ⟨s2, s2Call, s2Val⟩ := sub32 t2 rz (by
    simp only [Fits32, t2Val, rxVal, rzVal, c2, c3, I32.min_eq, I32.max_eq]; omega)
  obtain ⟨r2, r2Call, r2Zero⟩ := rem7_test s2
  simp only [rxCall, t2Call, rzCall, s2Call, r2Call, bind_tc_ok]
  by_cases bad2 : (r2 != 0#i32) = true
  · rw [if_pos bad2]
  rw [if_neg bad2]
  have congruences : SharpNormal.adjTest (modeOfWords a) := by
    change ((-(wordAt a 0).val + 5 * (wordAt a 1).val + 3 * (wordAt a 2).val) % 7 = 0) ∧
      ((2 * (wordAt a 0).val - 3 * (wordAt a 1).val + (wordAt a 2).val) % 7 = 0) ∧
      ((3 * (wordAt a 0).val - (wordAt a 1).val - 2 * (wordAt a 2).val) % 7 = 0)
    constructor
    · simpa only [s0Val, t0Val, nxVal, pyVal, pzVal, c5, c3]
        using r0Zero.mp (Bool.eq_false_iff.mpr bad0)
    constructor
    · simpa only [s1Val, t1Val, pxVal, qyVal, c2, c3]
        using r1Zero.mp (Bool.eq_false_iff.mpr bad1)
    · simpa only [s2Val, t2Val, rxVal, rzVal, c2, c3]
        using r2Zero.mp (Bool.eq_false_iff.mpr bad2)
  have pastUpper :
      SharpNormal.cutoffSq < SharpNormal.piUpper ^ 2 * SharpNormal.fixtureWaveSq (modeOfWords a) :=
    lt_of_not_ge (fun cut => omitted ⟨box, atOrigin, congruences, cut⟩)
  have cuts := SharpNormal.word_cuts_agree (SharpNormal.fixtureWaveSq (modeOfWords a))
  have pastLower :
      SharpNormal.cutoffSq < SharpNormal.piLower ^ 2 * SharpNormal.fixtureWaveSq (modeOfWords a) :=
    lt_of_not_ge (fun cut => (not_le_of_gt pastUpper) (cuts.1.mpr (cuts.2.mp cut)))
  obtain ⟨w, wCall, wVal⟩ := wave_returns a
  have waveBound := box_wave a w box wVal
  have small (i : Fin 3) : |waveCoordinate w i| ≤ 120 := (waveBound i).trans (by decide)
  obtain ⟨sq, sqCall, sqValue⟩ := dot_returns_120 w w small small
  have square : sq.val = SharpNormal.fixtureWaveSq (modeOfWords a) :=
    sqValue.trans (wave_square a w wVal)
  have limits := SharpNormal.fixtureWaveSq_bound box
  obtain ⟨upper, upperCall, upperValue⟩ := wideMul 98696505600#i128 sq (by
    norm_num [Fits, I128.min_eq, I128.max_eq, square]; omega)
  obtain ⟨lower, lowerCall, lowerValue⟩ := wideMul 98695877281#i128 sq (by
    norm_num [Fits, I128.min_eq, I128.max_eq, square]; omega)
  have rejectUpper : upper > 900000000000000#i128 := by
    change 900000000000000 < upper.val
    rw [upperValue, square]
    exact pastUpper
  have rejectLower : lower > 900000000000000#i128 := by
    change 900000000000000 < lower.val
    rw [lowerValue, square]
    exact pastLower
  simp only [wCall, sqCall, bind_tc_ok, Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch,
    upper_literal, upperCall, cutoff_literal, if_pos rejectUpper, lower_literal, lowerCall,
    if_pos rejectLower]

/-- A successful emitted screen miss classifies precisely the excluded inputs within
the fixed box. The earlier outside-box refusal stays outside this contract. -/
theorem screen_none_iff_in_box (a : ModeWords)
    (box : InBox SharpNormal.fixtureBox (modeOfWords a)) :
    mixed_core.screen a = ok (.Ok none) ↔ modeOfWords a ∉ SharpNormal.candidateInputs := by
  constructor
  · intro absent present
    obtain ⟨input, accepted, _⟩ := screen_returns_of_near a present
    rw [absent] at accepted
    cases accepted
  · exact screen_none_of_not_candidate a box

/-- The price checker preserves the emitted screen miss, with no priced terms. -/
theorem mixed_core_q40_none_of_not_candidate (a : ModeWords)
    (box : InBox SharpNormal.fixtureBox (modeOfWords a))
    (omitted : modeOfWords a ∉ SharpNormal.candidateInputs) :
    mixed_core.mixed_core_q40 a = ok (.Ok none) := by
  simp only [mixed_core.mixed_core_q40, screen_none_of_not_candidate a box omitted, bind_tc_ok,
    Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch]

end NavierStokes3MixedCoreCapture

/-- info: 'NavierStokes3MixedCoreCapture.screen_none_iff_in_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedCoreCapture.screen_none_iff_in_box

/-- info: 'NavierStokes3MixedCoreCapture.mixed_core_q40_none_of_not_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedCoreCapture.mixed_core_q40_none_of_not_candidate
