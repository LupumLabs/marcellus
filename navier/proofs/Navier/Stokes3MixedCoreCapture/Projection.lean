import Navier.Stokes3MixedCoreCapture.Arithmetic

/-! Exact Gram numerator and rounded projection of the emitted near-row helper. -/

open Aeneas Aeneas.Std Result WP

namespace NavierStokes3MixedCoreCapture

open cartesian.stokes3.certificate.observation.row

set_option autoImplicit false

private def Fits (z : Int) : Prop := I128.min ≤ z ∧ z ≤ I128.max

private theorem add_returns (x y : I128) (fit : Fits (x.val + y.val)) :
    ∃ z, mixed_core.add x y = ok (.Ok z) ∧ z.val = x.val + y.val := by
  obtain ⟨z, call, value⟩ := spec_imp_exists (I128.add_spec (x := x) (y := y) fit.1 fit.2)
  refine ⟨z, ?_, value⟩
  rw [mixed_core.add, I128.checked_add, Aeneas.Std.core.num.checked_add_IScalar, call]
  rfl

private theorem mul_returns (x y : I128) (fit : Fits (x.val * y.val)) :
    ∃ z, mixed_core.mul x y = ok (.Ok z) ∧ z.val = x.val * y.val := by
  obtain ⟨z, call, value⟩ := spec_imp_exists (I128.mul_spec (x := x) (y := y) fit.1 fit.2)
  change IScalar.mul x y = ok z at call
  refine ⟨z, ?_, value⟩
  rw [mixed_core.mul, I128.checked_mul, Aeneas.Std.core.num.checked_mul_IScalar, call]
  rfl

private theorem checked_sub_returns (x y : I128) (fit : Fits (x.val - y.val)) :
    ∃ z, I128.checked_sub x y = some z ∧ z.val = x.val - y.val := by
  obtain ⟨z, call, value⟩ := spec_imp_exists (I128.sub_spec (x := x) (y := y) fit.1 fit.2)
  refine ⟨z, ?_, value⟩
  rw [I128.checked_sub, Aeneas.Std.core.num.checked_sub_IScalar, call]
  rfl

/-- Three-entry emitted array containing the integer coordinate wave. -/
abbrev WaveWords := Array I128 3#usize

private def wordAt (a : WaveWords) (i : Fin 3) : I128 :=
  a.val[i.val]'(by rw [a.length_eq]; exact i.isLt)

def waveCoordinate (a : WaveWords) (i : Fin 3) : Int := (wordAt a i).val

def waveDot (a b : WaveWords) : Int :=
  waveCoordinate a 0 * waveCoordinate b 0 + waveCoordinate a 1 * waveCoordinate b 1 +
    waveCoordinate a 2 * waveCoordinate b 2

private theorem read_word (a : WaveWords) (i : Usize) (j : Fin 3) (same : i.val = j.val) :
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

private theorem fits_of_small {z : Int} (small : |z| ≤ (2 : Int) ^ 100) : Fits z := by
  obtain ⟨lo, hi⟩ := abs_le.mp small
  unfold Fits
  norm_num [I128.min_eq, I128.max_eq] at lo hi ⊢
  omega

private theorem wave_product_bound {x y : Int} (hx : |x| ≤ 90) (hy : |y| ≤ 90) :
    |x * y| ≤ 8100 := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) (by decide)

private theorem wave_dot_bound (a b : WaveWords) (ha : ∀ i, |waveCoordinate a i| ≤ 90)
    (hb : ∀ i, |waveCoordinate b i| ≤ 90) : |waveDot a b| ≤ 24300 := by
  have h0 := wave_product_bound (ha 0) (hb 0)
  have h1 := wave_product_bound (ha 1) (hb 1)
  have h2 := wave_product_bound (ha 2) (hb 2)
  unfold waveDot
  calc
    _ ≤ |waveCoordinate a 0 * waveCoordinate b 0 + waveCoordinate a 1 * waveCoordinate b 1| +
          |waveCoordinate a 2 * waveCoordinate b 2| := abs_add_le _ _
    _ ≤ (|waveCoordinate a 0 * waveCoordinate b 0| + |waveCoordinate a 1 * waveCoordinate b 1|) +
          |waveCoordinate a 2 * waveCoordinate b 2| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by omega

private theorem dot_returns (a b : WaveWords) (ha : ∀ i, |waveCoordinate a i| ≤ 90)
    (hb : ∀ i, |waveCoordinate b i| ≤ 90) :
    ∃ out, mixed_core.dot a b = ok (.Ok out) ∧ out.val = waveDot a b := by
  have f (i : Fin 3) : Fits ((wordAt a i).val * (wordAt b i).val) :=
    fits_of_small ((wave_product_bound (ha i) (hb i)).trans (by decide))
  obtain ⟨p0, p0Call, p0Value⟩ := mul_returns (wordAt a 0) (wordAt b 0) (f 0)
  obtain ⟨p1, p1Call, p1Value⟩ := mul_returns (wordAt a 1) (wordAt b 1) (f 1)
  obtain ⟨p2, p2Call, p2Value⟩ := mul_returns (wordAt a 2) (wordAt b 2) (f 2)
  have first : Fits (p0.val + p1.val) := by
    rw [p0Value, p1Value]
    apply fits_of_small
    refine (abs_add_le _ _).trans ?_
    exact (add_le_add (wave_product_bound (ha 0) (hb 0))
      (wave_product_bound (ha 1) (hb 1))).trans (by decide)
  obtain ⟨prefixWord, partialCall, partialValue⟩ := add_returns p0 p1 first
  have last : Fits (prefixWord.val + p2.val) := by
    rw [partialValue, p0Value, p1Value, p2Value]
    exact fits_of_small ((wave_dot_bound a b ha hb).trans (by decide))
  obtain ⟨out, lastCall, lastValue⟩ := add_returns prefixWord p2 last
  refine ⟨out, ?_, ?_⟩
  · simp only [mixed_core.dot, read_word a 0#usize 0 rfl, read_word a 1#usize 1 rfl,
      read_word a 2#usize 2 rfl, read_word b 0#usize 0 rfl, read_word b 1#usize 1 rfl,
      read_word b 2#usize 2 rfl, bind_tc_ok, p0Call, p1Call, p2Call, partialCall, lastCall,
      Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch]
  · simp only [lastValue, partialValue, p0Value, p1Value, p2Value, waveDot, waveCoordinate]

private theorem gram_nonnegative (a b : WaveWords) :
    0 ≤ waveDot a a * waveDot b b - (waveDot a b) ^ 2 := by
  rw [show waveDot a a * waveDot b b - (waveDot a b) ^ 2 =
    (waveCoordinate a 0 * waveCoordinate b 1 - waveCoordinate a 1 * waveCoordinate b 0) ^ 2 +
    (waveCoordinate a 0 * waveCoordinate b 2 - waveCoordinate a 2 * waveCoordinate b 0) ^ 2 +
    (waveCoordinate a 1 * waveCoordinate b 2 - waveCoordinate a 2 * waveCoordinate b 1) ^ 2 by
    unfold waveDot
    ring]
  positivity

private theorem q16_constant : mixed_core.Q16 = ok 65536#i128 := by
  unfold mixed_core.Q16
  with_unfolding_all rfl

private theorem q16_squared_call :
    65536#i128 * 65536#i128 = ok 4294967296#i128 := by
  with_unfolding_all rfl

private theorem root_limit_call :
    (1#i128 <<< 126#i32) = ok 85070591730234615865843651857942052864#i128 := by
  with_unfolding_all rfl

/-- The emitted projected-Q16 helper returns the least nonnegative integer whose square clears
the exact scaled Gram numerator. The original admitted input waves and six core waves satisfy
the component cap. The stored input square is a caller identity. -/
theorem projected_q16_returns (input : mixed_core.Input) (source : WaveWords)
    (input_small : ∀ i, |waveCoordinate input.wave i| ≤ 90)
    (source_small : ∀ i, |waveCoordinate source i| ≤ 90)
    (square_exact : input.square.val = waveDot input.wave input.wave)
    (input_pos : 0 < input.square.val) :
    let gram := waveDot source source * input.square.val - (waveDot source input.wave) ^ 2
    ∃ out, mixed_core.projected_q16 input source = ok (.Ok out) ∧ 0 ≤ out.val ∧
      gram * (2 : Int) ^ 32 ≤ out.val ^ 2 * input.square.val ∧
      (0 < out.val → (out.val - 1) ^ 2 * input.square.val < gram * (2 : Int) ^ 32) := by
  dsimp only
  obtain ⟨sourceSq, sourceSqCall, sourceSqValue⟩ := dot_returns source source source_small source_small
  obtain ⟨pairing, pairingCall, pairingValue⟩ := dot_returns source input.wave source_small input_small
  have sourceSqLo : 0 ≤ sourceSq.val := by
    rw [sourceSqValue]
    unfold waveDot
    nlinarith [mul_self_nonneg (waveCoordinate source 0), mul_self_nonneg (waveCoordinate source 1),
      mul_self_nonneg (waveCoordinate source 2)]
  have sourceSqHi : sourceSq.val ≤ 24300 :=
    sourceSqValue ▸ le_trans (le_abs_self _) (wave_dot_bound source source source_small source_small)
  have inputHi : input.square.val ≤ 24300 := by
    rw [square_exact]
    exact (le_abs_self _).trans (wave_dot_bound input.wave input.wave input_small input_small)
  have baseCap : 0 ≤ sourceSq.val * input.square.val ∧ sourceSq.val * input.square.val ≤ 590490000 :=
    ⟨mul_nonneg sourceSqLo input_pos.le,
      mul_le_mul sourceSqHi inputHi input_pos.le (by decide : (0 : Int) ≤ 24300)⟩
  have pairingCap : |pairing.val| ≤ 24300 := pairingValue ▸
    wave_dot_bound source input.wave source_small input_small
  have pairCap : 0 ≤ pairing.val * pairing.val ∧ pairing.val * pairing.val ≤ 590490000 := by
    have upper := pow_le_pow_left₀ (abs_nonneg _) pairingCap 2
    rw [sq_abs, pow_two, show (24300 : Int) ^ 2 = 590490000 by decide] at upper
    exact ⟨mul_self_nonneg _, upper⟩
  obtain ⟨base, baseCall, baseValue⟩ :=
    mul_returns sourceSq input.square
      (fits_of_small (by rw [abs_of_nonneg baseCap.1]; exact baseCap.2.trans (by decide)))
  obtain ⟨pairSq, pairSqCall, pairSqValue⟩ :=
    mul_returns pairing pairing
      (fits_of_small (by rw [abs_of_nonneg pairCap.1]; exact pairCap.2.trans (by decide)))
  have gramValue : base.val - pairSq.val =
      waveDot source source * input.square.val - (waveDot source input.wave) ^ 2 := by
    rw [baseValue, pairSqValue, sourceSqValue, pairingValue, pow_two]
  have gramLo : 0 ≤ base.val - pairSq.val := by
    rw [gramValue, square_exact]
    exact gram_nonnegative source input.wave
  have gramHi : base.val - pairSq.val ≤ 590490000 := by
    rw [baseValue, pairSqValue]
    omega
  obtain ⟨gram, gramCall, gramWordValue⟩ :=
    checked_sub_returns base pairSq
      (fits_of_small (by rw [abs_of_nonneg gramLo]; exact gramHi.trans (by decide)))
  have gramWordLo : 0 ≤ gram.val := gramWordValue ▸ gramLo
  have gramWordHi : gram.val ≤ 590490000 := gramWordValue ▸ gramHi
  have nRoom : Fits (gram.val * (4294967296#i128).val) := by
    apply fits_of_small
    change |gram.val * 4294967296| ≤ (2 : Int) ^ 100
    rw [abs_of_nonneg (mul_nonneg gramWordLo (by decide))]
    omega
  obtain ⟨scaledGram, scaleCall, scaleValue⟩ := mul_returns gram 4294967296#i128 nRoom
  change scaledGram.val = gram.val * (2 : Int) ^ 32 at scaleValue
  have numeratorNonneg : 0 ≤ scaledGram.val := by rw [scaleValue]; positivity
  have sumRoom : scaledGram.val + input.square.val - 1 ≤ (2 : Int) ^ 62 := by
    rw [scaleValue]
    omega
  obtain ⟨lifted, liftCall, liftNonneg, liftValue, liftLower, liftUpper⟩ :=
    ratio_ceil_returns ⟨scaledGram, input.square⟩ numeratorNonneg input_pos
      (sumRoom.trans (by norm_num [I128.max_eq]))
  change lifted.val = (scaledGram.val + input.square.val - 1) / input.square.val at liftValue
  have quotientBound : lifted.val ≤ (2 : Int) ^ 62 := by
    rw [liftValue]
    exact (Int.ediv_le_self _ (by omega)).trans sumRoom
  have room : lifted.val < (2 : Int) ^ 126 := quotientBound.trans_lt (by decide)
  have takeRoot : ¬ (85070591730234615865843651857942052864#i128 : I128) ≤ lifted := by
    change ¬ (2 : Int) ^ 126 ≤ lifted.val
    omega
  obtain ⟨out, rootCall, outNonneg, rootUpper, rootLower, _⟩ := root_ceil_returns lifted liftNonneg room
  have numeratorValue : scaledGram.val =
      (waveDot source source * input.square.val - (waveDot source input.wave) ^ 2) * (2 : Int) ^ 32 := by
    rw [scaleValue, gramWordValue, gramValue]
  refine ⟨out, ?_, outNonneg, ?_, ?_⟩
  · simp only [mixed_core.projected_q16, sourceSqCall, pairingCall, baseCall, pairSqCall, gramCall,
      q16_constant, q16_squared_call, scaleCall, liftCall, root_limit_call, if_neg takeRoot, rootCall,
      bind_tc_ok, lift, core.option.Option.ok_or,
      Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch]
  · rw [← numeratorValue]
    exact liftUpper.trans (mul_le_mul_of_nonneg_right rootUpper input_pos.le)
  · intro positive
    rw [← numeratorValue]
    have prev : (out.val - 1) ^ 2 ≤ lifted.val - 1 := by have := rootLower positive; omega
    exact (mul_le_mul_of_nonneg_right prev input_pos.le).trans_lt liftLower

end NavierStokes3MixedCoreCapture

/-- info: 'NavierStokes3MixedCoreCapture.projected_q16_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedCoreCapture.projected_q16_returns
