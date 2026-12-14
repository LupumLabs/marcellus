import Navier.Stokes3MixedCoreCapture.TermOperands
import Navier.Stokes3MixedCoreCapture.ProjectionWords

/-! Exact source result and physical price for one signed fixed-fixture mixed term. -/

open Aeneas Aeneas.Std Result WP
open Navier.Stokes3Analytic Navier.Stokes3Analytic.Observation

namespace NavierStokes3MixedCoreCapture

open cartesian.stokes3.certificate.observation.row
open Navier.MixedCorePriceWords (Vec termWord projectedWord sincWords ceilDiv)

set_option autoImplicit false

/-- The exact coordinates of a physical mode in the integer price expression. -/
def modeVector (l : Mode) : Vec := (l 0, l 1, l 2)

private theorem waveVector_of_mode (w : WaveWords) (l : Mode)
    (meaning : ∀ i, waveCoordinate w i = EnergyBasis.wave EnergyBasis.fixtureScale l i) :
    waveVector w = Navier.MixedCorePriceWords.wave (modeVector l) := by
  simp only [waveVector, modeVector, meaning, EnergyBasis.wave, Navier.MixedCorePriceWords.wave]
  rfl

private def wordAt {α : Type} (a : Array α 3#usize) (i : Fin 3) : α :=
  a.val[i.val]'(by rw [a.length_eq]; exact i.isLt)

private theorem read_word {α : Type} (a : Array α 3#usize) (k : Usize) (i : Fin 3)
    (same : k.val = i.val) :
    Array.index_usize a k = ok (wordAt a i) := by
  have inside : k.val < a.length := by
    change k.val < a.val.length
    rw [a.length_eq, same]
    exact i.isLt
  obtain ⟨out, called, value⟩ := spec_imp_exists (Array.index_usize_spec a k inside)
  refine called.trans (congrArg ok ?_)
  unfold wordAt
  rw [value]
  congr

private theorem coordinate_add (a b : ModeWords) (i : Fin 3)
    (large : |modeOfWords a i| ≤ 15) (small : |modeOfWords b i| ≤ 2) :
    ∃ out, wordAt a i + wordAt b i = ok out ∧ out.val = modeOfWords a i + modeOfWords b i := by
  change |(wordAt a i).val| ≤ 15 at large
  change |(wordAt b i).val| ≤ 2 at small
  have left := abs_le.mp large
  have right := abs_le.mp small
  exact spec_imp_exists (I32.add_spec
    (by norm_num [I32.min_eq]; omega) (by norm_num [I32.max_eq]; omega))

/-- One of the six exact signed coefficient records of the original reference. -/
def IsCore (c : mixed_core.Core) : Prop :=
  ∃ i : Fin 3, c = coreAt i ∨ mixed_core.Core.reflected (coreAt i) = ok c

private theorem core_small (c : mixed_core.Core) (hc : IsCore c) :
    (∀ i, |modeOfWords c.mode i| ≤ 2) ∧
    (∀ i, |EnergyBasis.wave EnergyBasis.fixtureScale (modeOfWords c.mode) i| ≤ 30) ∧
    (∀ i, |waveCoordinate c.amplitude i| ≤ 60) := by
  obtain ⟨j, h | h⟩ := hc
  · subst c
    refine ⟨?_, ?_, ?_⟩ <;> intro i
    · rw [core_mode]
      fin_cases j <;> fin_cases i <;> decide
    · rw [EnergyBasis.wave, core_mode]
      fin_cases j <;> fin_cases i <;> decide
    · unfold coreAt mixed_core.CORE
      fin_cases j <;> fin_cases i <;> with_unfolding_all decide
  · obtain ⟨reflected, call, mode, amplitude⟩ := core_reflected_returns j
    rw [h, ok.injEq] at call
    subst reflected
    refine ⟨?_, ?_, ?_⟩ <;> intro i
    · rw [mode, Pi.neg_apply, abs_neg]
      fin_cases j <;> fin_cases i <;> decide
    · rw [mode, EnergyBasis.wave_neg, Pi.neg_apply, abs_neg, EnergyBasis.wave]
      fin_cases j <;> fin_cases i <;> decide
    · rw [amplitude]
      unfold coreAt mixed_core.CORE
      fin_cases j <;> fin_cases i <;> with_unfolding_all decide

private theorem core_dot (c : mixed_core.Core) (hc : IsCore c) (s : ModeWords) (w : WaveWords)
    (call : mixed_core.wave s = ok w) :
    ‖Bilinear.dot Lattice.fixtureLengths (modeOfWords s)
      (Reference.PrimarySeeds.velocity (modeOfWords c.mode))‖ =
      (Real.pi / 15) * |(waveDot w c.amplitude : ℝ)| / 400 := by
  obtain ⟨j, eq | reflected⟩ := hc
  · subst c
    exact positive_amplitude_dot j s w call
  · exact reflected_amplitude_dot j s w call c reflected

private theorem dot_cap (a b : WaveWords) (A B : ℤ) (A0 : 0 ≤ A)
    (ha : ∀ i, |waveCoordinate a i| ≤ A)
    (hb : ∀ i, |waveCoordinate b i| ≤ B) :
    |waveDot a b| ≤ 3 * A * B := by
  have hc (i : Fin 3) : |waveCoordinate a i * waveCoordinate b i| ≤ A * B := by
    rw [abs_mul]
    exact mul_le_mul (ha i) (hb i) (abs_nonneg _) A0
  unfold waveDot
  calc
    _ ≤ |waveCoordinate a 0 * waveCoordinate b 0 + waveCoordinate a 1 * waveCoordinate b 1| +
        |waveCoordinate a 2 * waveCoordinate b 2| := abs_add_le _ _
    _ ≤ (|waveCoordinate a 0 * waveCoordinate b 0| + |waveCoordinate a 1 * waveCoordinate b 1|) +
        |waveCoordinate a 2 * waveCoordinate b 2| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by
      have twice := add_le_add (hc 0) (hc 1)
      have all := add_le_add twice (hc 2)
      nlinarith only [all]

private theorem word_projection_cap (input : mixed_core.Input) (source : WaveWords)
    (inputSmall : ∀ i, |waveCoordinate input.wave i| ≤ 90)
    (sourceSmall : ∀ i, |waveCoordinate source i| ≤ 30)
    (square : input.square.val = waveDot input.wave input.wave) (pos : 0 < input.square.val)
    (p : I128) (call : mixed_core.projected_q16 input source = ok (.Ok p)) :
    p.val ≤ 4194304 := by
  obtain ⟨q, exactCall, _, _, least⟩ :=
    projected_q16_returns input source inputSmall (fun i => (sourceSmall i).trans (by decide)) square pos
  rw [call, ok.injEq, core.result.Result.Ok.injEq] at exactCall
  subst q
  by_contra! beyond
  have squaredSource : waveDot source source ≤ 2700 :=
    (le_abs_self _).trans (dot_cap source source 30 30 (by norm_num) sourceSmall sourceSmall)
  have grammar : waveDot source source * input.square.val - (waveDot source input.wave) ^ 2 ≤
      2700 * input.square.val := by
    have h := mul_le_mul_of_nonneg_right squaredSource pos.le
    linarith only [h, sq_nonneg (waveDot source input.wave)]
  have p2 : (4194304 : Int) ^ 2 ≤ (p.val - 1) ^ 2 :=
    pow_le_pow_left₀ (by decide) (by omega) 2
  have left := mul_le_mul_of_nonneg_right p2 pos.le
  have right := mul_le_mul_of_nonneg_right grammar (show (0 : Int) ≤ 2 ^ 32 by decide)
  have clash := left.trans_lt ((least (by omega)).trans_le right)
  norm_num at clash
  nlinarith only [clash, pos]

private def WordCap (a : I128) (n : ℤ) : Prop := 0 ≤ a.val ∧ a.val ≤ n

private theorem mul_cap {i j : ℤ} (a b : I128) (ai : WordCap a i) (bj : WordCap b j)
    (fits : i * j ≤ I128.max) :
    ∃ r, mixed_core.mul a b = ok (.Ok r) ∧ WordCap r (i * j) ∧ r.val = a.val * b.val := by
  have lo := mul_nonneg ai.1 bj.1
  have hi := mul_le_mul ai.2 bj.2 bj.1 (ai.1.trans ai.2)
  have min := (by norm_num [I128.min_eq] : I128.min ≤ 0).trans lo
  obtain ⟨r, call, value⟩ := spec_imp_exists (I128.mul_spec (x := a) (y := b) min (hi.trans fits))
  change IScalar.mul a b = ok r at call
  refine ⟨r, ?_, ⟨value ▸ lo, value ▸ hi⟩, value⟩
  rw [mixed_core.mul, I128.checked_mul, Aeneas.Std.core.num.checked_mul_IScalar, call]
  rfl

/-- If the emitted ratio branch selected no contribution, the original emitted term returns zero. -/
theorem term_q40_of_zero_output (input : mixed_core.Input) (c : mixed_core.Core)
    (skip : mixed_core.term_ratio input c = ok (.Ok none)) :
    mixed_core.term_q40 input c = ok (.Ok 0#i128) := by
  simp only [mixed_core.term_q40, skip, bind_tc_ok,
    Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch]

private theorem term_q40_of_ratio (input : mixed_core.Input) (c : mixed_core.Core)
    (r : mixed_core.Ratio) (built : mixed_core.term_ratio input c = ok (.Ok (some r)))
    (num : 0 ≤ r.numerator.val) (den : 0 < r.denominator.val)
    (fit : r.numerator.val + r.denominator.val - 1 ≤ I128.max) :
    ∃ q, mixed_core.term_q40 input c = ok (.Ok q) ∧ ratioReal r ≤ (q.val : ℝ) ∧
      q.val = ceilDiv r.numerator.val r.denominator.val := by
  obtain ⟨q, ceiling, _, exactValue, _, bound⟩ := ratio_ceil_returns r num den fit
  refine ⟨q, ?_, ?_, exactValue⟩
  · simp only [mixed_core.term_q40, built, bind_tc_ok,
      Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch, ceiling]
  · unfold ratioReal
    rw [div_le_iff₀ (by exact_mod_cast den)]
    exact_mod_cast bound


private theorem checked_abs_small (a : I128) (small : |a.val| ≤ 21600) :
    ∃ z, core.num.I128.checked_abs a = ok (some z) ∧ z.val = |a.val| := by
  unfold core.num.I128.checked_abs
  rw [show Int.ofNat a.val.natAbs = |a.val| from Int.natCast_natAbs _]
  have nonneg := abs_nonneg a.val
  generalize h : |a.val| = magnitude at small nonneg ⊢
  have spec := IScalar.tryMkOpt_eq .I128 magnitude
  have fit : IScalar.inBounds .I128 magnitude := by
    simp [IScalar.inBounds, IScalarTy.numBits]
    omega
  cases call : IScalar.tryMkOpt .I128 magnitude with
  | some z => rw [call] at spec; exact ⟨z, rfl, spec.1⟩
  | none => rw [call] at spec; exact (spec fit).elim

private theorem shifted_wave_small (a : ModeWords) (c : mixed_core.Core) (s : ModeWords)
    (box : InBox SharpNormal.fixtureBox (modeOfWords a))
    (core : ∀ i, |modeOfWords c.mode i| ≤ 2)
    (sum : modeOfWords s = modeOfWords a + modeOfWords c.mode)
    (w : WaveWords)
    (wave : ∀ i, waveCoordinate w i = EnergyBasis.wave EnergyBasis.fixtureScale (modeOfWords s) i) :
    (∀ i, |modeOfWords s i| ≤ 17) ∧ (∀ i, |waveCoordinate w i| ≤ 120) := by
  have h (i : Fin 3) : |modeOfWords s i| ≤ (SharpNormal.fixtureBox i : ℤ) + 2 := by
    rw [sum, Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add (box i) (core i))
  constructor
  · intro i
    exact (h i).trans (by fin_cases i <;> decide)
  · intro i
    rw [wave, EnergyBasis.wave, abs_mul]
    have b := h i
    fin_cases i
    · change 15 * |modeOfWords s 0| ≤ 120
      change |modeOfWords s 0| ≤ 6 + 2 at b
      omega
    · change 10 * |modeOfWords s 1| ≤ 120
      change |modeOfWords s 1| ≤ 9 + 2 at b
      omega
    · change 6 * |modeOfWords s 2| ≤ 120
      change |modeOfWords s 2| ≤ 15 + 2 at b
      omega

private theorem output_square (s : ModeWords) (w : WaveWords) (q : I128)
    (wave : ∀ i, waveCoordinate w i = EnergyBasis.wave EnergyBasis.fixtureScale (modeOfWords s) i)
    (value : q.val = waveDot w w) :
    q.val = EnergyBasis.normSq (EnergyBasis.wave EnergyBasis.fixtureScale (modeOfWords s)) := by
  simp only [value, waveDot, wave, EnergyBasis.normSq, EnergyBasis.dotZ, Fin.sum_univ_three]

private theorem square_zero_iff (s : ModeWords) (w : WaveWords) (q : I128)
    (wave : ∀ i, waveCoordinate w i = EnergyBasis.wave EnergyBasis.fixtureScale (modeOfWords s) i)
    (value : q.val = waveDot w w) :
    q = 0#i128 ↔ modeOfWords s = 0 := by
  have sq := output_square s w q wave value
  let v := EnergyBasis.wave EnergyBasis.fixtureScale (modeOfWords s)
  change q.val = EnergyBasis.normSq v at sq
  constructor
  · intro zero
    rw [zero] at sq
    by_contra! nonzero
    have vne := EnergyBasis.wave_ne_zero EnergyBasis.fixture_scaled nonzero
    have existsNZ : ∃ i, v i ≠ 0 := by
      by_contra! all
      exact vne (funext all)
    obtain ⟨i, hi⟩ := existsNZ
    have positive : 0 < EnergyBasis.normSq v :=
      Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩
    rw [← sq] at positive
    exact (by decide : ¬ 0 < (0#i128 : I128).val) positive
  · intro zero
    apply IScalar.eq_of_val_eq
    rw [output_square s w q wave value, zero]
    simp [EnergyBasis.normSq, EnergyBasis.dotZ, EnergyBasis.wave]

/-- Emitted Q40 terms return zero on the zero-output path. On every other output
the checked nonnegative numerator and positive denominator assembly and exact ceiling bound the directed
mixed price, with the same input wave and the selected signed physical seed. -/
private theorem term_q40_fixture_with_word (a : ModeWords) (near : modeOfWords a ∈ SharpNormal.candidateInputs)
    (c : mixed_core.Core) (isCore : IsCore c) :
    ∃ input charge, mixed_core.screen a = ok (.Ok (some input)) ∧
      mixed_core.term_q40 input c = ok (.Ok charge) ∧
      0 ≤ charge.val ∧
      charge.val = termWord (modeVector (modeOfWords a)) (modeVector (modeOfWords c.mode))
        (waveVector c.amplitude) ∧
      let j := modeOfWords a
      let m := modeOfWords c.mode
      let out := j + m
      (out = 0 → charge.val = 0) ∧
      (out ≠ 0 →
        ∃ p : I128, 0 ≤ p.val ∧
          ‖Bilinear.leray Lattice.fixtureLengths j (Bilinear.kappaC Lattice.fixtureLengths m)‖
            ≤ (Real.pi / 15) * ((p.val : ℝ) / 65536) ∧
          ‖Bilinear.dot Lattice.fixtureLengths out (Reference.PrimarySeeds.velocity m)‖ =
            (Real.pi / 15) * (|(EnergyBasis.dotZ (EnergyBasis.wave EnergyBasis.fixtureScale out)
              (waveCoordinate c.amplitude) : ℝ)| / 400) ∧
          (48 / 25 : ℝ) *
            (SharpNormal.sincUpper
              (((SharpNormal.piLower : ℝ) / (SharpNormal.piScale : ℝ)) * |(out 1 : ℝ)| * (4 / 15)) *
             SharpNormal.sincUpper
              (((SharpNormal.piLower : ℝ) / (SharpNormal.piScale : ℝ)) * |(out 2 : ℝ)| * (6 / 25))) *
            (|(EnergyBasis.dotZ (EnergyBasis.wave EnergyBasis.fixtureScale out)
              (waveCoordinate c.amplitude) : ℝ)| / 400) * ((p.val : ℝ) / 65536) /
            (EnergyBasis.normSq (EnergyBasis.wave EnergyBasis.fixtureScale out) : ℝ)
          ≤ (charge.val : ℝ) / 2 ^ 40) := by
  obtain ⟨input, called, mode, inputWave, square, _, inputPos, inputSmall⟩ :=
    screen_returns_of_near a near
  have nonzero := (SharpNormal.mem_candidateInputs.mp near).2.1
  have box : InBox SharpNormal.fixtureBox (modeOfWords a) := by
    rw [← SharpNormal.mem_coordinateBox]
    exact (List.mem_filter.mp near).1
  obtain ⟨smallCore, coreWave, coreAmplitude⟩ := core_small c isCore
  have inputMode (i : Fin 3) : |modeOfWords a i| ≤ 15 :=
    (box i).trans (by fin_cases i <;> decide)
  obtain ⟨x, xCall, xVal⟩ := coordinate_add a c.mode 0 (inputMode 0) (smallCore 0)
  obtain ⟨y, yCall, yVal⟩ := coordinate_add a c.mode 1 (inputMode 1) (smallCore 1)
  obtain ⟨z, zCall, zVal⟩ := coordinate_add a c.mode 2 (inputMode 2) (smallCore 2)
  let out : ModeWords := Array.make 3#usize [x, y, z]
  have outMode : modeOfWords out = modeOfWords a + modeOfWords c.mode := by
    funext i
    fin_cases i
    · exact xVal
    · exact yVal
    · exact zVal
  obtain ⟨outWave, outCall, outVal⟩ := wave_returns out
  obtain ⟨outSmall, outWaveSmall⟩ := shifted_wave_small a c out box smallCore outMode outWave outVal
  obtain ⟨q, qCall, qVal⟩ := dot_returns_120 outWave outWave outWaveSmall outWaveSmall
  let shifted := Navier.MixedCorePriceWords.add (modeVector (modeOfWords a)) (modeVector (modeOfWords c.mode))
  let output := Navier.MixedCorePriceWords.wave shifted
  have outWords : modeVector (modeOfWords out) = shifted := congrArg modeVector outMode
  have outWaveWords : waveVector outWave = output :=
    (waveVector_of_mode _ _ outVal).trans (congrArg Navier.MixedCorePriceWords.wave outWords)
  have qWord : q.val = Navier.MixedCorePriceWords.dot output output := by
    rw [← outWaveWords, dot_waveVector]
    exact qVal
  have qZero := square_zero_iff out outWave q outVal qVal
  have xCall' : wordAt input.mode 0 + wordAt c.mode 0 = ok x := mode.symm ▸ xCall
  have yCall' : wordAt input.mode 1 + wordAt c.mode 1 = ok y := mode.symm ▸ yCall
  have zCall' : wordAt input.mode 2 + wordAt c.mode 2 = ok z := mode.symm ▸ zCall
  by_cases zero : q = 0#i128
  · have skip : mixed_core.term_ratio input c = ok (.Ok none) := by
      simp only [mixed_core.term_ratio, read_word input.mode 0#usize 0 rfl,
        read_word input.mode 1#usize 1 rfl, read_word input.mode 2#usize 2 rfl,
        read_word c.mode 0#usize 0 rfl, read_word c.mode 1#usize 1 rfl, read_word c.mode 2#usize 2 rfl,
        bind_tc_ok, xCall', yCall', zCall', ← show out = Array.make 3#usize [x, y, z] from rfl,
        outCall, qCall, Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch, if_pos zero]
    have qWordZero : Navier.MixedCorePriceWords.dot output output = 0 := by
      rw [← qWord, zero]
      rfl
    have termZero :
        termWord (modeVector (modeOfWords a)) (modeVector (modeOfWords c.mode)) (waveVector c.amplitude) = 0 :=
      if_pos qWordZero
    refine ⟨input, 0#i128, called, term_q40_of_zero_output input c skip, by decide,
      termZero.symm, fun _ => rfl, ?_⟩
    intro excluded
    exact (excluded (outMode ▸ qZero.mp zero)).elim
  have outNZ : modeOfWords out ≠ 0 := fun h => zero (qZero.mpr h)
  have qNN : 0 ≤ q.val := by
    rw [qVal]
    unfold waveDot
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  have qPos : 0 < q.val := lt_of_le_of_ne qNN (fun h => zero (IScalar.eq_of_val_eq h.symm))
  have qCap : WordCap q 43200 := by
    refine ⟨qNN, ?_⟩
    rw [qVal]
    exact (le_abs_self _).trans (dot_cap outWave outWave 120 120 (by norm_num) outWaveSmall outWaveSmall)
  obtain ⟨cWave, cCall, cVal⟩ := wave_returns c.mode
  have cSmall (i : Fin 3) : |waveCoordinate cWave i| ≤ 30 := cVal i ▸ coreWave i
  obtain ⟨p, pCall, p0, projection⟩ := projected_q16_physical_le input cWave (modeOfWords c.mode)
    (fun i => mode.symm ▸ inputWave i) cVal inputSmall
    (fun i => (cSmall i).trans (by decide)) square inputPos (mode.symm ▸ nonzero)
  have pCap : WordCap p 4194304 :=
    ⟨p0, word_projection_cap input cWave inputSmall cSmall square inputPos p pCall⟩
  obtain ⟨ys, ysCall, ysPos, ysNum, ysDenPos, ysDen, ysPhys, ysWord⟩ :=
    sinc_upper_returns_words y 4#i128 15#i128 (outSmall 1) (by decide) (by decide)
  obtain ⟨zs, zsCall, zsPos, zsNum, zsDenPos, zsDen, zsPhys, zsWord⟩ :=
    sinc_upper_returns_words z 6#i128 25#i128 (outSmall 2) (by decide) (by decide)
  obtain ⟨pairing, paired, pairingValue⟩ := dot_returns_120 outWave c.amplitude outWaveSmall
    (fun i => (coreAmplitude i).trans (by decide))
  have pairingSmall : |pairing.val| ≤ 21600 := by
    rw [pairingValue]
    exact dot_cap outWave c.amplitude 120 60 (by norm_num) outWaveSmall coreAmplitude
  obtain ⟨magnitude, absCall, absValue⟩ := checked_abs_small pairing pairingSmall
  have magCap : WordCap magnitude 21600 :=
    ⟨absValue ▸ abs_nonneg _, absValue ▸ pairingSmall⟩
  obtain ⟨p0, p0Call, p0Cap, p0Val⟩ := mul_cap 48#i128 ys.numerator
    (show WordCap 48#i128 48 by unfold WordCap; decide) (show WordCap ys.numerator 2500000 from ⟨ysPos.le, ysNum⟩)
    (by norm_num [I128.max_eq])
  obtain ⟨p1, p1Call, p1Cap, p1Val⟩ := mul_cap p0 zs.numerator
    p0Cap (show WordCap zs.numerator 2500000 from ⟨zsPos.le, zsNum⟩) (by norm_num [I128.max_eq])
  obtain ⟨p2, p2Call, p2Cap, p2Val⟩ := mul_cap p1 magnitude p1Cap magCap (by norm_num [I128.max_eq])
  obtain ⟨p3, p3Call, p3Cap, p3Val⟩ := mul_cap p 1099511627776#i128
    pCap (show WordCap 1099511627776#i128 1099511627776 by unfold WordCap; decide) (by norm_num [I128.max_eq])
  obtain ⟨num, numCall, numCap, numVal⟩ := mul_cap p2 p3 p2Cap p3Cap (by norm_num [I128.max_eq])
  obtain ⟨d0, d0Call, d0Cap, d0Val⟩ := mul_cap 25#i128 ys.denominator
    (show WordCap 25#i128 25 by unfold WordCap; decide)
    (show WordCap ys.denominator 32044218 from ⟨ysDenPos.le, ysDen⟩) (by norm_num [I128.max_eq])
  obtain ⟨d1, d1Call, d1Cap, d1Val⟩ := mul_cap d0 zs.denominator
    d0Cap (show WordCap zs.denominator 32044218 from ⟨zsDenPos.le, zsDen⟩) (by norm_num [I128.max_eq])
  obtain ⟨d2, d2Call, d2Cap, d2Val⟩ := mul_cap d1 400#i128
    d1Cap (show WordCap 400#i128 400 by unfold WordCap; decide) (by norm_num [I128.max_eq])
  obtain ⟨d3, d3Call, d3Cap, d3Val⟩ := mul_cap q 65536#i128
    qCap (show WordCap 65536#i128 65536 by unfold WordCap; decide) (by norm_num [I128.max_eq])
  obtain ⟨den, denCall, denCap, denVal⟩ := mul_cap d2 d3 d2Cap d3Cap (by norm_num [I128.max_eq])
  have cap : num.val + den.val - 1 ≤ I128.max := by
    have a := numCap.2
    have b := denCap.2
    norm_num [I128.max_eq] at a b ⊢
    omega
  have denPos : 0 < den.val := by
    rw [denVal, d2Val, d1Val, d0Val, d3Val]
    have h0 : 0 < (25#i128 : I128).val := by decide
    have h1 : 0 < (400#i128 : I128).val := by decide
    have h2 : 0 < (65536#i128 : I128).val := by decide
    positivity
  have denBuilt : mixed_core.term_ratio input c = ok (.Ok (some ⟨num, den⟩)) := by
    have q40 : mixed_core.Q40 = ok 1099511627776#i128 := by unfold mixed_core.Q40; with_unfolding_all rfl
    have q16 : mixed_core.Q16 = ok 65536#i128 := by unfold mixed_core.Q16; with_unfolding_all rfl
    have ry : Array.index_usize out 1#usize = ok y := (read_word out 1#usize 1 rfl).trans rfl
    have rz : Array.index_usize out 2#usize = ok z := (read_word out 2#usize 2 rfl).trans rfl
    simp only [mixed_core.term_ratio, read_word input.mode 0#usize 0 rfl,
      read_word input.mode 1#usize 1 rfl, read_word input.mode 2#usize 2 rfl,
      read_word c.mode 0#usize 0 rfl, read_word c.mode 1#usize 1 rfl, read_word c.mode 2#usize 2 rfl,
      bind_tc_ok, xCall', yCall', zCall', ← show out = Array.make 3#usize [x, y, z] from rfl,
      outCall, qCall, Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch, if_neg zero,
      cCall, pCall, ry, rz, ysCall, zsCall, paired, absCall]
    have absBranch : core.option.Option.ok_or (some magnitude)
        mixed_core.Refusal.Arithmetic = ok (.Ok magnitude) := rfl
    simp only [absBranch, bind_tc_ok,
      p0Call, p1Call, p2Call, q40, p3Call, numCall, d0Call, d1Call, d2Call, q16, d3Call, denCall]
  obtain ⟨charge, priced, bound, chargeDiv⟩ :=
    term_q40_of_ratio input c ⟨num, den⟩ denBuilt numCap.1 denPos cap
  have termValue : charge.val = termWord (modeVector (modeOfWords a))
      (modeVector (modeOfWords c.mode)) (waveVector c.amplitude) := by
    have qWordNonzero : Navier.MixedCorePriceWords.dot output output ≠ 0 := qWord ▸ qPos.ne'
    have yValue : y.val = shifted.2.1 := congrArg (fun w => w.2.1) outWords
    have zValue : z.val = shifted.2.2 := congrArg (fun w => w.2.2) outWords
    have ysValues : (ys.numerator.val, ys.denominator.val) = sincWords shifted.2.1 4 15 :=
      yValue ▸ ysWord
    have zsValues : (zs.numerator.val, zs.denominator.val) = sincWords shifted.2.2 6 25 :=
      zValue ▸ zsWord
    have pWord : p.val = projectedWord (Navier.MixedCorePriceWords.wave (modeVector (modeOfWords a)))
        (Navier.MixedCorePriceWords.wave (modeVector (modeOfWords c.mode))) := by
      rw [projected_q16_word input cWave inputSmall (fun i => (cSmall i).trans (by decide))
        square inputPos p pCall, waveVector_of_mode _ _ inputWave, waveVector_of_mode _ _ cVal]
    have absWord : magnitude.val = Int.ofNat
        (Navier.MixedCorePriceWords.dot output (waveVector c.amplitude)).natAbs := by
      rw [← outWaveWords, dot_waveVector, ← pairingValue, absValue,
        show Int.ofNat pairing.val.natAbs = |pairing.val| from Int.natCast_natAbs _]
    unfold termWord
    dsimp only
    rw [if_neg qWordNonzero, ← congrArg Prod.fst ysValues, ← congrArg Prod.snd ysValues,
      ← congrArg Prod.fst zsValues, ← congrArg Prod.snd zsValues, ← pWord, ← absWord, ← qWord]
    rw [chargeDiv, numVal, p2Val, p1Val, p0Val, p3Val, denVal, d2Val, d1Val, d0Val, d3Val]
    rfl
  have charge0 : 0 ≤ charge.val := by
    have nn : 0 ≤ ratioReal ⟨num, den⟩ := by unfold ratioReal; exact div_nonneg (by exact_mod_cast numCap.1) (by exact_mod_cast denPos.le)
    exact_mod_cast nn.trans bound
  refine ⟨input, charge, called, priced, charge0, termValue, ?_, ?_⟩
  · intro absent
    exact (outNZ (outMode.trans absent)).elim
  · intro _
    have projection' : ‖Bilinear.leray Lattice.fixtureLengths (modeOfWords a)
        (Bilinear.kappaC Lattice.fixtureLengths (modeOfWords c.mode))‖ ≤
        (Real.pi / 15) * ((p.val : ℝ) / 65536) := mode ▸ projection
    have qExact := output_square out outWave q outVal qVal
    have pairedExact : pairing.val = EnergyBasis.dotZ
        (EnergyBasis.wave EnergyBasis.fixtureScale (modeOfWords out)) (waveCoordinate c.amplitude) := by
      simp only [pairingValue, waveDot, outVal, EnergyBasis.dotZ, Fin.sum_univ_three]
    have amplitude := core_dot c isCore out outWave outCall
    rw [← pairingValue, pairedExact, outMode] at amplitude
    refine ⟨p, pCap.1, projection', by rw [amplitude]; ring, ?_⟩
    have yExact : y.val = modeOfWords out 1 := rfl
    have zExact : z.val = modeOfWords out 2 := rfl
    change ratioReal ys = SharpNormal.sincUpper
      (((SharpNormal.piLower : ℝ) / (SharpNormal.piScale : ℝ)) * |(y.val : ℝ)| * (4 / 15)) at ysPhys
    change ratioReal zs = SharpNormal.sincUpper
      (((SharpNormal.piLower : ℝ) / (SharpNormal.piScale : ℝ)) * |(z.val : ℝ)| * (6 / 25)) at zsPhys
    rw [yExact] at ysPhys
    rw [zExact] at zsPhys
    rw [← outMode, ← ysPhys, ← zsPhys, ← pairedExact, ← qExact]
    have exactRatio :
        (48 / 25 : ℝ) * (ratioReal ys * ratioReal zs) *
          (|(pairing.val : ℝ)| / 400) * ((p.val : ℝ) / 65536) / (q.val : ℝ) =
          ratioReal ⟨num, den⟩ / 2 ^ 40 := by
      unfold ratioReal
      dsimp only
      rw [numVal, p2Val, p1Val, p0Val, p3Val, absValue, denVal, d2Val, d1Val, d0Val, d3Val]
      rw [show (48#i128 : I128).val = 48 from rfl, show (25#i128 : I128).val = 25 from rfl,
        show (400#i128 : I128).val = 400 from rfl, show (65536#i128 : I128).val = 65536 from rfl,
        show (1099511627776#i128 : I128).val = 1099511627776 from rfl]
      push_cast
      have yDen : (ys.denominator.val : ℝ) ≠ 0 := by exact_mod_cast ysDenPos.ne'
      have zDen : (zs.denominator.val : ℝ) ≠ 0 := by exact_mod_cast zsDenPos.ne'
      have qNe : (q.val : ℝ) ≠ 0 := by exact_mod_cast qPos.ne'
      field_simp [yDen, zDen, qNe]
      ring
    rw [exactRatio]
    exact div_le_div_of_nonneg_right bound (by positivity)


/-- The same emitted term supplies the existing signed physical projection bound. -/
theorem term_q40_fixture (a : ModeWords) (near : modeOfWords a ∈ SharpNormal.candidateInputs)
    (c : mixed_core.Core) (isCore : IsCore c) :
    ∃ input charge, mixed_core.screen a = ok (.Ok (some input)) ∧
      mixed_core.term_q40 input c = ok (.Ok charge) ∧
      0 ≤ charge.val ∧
      let j := modeOfWords a
      let m := modeOfWords c.mode
      let out := j + m
      (out = 0 → charge.val = 0) ∧
      (out ≠ 0 →
        ∃ p : I128, 0 ≤ p.val ∧
          ‖Bilinear.leray Lattice.fixtureLengths j (Bilinear.kappaC Lattice.fixtureLengths m)‖
            ≤ (Real.pi / 15) * ((p.val : ℝ) / 65536) ∧
          ‖Bilinear.dot Lattice.fixtureLengths out (Reference.PrimarySeeds.velocity m)‖ =
            (Real.pi / 15) * (|(EnergyBasis.dotZ (EnergyBasis.wave EnergyBasis.fixtureScale out)
              (waveCoordinate c.amplitude) : ℝ)| / 400) ∧
          (48 / 25 : ℝ) *
            (SharpNormal.sincUpper
              (((SharpNormal.piLower : ℝ) / (SharpNormal.piScale : ℝ)) * |(out 1 : ℝ)| * (4 / 15)) *
             SharpNormal.sincUpper
              (((SharpNormal.piLower : ℝ) / (SharpNormal.piScale : ℝ)) * |(out 2 : ℝ)| * (6 / 25))) *
            (|(EnergyBasis.dotZ (EnergyBasis.wave EnergyBasis.fixtureScale out)
              (waveCoordinate c.amplitude) : ℝ)| / 400) * ((p.val : ℝ) / 65536) /
            (EnergyBasis.normSq (EnergyBasis.wave EnergyBasis.fixtureScale out) : ℝ)
          ≤ (charge.val : ℝ) / 2 ^ 40) := by
  obtain ⟨input, charge, called, priced, nonneg, _, bounds⟩ :=
    term_q40_fixture_with_word a near c isCore
  exact ⟨input, charge, called, priced, nonneg, bounds⟩

/-- For the original modes and signed seed records, the emitted shifted term returns
the deterministic integer word, including the shifted-zero branch. -/
theorem term_q40_fixture_word (a : ModeWords) (near : modeOfWords a ∈ SharpNormal.candidateInputs)
    (c : mixed_core.Core) (isCore : IsCore c) :
    ∃ input charge, mixed_core.screen a = ok (.Ok (some input)) ∧
      mixed_core.term_q40 input c = ok (.Ok charge) ∧
      charge.val = termWord (modeVector (modeOfWords a)) (modeVector (modeOfWords c.mode))
        (waveVector c.amplitude) := by
  obtain ⟨input, charge, screen, priced, _, value, _⟩ := term_q40_fixture_with_word a near c isCore
  exact ⟨input, charge, screen, priced, value⟩

/-- A typed refusal during the emitted ratio assembly is returned by the term. -/
theorem term_q40_ratio_refusal (input : mixed_core.Input) (c : mixed_core.Core) (e : mixed_core.Refusal)
    (refused : mixed_core.term_ratio input c = ok (.Err e)) :
    mixed_core.term_q40 input c = ok (.Err e) := by
  rw [mixed_core.term_q40, refused]
  rfl

private noncomputable def fixtureSpans : Fin 2 → ℝ := ![4 / 15, 6 / 25]

private theorem fixtureSpans_nonneg (i : Fin 2) : 0 ≤ fixtureSpans i := by
  fin_cases i <;> norm_num [fixtureSpans]

/-- The original X-normal cut with its two exact spans in turns. The majorant is
uniform in the original midpoint and orientation words. -/
noncomputable def fixtureNormalPatch (positive : Bool) (plane : ℝ) (start : Fin 2 → ℝ) : Trace.Patch :=
  Trace.Patch.ofTurns Lattice.fixtureLengths 0 positive plane start fixtureSpans fixtureSpans_nonneg

private theorem fixture_area (positive : Bool) (plane : ℝ) (start : Fin 2 → ℝ) :
    (fixtureNormalPatch positive plane start).area = 24 / 25 := by
  change (3 * (4 / 15 : ℝ)) * (5 * (6 / 25 : ℝ)) = 24 / 25
  norm_num

/-- The actual emitted term bounds the two mixed pressure orders on the same original
signed core and physical patch. The shifted zero mode is skipped by the source. -/
theorem term_q40_physical (a : ModeWords) (near : modeOfWords a ∈ SharpNormal.candidateInputs)
    (c : mixed_core.Core) (isCore : IsCore c) (positive : Bool) (plane : ℝ) (start : Fin 2 → ℝ) :
    ∃ input charge, mixed_core.screen a = ok (.Ok (some input)) ∧
      mixed_core.term_q40 input c = ok (.Ok charge) ∧
      2 * ‖SharpNormal.projectedPressureTerm Lattice.fixtureLengths
        (fixtureNormalPatch positive plane start) Reference.PrimarySeeds.velocity (modeOfWords a)
        (modeOfWords c.mode)‖ ≤ (charge.val : ℝ) / 2 ^ 40 := by
  obtain ⟨input, charge, screenCall, chargeCall, _, h⟩ := term_q40_fixture a near c isCore
  refine ⟨input, charge, screenCall, chargeCall, ?_⟩
  let j := modeOfWords a
  let m := modeOfWords c.mode
  change _ ≤ (charge.val : ℝ) / 2 ^ 40
  by_cases zero : j + m = 0
  · unfold SharpNormal.projectedPressureTerm
    rw [add_comm m j, zero, h.1 zero]
    have zeroWave := (Pressure.kappa_eq_zero_iff Lattice.fixtureLengths 0).mpr rfl
    simp [zeroWave]
  obtain ⟨p, _, projected, dotValue, price⟩ := h.2 zero
  let arg (i : Fin 3) (s : ℝ) := ((SharpNormal.piLower : ℝ) / (SharpNormal.piScale : ℝ)) *
    |((j + m) i : ℝ)| * s
  let W : ℝ := (24 / 25) * (SharpNormal.sincUpper (arg 1 (4 / 15)) *
    SharpNormal.sincUpper (arg 2 (6 / 25)))
  let A := |(EnergyBasis.dotZ (EnergyBasis.wave EnergyBasis.fixtureScale (j + m))
    (waveCoordinate c.amplitude) : ℝ)| / 400
  let B := ((p.val : ℝ) / 65536)
  let Q := (EnergyBasis.normSq (EnergyBasis.wave EnergyBasis.fixtureScale (j + m)) : ℝ)
  let scale := Real.pi / (15 : ℝ)
  let k2 := ‖kappa Lattice.fixtureLengths (m + j)‖ ^ 2
  have k2Pos : 0 < k2 := by
    refine pow_pos ?_ _
    rw [norm_pos_iff, Ne, Pressure.kappa_eq_zero_iff, add_comm m j]
    exact zero
  have freq : k2 = scale ^ 2 * Q := by
    dsimp only [k2, scale, Q]
    rw [add_comm m j, EnergyBasis.norm_kappa_sq EnergyBasis.fixture_scaled]
    rfl
  have Qpos : 0 < Q := pos_of_mul_pos_right (freq ▸ k2Pos) (sq_nonneg scale)
  have patch : ‖Trace.patchIntegral Lattice.fixtureLengths
        (fixtureNormalPatch positive plane start) (m + j)‖ ≤ W := by
    have upper := SharpNormal.patch_integral_le_of_turns_pi_lower Lattice.fixtureLengths
      0 positive plane start fixtureSpans fixtureSpans_nonneg (j + m) SharpNormal.pi_words_bracket.1
    change ‖Trace.patchIntegral Lattice.fixtureLengths
        (fixtureNormalPatch positive plane start) (j+m)‖ ≤
      (fixtureNormalPatch positive plane start).area *
        (SharpNormal.sincUpper (arg 1 (4 / 15)) * SharpNormal.sincUpper (arg 2 (6 / 25))) at upper
    rw [fixture_area] at upper
    rw [add_comm m j]
    exact upper
  have amp : ‖Bilinear.dot Lattice.fixtureLengths (m+j) (Reference.PrimarySeeds.velocity m)‖ ≤
      scale * A := by
    rw [add_comm m j]
    exact dotValue.le
  have pressure := SharpNormal.pressure_term_le_of_bounds Lattice.fixtureLengths
    (fixtureNormalPatch positive plane start) Reference.PrimarySeeds.velocity j m
    patch amp projected k2Pos (le_refl k2)
  calc
    _ ≤ 2 * W * (scale * A) * (scale * B) / k2 := pressure
    _ = 2 * W * A * B / Q := by
      rw [freq]
      have scaleNZ : scale ≠ 0 := div_ne_zero Real.pi_ne_zero (by norm_num)
      field_simp [scaleNZ, Qpos.ne']
    _ ≤ _ := by
      dsimp only [W, A, B, Q, arg]
      convert price using 1
      ring

end NavierStokes3MixedCoreCapture

/-- info: 'NavierStokes3MixedCoreCapture.term_q40_fixture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedCoreCapture.term_q40_fixture

/-- info: 'NavierStokes3MixedCoreCapture.term_q40_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedCoreCapture.term_q40_physical

/-- info: 'NavierStokes3MixedCoreCapture.term_q40_fixture_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedCoreCapture.term_q40_fixture_word

/-- info: 'NavierStokes3MixedCoreCapture.term_q40_ratio_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedCoreCapture.term_q40_ratio_refusal
