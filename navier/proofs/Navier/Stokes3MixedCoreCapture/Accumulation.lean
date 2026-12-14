import Navier.Stokes3MixedCoreCapture.PairWordWidth

/-! Exact emitted signed-pair and six-term accumulation for the fixed core. -/

open Aeneas Aeneas.Std Result WP
open Navier.Stokes3Analytic Navier.Stokes3Analytic.Observation

namespace NavierStokes3MixedCoreCapture

open cartesian.stokes3.certificate.observation.row

set_option autoImplicit false

private def seed (i : Fin 3) : Mode := modeOfWords (coreAt i).mode

private theorem seed_frequency (i : Fin 3) :
    seed i = Reference.Supplier.frequency Lattice.fixtureK (Reference.Supplier.unit i) := by
  rw [Reference.Supplier.frequency_unit]
  exact funext (core_mode i)

private theorem read_core (i : Fin 3) (k : Usize) (same : k.val = i.val) :
    Array.index_usize mixed_core.CORE k = ok (coreAt i) := by
  have inside : k.val < mixed_core.CORE.length := by
    rw [Array.length, mixed_core.CORE.length_eq, same]
    exact i.isLt
  obtain ⟨source, call, index⟩ := spec_imp_exists
    (Array.index_usize_spec mixed_core.CORE k inside)
  refine call.trans (congrArg ok ?_)
  change source = mixed_core.CORE.val[i.val]'(by rw [mixed_core.CORE.length_eq]; exact i.isLt)
  rw [index]
  congr

private theorem add_bounded (x y : I128) {X Y : ℤ}
    (lowerX : 0 ≤ x.val) (upperX : x.val ≤ X)
    (lowerY : 0 ≤ y.val) (upperY : y.val ≤ Y) (fit : X + Y ≤ I128.max) :
    ∃ total, mixed_core.add x y = ok (.Ok total) ∧ total.val = x.val + y.val ∧
      0 ≤ total.val ∧ total.val ≤ X + Y := by
  have lo : I128.min ≤ x.val + y.val := by
    norm_num [I128.min_eq]
    omega
  have hi : x.val + y.val ≤ I128.max := by omega
  obtain ⟨total, call, value⟩ := spec_imp_exists (I128.add_spec (x := x) (y := y) lo hi)
  refine ⟨total, ?_, value, by omega, by omega⟩
  rw [mixed_core.add, I128.checked_add, Aeneas.Std.core.num.checked_add_IScalar, call]
  rfl

/-- The emitted signed pair visits the reflected seed first, the original second, and
returns their exact sum in the same signed Q40 representation. -/
theorem pair_q40_returns (input : mixed_core.Input) (c reflected : mixed_core.Core)
    (minus plus : I128)
    (reflection : mixed_core.Core.reflected c = ok reflected)
    (minusCall : mixed_core.term_q40 input reflected = ok (.Ok minus))
    (plusCall : mixed_core.term_q40 input c = ok (.Ok plus)) :
    ∃ total, mixed_core.pair_q40 input c = ok (.Ok total) ∧
      total.val = minus.val + plus.val ∧ 0 ≤ total.val ∧ total.val ≤ 2 ^ 112 := by
  obtain ⟨minus0, minusBound⟩ := term_q40_width input reflected minus minusCall
  obtain ⟨plus0, plusBound⟩ := term_q40_width input c plus plusCall
  obtain ⟨total, sumCall, sumExact, sum0, sumBound⟩ :=
    add_bounded minus plus minus0 minusBound plus0 plusBound (by norm_num [I128.max_eq])
  refine ⟨total, ?_, sumExact, sum0, ?_⟩
  · simp only [mixed_core.pair_q40, reflection, minusCall, plusCall, bind_tc_ok,
      Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch, sumCall]
  · simpa only [show (2 : ℤ) ^ 111 + 2 ^ 111 = 2 ^ 112 by decide] using sumBound

private noncomputable def priceTerm (P : Trace.Patch) (j m : Mode) : ℝ :=
  2 * ‖SharpNormal.projectedPressureTerm Lattice.fixtureLengths P
    Reference.PrimarySeeds.velocity j m‖

/-- Both signs use the single admitted input and the original conjugate Fourier pair. -/
private theorem pair_q40_physical (a : ModeWords) (near : modeOfWords a ∈ SharpNormal.candidateInputs)
    (input : mixed_core.Input) (inputCall : mixed_core.screen a = ok (.Ok (some input)))
    (i : Fin 3) (positive : Bool) (plane : ℝ) (start : Fin 2 → ℝ) :
    ∃ total, mixed_core.pair_q40 input (coreAt i) = ok (.Ok total) ∧
      0 ≤ total.val ∧ total.val ≤ 2 ^ 112 ∧
      let P := fixtureNormalPatch positive plane start
      priceTerm P (modeOfWords a) (-seed i) + priceTerm P (modeOfWords a) (seed i) ≤
        (total.val : ℝ) / 2 ^ 40 := by
  obtain ⟨minusCore, reflection, mm, _⟩ := core_reflected_returns i
  have exactMode : modeOfWords minusCore.mode = -seed i := by
    have sourceMode : seed i = fun a => Lattice.fixtureK a i := funext (core_mode i)
    rw [sourceMode]
    exact mm
  obtain ⟨negativeInput, minus, nInput, minusCall, minusBound⟩ :=
    term_q40_physical a near minusCore ⟨i, Or.inr reflection⟩ positive plane start
  obtain ⟨positiveInput, plus, pInput, plusCall, plusBound⟩ :=
    term_q40_physical a near (coreAt i) ⟨i, Or.inl rfl⟩ positive plane start
  rw [inputCall, ok.injEq, core.result.Result.Ok.injEq, Option.some.injEq] at nInput pInput
  subst negativeInput positiveInput
  obtain ⟨total, pairCall, exactSum, lower, upper⟩ :=
    pair_q40_returns input (coreAt i) minusCore minus plus reflection minusCall plusCall
  rw [exactMode] at minusBound
  refine ⟨total, pairCall, lower, upper, ?_⟩
  dsimp only [priceTerm, seed]
  calc
    _ ≤ (minus.val : ℝ) / 2 ^ 40 + (plus.val : ℝ) / 2 ^ 40 := add_le_add minusBound plusBound
    _ = _ := by rw [exactSum, Int.cast_add, add_div]

private theorem raw_unit (n : Reference.Supplier.Index 1) :
    ∃ i : Fin 3, n.val = Reference.Supplier.unit i := by
  obtain ⟨pos, total⟩ := Reference.Supplier.mem_rawModes.mp n.property
  change |n.val 0| + |n.val 1| + |n.val 2| ≤ 1 at total
  have a0 := abs_nonneg (n.val 0)
  have a1 := abs_nonneg (n.val 1)
  have a2 := abs_nonneg (n.val 2)
  rcases pos with h | ⟨h0, h⟩ | ⟨h0, h1, h⟩
  · rw [abs_of_pos h] at total
    have hn : n.val 0 = 1 := by omega
    have hn1 : n.val 1 = 0 := abs_eq_zero.mp (by omega)
    have hn2 : n.val 2 = 0 := abs_eq_zero.mp (by omega)
    refine ⟨0, ?_⟩
    funext i
    fin_cases i <;> simp [Reference.Supplier.unit, hn, hn1, hn2]
  · rw [h0, abs_zero, abs_of_pos h] at total
    have hn : n.val 1 = 1 := by omega
    have hn2 : n.val 2 = 0 := abs_eq_zero.mp (by omega)
    refine ⟨1, ?_⟩
    funext i
    fin_cases i <;> simp [Reference.Supplier.unit, h0, hn, hn2]
  · rw [h0, h1, abs_zero, abs_of_pos h] at total
    have hn : n.val 2 = 1 := by omega
    refine ⟨2, ?_⟩
    funext i
    fin_cases i <;> simp [Reference.Supplier.unit, h0, h1, hn]

private theorem positive_carrier :
    Reference.Supplier.positiveCarrier Lattice.fixtureK 1 = Finset.univ.image seed := by
  classical
  ext m
  simp only [Reference.Supplier.positiveCarrier, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨i, hi⟩ := raw_unit n
    exact ⟨i, (seed_frequency i).trans (hi ▸ hn)⟩
  · rintro ⟨i, hi⟩
    exact ⟨Reference.Supplier.unitIndex (by decide) i, (seed_frequency i).symm.trans hi⟩

private theorem negative_carrier :
    Reference.Supplier.negativeCarrier Lattice.fixtureK 1 =
      Finset.univ.image (fun i => -seed i) := by
  classical
  ext m
  simp only [Reference.Supplier.negativeCarrier, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨i, hi⟩ := raw_unit n
    exact ⟨i, (congrArg Neg.neg (seed_frequency i)).trans (hi ▸ hn)⟩
  · rintro ⟨i, hi⟩
    exact ⟨Reference.Supplier.unitIndex (by decide) i, (congrArg Neg.neg (seed_frequency i)).symm.trans hi⟩

private theorem signed_carrier_sum (f : Mode → ℝ) :
    ∑ m ∈ Reference.Supplier.carrier Lattice.fixtureK 1, f m =
      ∑ i : Fin 3, (f (-seed i) + f (seed i)) := by
  classical
  have det : Lattice.fixtureK.det ≠ 0 := by rw [Lattice.fixtureK_det]; decide
  have seed_injective : Function.Injective seed := by
    intro i j h
    rw [seed_frequency, seed_frequency] at h
    exact Reference.Supplier.unit_injective (Reference.Supplier.frequency_injective det h)
  have disjoint := Reference.Supplier.carrier_disjoint (N := 1) det
  rw [Reference.Supplier.carrier, Finset.sum_union disjoint, positive_carrier, negative_carrier,
    Finset.sum_image (fun a _ b _ h => seed_injective h),
    Finset.sum_image (fun a _ b _ h => seed_injective (neg_injective h)),
    Finset.sum_add_distrib, add_comm]

private theorem pressure_le_signed_prices (P : Trace.Patch) (j : Mode) :
    ‖Bilinear.leray Lattice.fixtureLengths j
      (rowPress Lattice.fixtureLengths P Reference.PrimarySeeds.velocity P.axis j)‖ ≤
      ∑ i : Fin 3, (priceTerm P j (-seed i) + priceTerm P j (seed i)) := by
  have rowEq := SharpNormal.projected_row_eq_sum (nu := 0) (L := Lattice.fixtureLengths) P
    Reference.PrimarySeeds.velocity_onCarrier j
  have equality :
      Bilinear.leray Lattice.fixtureLengths j
        (rowPress Lattice.fixtureLengths P Reference.PrimarySeeds.velocity P.axis j) =
        (2 * P.sign) • ∑ m ∈ Reference.Supplier.carrier Lattice.fixtureK 1,
          SharpNormal.projectedPressureTerm Lattice.fixtureLengths P Reference.PrimarySeeds.velocity j m := by
    rw [row] at rowEq
    simp only [rowVisc, Complex.ofReal_zero, mul_zero, zero_mul, zero_smul, zero_add] at rowEq
    rw [rowEq]
    refine congrArg (fun v : EuclideanSpace ℂ (Fin 3) => (2 * P.sign) • v) ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases zero : m + j = 0
    · simp [SharpNormal.projectedPressureTerm, zero, kappa_zero]
    · rw [if_neg zero]
      rfl
  rw [equality, norm_smul, norm_mul, P.norm_sign, mul_one]
  norm_num only [Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)).trans ?_
  rw [Finset.mul_sum]
  exact le_of_eq (signed_carrier_sum (priceTerm P j))

/-- The exact emitted three-pair arithmetic returns a nonnegative word that bounds
the complete projected mixed-pressure row for the original fixture and closed cutoff. -/
theorem mixed_core_q40_physical (a : ModeWords)
    (near : modeOfWords a ∈ SharpNormal.candidateInputs)
    (positive : Bool) (plane : ℝ) (start : Fin 2 → ℝ) :
    ∃ total, mixed_core.mixed_core_q40 a = ok (.Ok (some total)) ∧
      0 ≤ total.val ∧ total.val ≤ 6 * 2 ^ 111 ∧
      let P := fixtureNormalPatch positive plane start
      ‖Bilinear.leray Lattice.fixtureLengths (modeOfWords a)
        (rowPress Lattice.fixtureLengths P Reference.PrimarySeeds.velocity P.axis (modeOfWords a))‖
        ≤ (total.val : ℝ) / 2 ^ 40 := by
  obtain ⟨input, inputCall, _⟩ := screen_returns_of_near a near
  obtain ⟨first, firstCall, first0, firstBound, firstPrice⟩ :=
    pair_q40_physical a near input inputCall 0 positive plane start
  obtain ⟨second, secondCall, second0, secondBound, secondPrice⟩ :=
    pair_q40_physical a near input inputCall 1 positive plane start
  obtain ⟨third, thirdCall, third0, thirdBound, thirdPrice⟩ :=
    pair_q40_physical a near input inputCall 2 positive plane start
  obtain ⟨partialWord, partialCall, partialExact, partial0, partialBound⟩ :=
    add_bounded first second first0 firstBound second0 secondBound (by norm_num [I128.max_eq])
  obtain ⟨total, totalCall, totalExact, total0, totalBound⟩ :=
    add_bounded partialWord third partial0 partialBound third0 thirdBound (by norm_num [I128.max_eq])
  refine ⟨total, ?_, total0, ?_, ?_⟩
  · simp only [mixed_core.mixed_core_q40, inputCall, read_core 0 0#usize rfl,
      read_core 1 1#usize rfl, read_core 2 2#usize rfl, firstCall, secondCall, thirdCall,
      partialCall, totalCall, bind_tc_ok, Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch]
  · norm_num at totalBound ⊢
    exact totalBound
  · refine (pressure_le_signed_prices (fixtureNormalPatch positive plane start) (modeOfWords a)).trans ?_
    rw [Fin.sum_univ_three, totalExact, partialExact, Int.cast_add, Int.cast_add, add_div, add_div]
    exact add_le_add (add_le_add firstPrice secondPrice) thirdPrice

end NavierStokes3MixedCoreCapture

/-- info: 'NavierStokes3MixedCoreCapture.pair_q40_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedCoreCapture.pair_q40_returns

/-- info: 'NavierStokes3MixedCoreCapture.mixed_core_q40_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedCoreCapture.mixed_core_q40_physical

namespace NavierStokes3MixedCoreCapture

open cartesian.stokes3.certificate.observation.row
open Navier.MixedCorePriceWords (Vec pairWord mixedWord)

private theorem reflected_mode_vector (i : Fin 3) (reflected : mixed_core.Core)
    (same : modeOfWords reflected.mode = -(fun a => Lattice.fixtureK a i)) :
    modeVector (modeOfWords reflected.mode) =
      Navier.MixedCorePriceWords.neg (modeVector (modeOfWords (coreAt i).mode)) := by
  rw [same, show modeOfWords (coreAt i).mode = (fun a => Lattice.fixtureK a i) from funext (core_mode i)]
  rfl

/-- The emitted pair returns the sum of the two exact signed term words, with
the reflected source first and the original amplitude words in both terms. -/
theorem pair_q40_fixture_word (a : ModeWords) (near : modeOfWords a ∈ SharpNormal.candidateInputs)
    (input : mixed_core.Input) (screened : mixed_core.screen a = ok (.Ok (some input))) (i : Fin 3) :
    ∃ pair, mixed_core.pair_q40 input (coreAt i) = ok (.Ok pair) ∧
      pair.val = pairWord (modeVector (modeOfWords a)) (modeVector (modeOfWords (coreAt i).mode))
        (waveVector (coreAt i).amplitude) ∧ 0 ≤ pair.val ∧ pair.val ≤ 2 ^ 112 := by
  obtain ⟨reflected, reflection, mode, amplitude⟩ := core_reflected_returns i
  obtain ⟨negativeInput, negative, minusScreen, minusCall, minusWord⟩ :=
    term_q40_fixture_word a near reflected ⟨i, Or.inr reflection⟩
  obtain ⟨positiveInput, positive, plusScreen, plusCall, plusWord⟩ :=
    term_q40_fixture_word a near (coreAt i) ⟨i, Or.inl rfl⟩
  rw [screened, ok.injEq, core.result.Result.Ok.injEq, Option.some.injEq] at minusScreen plusScreen
  subst negativeInput positiveInput
  obtain ⟨pair, call, added, nonneg, cap⟩ :=
    pair_q40_returns input (coreAt i) reflected negative positive reflection minusCall plusCall
  refine ⟨pair, call, ?_, nonneg, cap⟩
  rw [added, minusWord, plusWord, reflected_mode_vector i reflected mode, amplitude]
  rfl

private theorem core_zero :
    (modeVector (modeOfWords (coreAt 0).mode), waveVector (coreAt 0).amplitude) =
      ((1, 1, 1), (20, -60, 50)) := by with_unfolding_all rfl

private theorem core_one :
    (modeVector (modeOfWords (coreAt 1).mode), waveVector (coreAt 1).amplitude) =
      ((1, -1, 2), (10, 45, 25)) := by with_unfolding_all rfl

private theorem core_two :
    (modeVector (modeOfWords (coreAt 2).mode), waveVector (coreAt 2).amplitude) =
      ((2, 1, -1), (8, -12, 20)) := by with_unfolding_all rfl

private theorem pairWord_congr (j : Vec) {m b n c : Vec} (same : (m, b) = (n, c)) :
    pairWord j m b = pairWord j n c := by
  have mode : m = n := congrArg (fun v : Vec × Vec => v.1) same
  have amplitude : b = c := congrArg (fun v : Vec × Vec => v.2) same
  rw [mode, amplitude]

/-- The three original signed pairs, added in the actual emitted order, give
the exact integer price at every admitted mode. -/
theorem mixed_core_q40_fixture_word (a : ModeWords)
    (near : modeOfWords a ∈ SharpNormal.candidateInputs) :
    ∃ total, mixed_core.mixed_core_q40 a = ok (.Ok (some total)) ∧
      total.val = mixedWord (modeVector (modeOfWords a)) := by
  obtain ⟨input, screened, _⟩ := screen_returns_of_near a near
  obtain ⟨first, firstCall, firstWord, first0, firstCap⟩ :=
    pair_q40_fixture_word a near input screened 0
  obtain ⟨second, secondCall, secondWord, second0, secondCap⟩ :=
    pair_q40_fixture_word a near input screened 1
  obtain ⟨third, thirdCall, thirdWord, third0, thirdCap⟩ :=
    pair_q40_fixture_word a near input screened 2
  obtain ⟨subtotal, prefixCall, prefixWord, prefix0, prefixCap⟩ :=
    add_bounded first second first0 firstCap second0 secondCap (by norm_num [I128.max_eq])
  obtain ⟨total, totalCall, totalWord, _, _⟩ :=
    add_bounded subtotal third prefix0 prefixCap third0 thirdCap (by norm_num [I128.max_eq])
  refine ⟨total, ?_, ?_⟩
  · simp only [mixed_core.mixed_core_q40, screened, read_core 0 0#usize rfl,
      read_core 1 1#usize rfl, read_core 2 2#usize rfl, firstCall, secondCall, thirdCall,
      prefixCall, totalCall, bind_tc_ok, Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch]
  · rw [totalWord, prefixWord, firstWord, secondWord, thirdWord,
      pairWord_congr _ core_zero, pairWord_congr _ core_one, pairWord_congr _ core_two]
    rfl

end NavierStokes3MixedCoreCapture

/-- info: 'NavierStokes3MixedCoreCapture.pair_q40_fixture_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedCoreCapture.pair_q40_fixture_word

/-- info: 'NavierStokes3MixedCoreCapture.mixed_core_q40_fixture_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedCoreCapture.mixed_core_q40_fixture_word
