import Navier.Stokes3MixedCoreCapture.Screen
import Navier.Stokes3MixedCoreCapture.PriceWords
import Navier.Stokes3Analytic.Observation.SharpNormalNear

/-! Directed sinc and scaled physical projection operands of the actual near-row helper. -/

open Aeneas Aeneas.Std Result WP
open Navier.Stokes3Analytic Navier.Stokes3Analytic.Observation

namespace NavierStokes3MixedCoreCapture

open cartesian.stokes3.certificate.observation.row

set_option autoImplicit false

private theorem mul_of_nonneg (x y : I128)
    (lo : 0 ≤ x.val * y.val) (hi : x.val * y.val ≤ I128.max) :
    ∃ z, mixed_core.mul x y = ok (.Ok z) ∧ z.val = x.val * y.val := by
  have min : I128.min ≤ x.val * y.val := (by norm_num [I128.min_eq] : I128.min ≤ 0).trans lo
  obtain ⟨z, call, value⟩ := spec_imp_exists (I128.mul_spec (x := x) (y := y) min hi)
  change IScalar.mul x y = ok z at call
  refine ⟨z, ?_, value⟩
  rw [mixed_core.mul, I128.checked_mul, Aeneas.Std.core.num.checked_mul_IScalar, call]
  rfl

private theorem unsigned_abs_cast (x : I32) :
    ∃ u : U32, ∃ z : I128, core.num.I32.unsigned_abs x = ok u ∧
      I128.Insts.CoreConvertFromU32.from u = ok z ∧ z.val = |x.val| := by
  obtain ⟨u, uCall, uVal⟩ := unsigned_abs_returns x
  have fit : IScalar.inBounds .I128 (Int.ofNat u.val) := by
    have upper : u.val ≤ 4294967295 := U32.le_max u
    have nonneg : 0 ≤ (u.val : Int) := Int.natCast_nonneg _
    simp [IScalar.inBounds, IScalarTy.numBits]
    omega
  refine ⟨u, ?_⟩
  unfold I128.Insts.CoreConvertFromU32.from
  generalize mag : (Int.ofNat u.val) = magnitude at fit ⊢
  have classified := IScalar.tryMk_eq .I128 magnitude
  cases call : IScalar.tryMk .I128 magnitude with
  | ok z =>
    rw [call] at classified
    exact ⟨z, uCall, rfl, classified.1.trans (by rw [← mag, uVal]; exact Int.natCast_natAbs _)⟩
  | fail _ => rw [call] at classified; exact (classified fit).elim
  | div => rw [call] at classified; exact classified.elim

noncomputable def ratioReal (r : mixed_core.Ratio) : ℝ :=
  (r.numerator.val : ℝ) / (r.denominator.val : ℝ)

/-- The emitted sinc word is one through the origin and the directed reciprocal beyond it.
The shifted coordinates and both original tangent spans are within these bounds. -/
theorem sinc_upper_returns_words (a : I32) (n d : I128) (coordinate : |a.val| ≤ 17)
    (num : 0 < n.val ∧ n.val ≤ 6) (den : 0 < d.val ∧ d.val ≤ 25) :
    ∃ r, mixed_core.sinc_upper a n d = ok (.Ok r) ∧
      0 < r.numerator.val ∧ r.numerator.val ≤ 2500000 ∧
      0 < r.denominator.val ∧ r.denominator.val ≤ 32044218 ∧
      ratioReal r = SharpNormal.sincUpper
        (((SharpNormal.piLower : ℝ) / (SharpNormal.piScale : ℝ)) * |(a.val : ℝ)| *
          ((n.val : ℝ) / (d.val : ℝ))) ∧
      (r.numerator.val, r.denominator.val) = Navier.MixedCorePriceWords.sincWords a.val n.val d.val := by
  obtain ⟨u, v, uCall, castCall, vVal⟩ := unsigned_abs_cast a
  have lo : 0 ≤ v.val := vVal ▸ abs_nonneg _
  have vi : v.val ≤ 17 := vVal ▸ coordinate
  have pp := mul_le_mul vi num.2 num.1.le (show (0 : Int) ≤ 17 by decide)
  have piScale : mixed_core.PI_DENOMINATOR = 100000#i128 := by unfold mixed_core.PI_DENOMINATOR; rfl
  have piLo : mixed_core.PI_LOWER = 314159#i128 := by unfold mixed_core.PI_LOWER; rfl
  have den_scaled : 0 < d.val * (100000#i128).val ∧ d.val * (100000#i128).val ≤ 2500000 := by
    change 0 < d.val * 100000 ∧ d.val * 100000 ≤ 2500000
    omega
  obtain ⟨p, pCall, pVal⟩ := mul_of_nonneg d 100000#i128 den_scaled.1.le
    (den_scaled.2.trans (by norm_num [I128.max_eq]))
  have pPos : 0 < p.val := pVal ▸ den_scaled.1
  obtain ⟨q, qCall, qVal⟩ := mul_of_nonneg v n (mul_nonneg lo num.1.le)
    (pp.trans (by norm_num [I128.max_eq]))
  have qlo : 0 ≤ q.val := qVal ▸ mul_nonneg lo num.1.le
  have qhi : q.val ≤ 102 := qVal ▸ pp
  have low : 0 ≤ q.val * (314159#i128).val ∧ q.val * (314159#i128).val ≤ 32044218 := by
    change 0 ≤ q.val * 314159 ∧ q.val * 314159 ≤ 32044218
    omega
  obtain ⟨s, sCall, sVal⟩ := mul_of_nonneg q 314159#i128 low.1
    (low.2.trans (by norm_num [I128.max_eq]))
  let arg := ((SharpNormal.piLower : ℝ) / (SharpNormal.piScale : ℝ)) * |(a.val : ℝ)| *
    ((n.val : ℝ) / (d.val : ℝ))
  have arg_eq : arg = (s.val : ℝ) / (p.val : ℝ) := by
    change p.val = d.val * 100000 at pVal
    change s.val = q.val * 314159 at sVal
    dsimp only [arg]
    rw [sVal, qVal, vVal, pVal]
    push_cast
    unfold SharpNormal.piLower SharpNormal.piScale
    push_cast
    have dn : (d.val : ℝ) ≠ 0 := by exact_mod_cast den.1.ne'
    field_simp [dn]
  have computes : mixed_core.sinc_upper a n d = ok (.Ok
      (if s ≤ p then ⟨1#i128, 1#i128⟩ else ⟨p, s⟩)) := by
    unfold mixed_core.sinc_upper
    simp only [piScale, pCall, bind_tc_ok, Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch,
      uCall, castCall, qCall, piLo, sCall]
    split <;> rfl
  have numWord : p.val = d.val * 100000 := pVal
  have denWord : s.val = Int.ofNat a.val.natAbs * n.val * 314159 := by
    rw [sVal, qVal, vVal,
      show Int.ofNat a.val.natAbs = |a.val| from Int.natCast_natAbs _]
    rfl
  by_cases le : s ≤ p
  · refine ⟨⟨1#i128, 1#i128⟩, computes.trans (by rw [if_pos le]),
      by decide, by decide, by decide, by decide, ?_, ?_⟩
    · have branch : arg ≤ 1 := by
        rw [arg_eq, div_le_iff₀ (by exact_mod_cast pPos), one_mul]
        exact_mod_cast (IScalar.le_equiv s p).mp le
      unfold SharpNormal.sincUpper
      rw [if_pos branch]
      norm_num [ratioReal]
    · simp only [Navier.MixedCorePriceWords.sincWords, ← denWord, ← numWord,
        if_pos ((IScalar.le_equiv s p).mp le)]
      rfl
  · have lt : p.val < s.val := (IScalar.lt_equiv p s).mp (lt_of_not_ge le)
    have pos : 0 < s.val := pPos.trans lt
    refine ⟨⟨p, s⟩, computes.trans (by rw [if_neg le]), pPos, pVal ▸ den_scaled.2,
      pos, sVal ▸ low.2, ?_, ?_⟩
    · have branch : ¬ arg ≤ 1 := by
        rw [arg_eq, div_le_iff₀ (by exact_mod_cast pPos), one_mul]
        exact not_le_of_gt (by exact_mod_cast lt)
      change ratioReal ⟨p, s⟩ = SharpNormal.sincUpper arg
      unfold SharpNormal.sincUpper
      rw [if_neg branch, arg_eq, one_div_div]
      rfl
    · simp only [Navier.MixedCorePriceWords.sincWords, ← denWord, ← numWord, if_neg (not_le_of_gt lt)]

/-- The exact emitted sinc interval supplies the physical reciprocal bound. -/
theorem sinc_upper_returns (a : I32) (n d : I128) (coordinate : |a.val| ≤ 17)
    (num : 0 < n.val ∧ n.val ≤ 6) (den : 0 < d.val ∧ d.val ≤ 25) :
    ∃ r, mixed_core.sinc_upper a n d = ok (.Ok r) ∧
      0 < r.numerator.val ∧ r.numerator.val ≤ 2500000 ∧
      0 < r.denominator.val ∧ r.denominator.val ≤ 32044218 ∧
      ratioReal r = SharpNormal.sincUpper
        (((SharpNormal.piLower : ℝ) / (SharpNormal.piScale : ℝ)) * |(a.val : ℝ)| *
          ((n.val : ℝ) / (d.val : ℝ))) := by
  obtain ⟨r, call, npos, nhi, dpos, dhi, phys, _⟩ := sinc_upper_returns_words a n d coordinate num den
  exact ⟨r, call, npos, nhi, dpos, dhi, phys⟩

private noncomputable def physicalScale : ℝ := Real.pi / 15

private theorem physicalScale_pos : 0 < physicalScale := div_pos Real.pi_pos (by norm_num)

private theorem physical_norm_sq (a : Mode) :
    ‖kappa Lattice.fixtureLengths a‖ ^ 2 =
      physicalScale ^ 2 * (EnergyBasis.normSq (EnergyBasis.wave EnergyBasis.fixtureScale a) : ℝ) := by
  simpa only [physicalScale, Nat.cast_ofNat] using
    EnergyBasis.norm_kappa_sq EnergyBasis.fixture_scaled a

private theorem physical_inner_sq (j m : Mode) :
    ‖Bilinear.dot Lattice.fixtureLengths j (Bilinear.kappaC Lattice.fixtureLengths m)‖ ^ 2 =
      physicalScale ^ 4 * (EnergyBasis.dotZ (EnergyBasis.wave EnergyBasis.fixtureScale m)
        (EnergyBasis.wave EnergyBasis.fixtureScale j) : ℝ) ^ 2 := by
  have identical : Bilinear.dot Lattice.fixtureLengths j (Bilinear.kappaC Lattice.fixtureLengths m) =
      ((physicalScale ^ 2 * (EnergyBasis.dotZ (EnergyBasis.wave EnergyBasis.fixtureScale m)
        (EnergyBasis.wave EnergyBasis.fixtureScale j) : ℝ) : ℝ) : ℂ) := by
    simp only [Bilinear.dot, Bilinear.kappaC, PiLp.toLp_apply, EnergyBasis.fixture_kappa,
      EnergyBasis.dotZ, physicalScale, Nat.cast_ofNat,
      Fin.sum_univ_three]
    push_cast
    ring
  rw [identical, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

private theorem waveDot_eq (w a : WaveWords) (j m : Mode)
    (input : ∀ i, waveCoordinate w i = EnergyBasis.wave EnergyBasis.fixtureScale j i)
    (source : ∀ i, waveCoordinate a i = EnergyBasis.wave EnergyBasis.fixtureScale m i) :
    waveDot w a = EnergyBasis.dotZ (EnergyBasis.wave EnergyBasis.fixtureScale j)
      (EnergyBasis.wave EnergyBasis.fixtureScale m) := by
  simp only [waveDot, input, source, EnergyBasis.dotZ, Fin.sum_univ_three]

/-- The actual projected-Q16 result on exact fixture waves is an upper bound in physical units. -/
theorem projected_q16_physical_le (input : mixed_core.Input) (source : WaveWords) (m : Mode)
    (input_word : ∀ i, waveCoordinate input.wave i =
      EnergyBasis.wave EnergyBasis.fixtureScale (modeOfWords input.mode) i)
    (source_word : ∀ i, waveCoordinate source i = EnergyBasis.wave EnergyBasis.fixtureScale m i)
    (input_small : ∀ i, |waveCoordinate input.wave i| ≤ 90)
    (source_small : ∀ i, |waveCoordinate source i| ≤ 90)
    (square : input.square.val = waveDot input.wave input.wave)
    (positive : 0 < input.square.val) (nonzero : modeOfWords input.mode ≠ 0) :
    ∃ p, mixed_core.projected_q16 input source = ok (.Ok p) ∧ 0 ≤ p.val ∧
      ‖Bilinear.leray Lattice.fixtureLengths (modeOfWords input.mode)
        (Bilinear.kappaC Lattice.fixtureLengths m)‖ ≤ (Real.pi / 15) * ((p.val : ℝ) / 65536) := by
  let j := modeOfWords input.mode
  obtain ⟨p, call, nonneg, upper, _⟩ :=
    projected_q16_returns input source input_small source_small square positive
  have exactIn : input.square.val = EnergyBasis.normSq (EnergyBasis.wave EnergyBasis.fixtureScale j) :=
    square.trans (waveDot_eq input.wave input.wave j j input_word input_word)
  rw [waveDot_eq source source m m source_word source_word,
    waveDot_eq source input.wave m j source_word input_word] at upper
  have hs : (0 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast nonneg
  refine ⟨p, call, nonneg, SharpNormal.projected_wave_le_of_square Lattice.fixtureLengths nonzero m
    (mul_nonneg physicalScale_pos.le (div_nonneg hs (by norm_num))) ?_⟩
  have directed :
      ((EnergyBasis.normSq (EnergyBasis.wave EnergyBasis.fixtureScale m) : ℝ) *
        (input.square.val : ℝ) -
        (EnergyBasis.dotZ (EnergyBasis.wave EnergyBasis.fixtureScale m)
          (EnergyBasis.wave EnergyBasis.fixtureScale j) : ℝ) ^ 2) * 2 ^ 32 ≤
      (p.val : ℝ) ^ 2 * (input.square.val : ℝ) := by
    exact_mod_cast upper
  change ‖kappa Lattice.fixtureLengths m‖ ^ 2 * ‖kappa Lattice.fixtureLengths j‖ ^ 2 -
      ‖Bilinear.dot Lattice.fixtureLengths j (Bilinear.kappaC Lattice.fixtureLengths m)‖ ^ 2 ≤
    (physicalScale * ((p.val : ℝ) / 65536)) ^ 2 * ‖kappa Lattice.fixtureLengths j‖ ^ 2
  rw [physical_norm_sq, physical_norm_sq, physical_inner_sq, ← exactIn]
  calc
    _ = physicalScale ^ 4 *
        (((EnergyBasis.normSq (EnergyBasis.wave EnergyBasis.fixtureScale m) : ℝ) *
          (input.square.val : ℝ) -
          (EnergyBasis.dotZ (EnergyBasis.wave EnergyBasis.fixtureScale m)
            (EnergyBasis.wave EnergyBasis.fixtureScale j) : ℝ) ^ 2) * 2 ^ 32) / 2 ^ 32 := by ring
    _ ≤ physicalScale ^ 4 * ((p.val : ℝ) ^ 2 * (input.square.val : ℝ)) / 2 ^ 32 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left directed (by positivity)) (by positivity)
    _ = _ := by ring

end NavierStokes3MixedCoreCapture

/-- info: 'NavierStokes3MixedCoreCapture.sinc_upper_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedCoreCapture.sinc_upper_returns

/-- info: 'NavierStokes3MixedCoreCapture.projected_q16_physical_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedCoreCapture.projected_q16_physical_le

/-- info: 'NavierStokes3MixedCoreCapture.sinc_upper_returns_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedCoreCapture.sinc_upper_returns_words
