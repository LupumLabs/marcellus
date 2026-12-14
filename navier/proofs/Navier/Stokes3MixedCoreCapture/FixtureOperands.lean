import Navier.Stokes3MixedCoreCapture.Projection
import Navier.Stokes3Analytic.Observation.SharpNormalCutoff
import Navier.Stokes3Analytic.Reference.PrimarySeeds

/-! The emitted near-row wave and core words on the original physical fixture. -/

open Aeneas Aeneas.Std Result WP
open Navier.Stokes3Analytic

namespace NavierStokes3MixedCoreCapture

open cartesian.stokes3.certificate.observation.row

set_option autoImplicit false

abbrev ModeWords := Array I32 3#usize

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

/-- The integer Fourier index represented by the original array of signed words. -/
def modeOfWords (a : ModeWords) : Mode := fun i => (wordAt a i).val

private theorem waveMul (x : I32) (c : I128) (hc : 0 ≤ c.val ∧ c.val ≤ 15) :
    ∃ r, c * (core.convert.num.FromI128I32.from x) = ok r ∧ r.val = c.val * x.val := by
  have cast := Aeneas.Std.core.convert.num.FromI128I32.from_val_eq x
  have lo : -2147483648 ≤ x.val := by scalar_tac
  have hi : x.val ≤ 2147483647 := by scalar_tac
  have lfit : I128.min ≤ c.val * (core.convert.num.FromI128I32.from x).val := by
    rw [cast]
    norm_num [I128.min_eq]
    nlinarith [mul_nonneg hc.1 (show 0 ≤ x.val + 2147483648 by omega),
      mul_nonneg (show 0 ≤ 15 - c.val by omega) (by decide : (0 : ℤ) ≤ 2147483648)]
  have hfit : c.val * (core.convert.num.FromI128I32.from x).val ≤ I128.max := by
    rw [cast]
    norm_num [I128.max_eq]
    nlinarith [mul_nonneg hc.1 (show 0 ≤ 2147483647 - x.val by omega),
      mul_nonneg (show 0 ≤ 15 - c.val by omega) (by decide : (0 : ℤ) ≤ 2147483647)]
  obtain ⟨r, call, value⟩ := spec_imp_exists (I128.mul_spec lfit hfit)
  exact ⟨r, call, value.trans (by rw [cast])⟩

/-- The emitted wave maps every input word to the exact (15,10,6) scaling. -/
theorem wave_returns (a : ModeWords) :
    ∃ w, mixed_core.wave a = ok w ∧
      ∀ i, waveCoordinate w i = EnergyBasis.wave EnergyBasis.fixtureScale (modeOfWords a) i := by
  obtain ⟨x, xCall, xValue⟩ := waveMul (wordAt a 0) 15#i128 (by decide)
  obtain ⟨y, yCall, yValue⟩ := waveMul (wordAt a 1) 10#i128 (by decide)
  obtain ⟨z, zCall, zValue⟩ := waveMul (wordAt a 2) 6#i128 (by decide)
  refine ⟨Array.make 3#usize [x, y, z], ?_, ?_⟩
  · simp only [mixed_core.wave, read_word a 0#usize 0 rfl, read_word a 1#usize 1 rfl,
      read_word a 2#usize 2 rfl, bind_tc_ok]
    rw [show lift (core.convert.num.FromI128I32.from (wordAt a 0)) =
      ok (core.convert.num.FromI128I32.from (wordAt a 0)) from rfl]
    simp only [bind_tc_ok, xCall]
    rw [show lift (core.convert.num.FromI128I32.from (wordAt a 1)) =
      ok (core.convert.num.FromI128I32.from (wordAt a 1)) from rfl]
    simp only [bind_tc_ok, yCall]
    rw [show lift (core.convert.num.FromI128I32.from (wordAt a 2)) =
      ok (core.convert.num.FromI128I32.from (wordAt a 2)) from rfl]
    simp only [bind_tc_ok, zCall]
  · intro i
    fin_cases i
    · change x.val = 15 * (wordAt a 0).val
      exact xValue
    · change y.val = 10 * (wordAt a 1).val
      exact yValue
    · change z.val = 6 * (wordAt a 2).val
      exact zValue

/-- The actual retained core array entry at the original fixture column. -/
def coreAt (j : Fin 3) : mixed_core.Core := wordAt mixed_core.CORE j

theorem core_mode (j i : Fin 3) :
    modeOfWords (coreAt j).mode i = Lattice.fixtureK i j := by
  fin_cases j <;> fin_cases i <;> simp [coreAt, modeOfWords, wordAt, mixed_core.CORE,
    Lattice.fixtureK] <;> decide

/-- The fixed coefficient words are the original sine amplitudes in units of 1/200. -/
theorem core_amplitude (j i : Fin 3) :
    (waveCoordinate (coreAt j).amplitude i : ℚ) / 200 =
      Reference.PrimarySeeds.amplitudes j i := by
  have words : waveCoordinate (coreAt j).amplitude i =
      (![![20, -60, 50], ![10, 45, 25], ![8, -12, 20]] : Fin 3 → Fin 3 → ℤ) j i := by
    fin_cases j <;> fin_cases i <;> simp only [coreAt, mixed_core.CORE] <;> rfl
  rw [words]
  fin_cases j <;> fin_cases i <;> norm_num [Reference.PrimarySeeds.amplitudes]

/-- The emitted reflection changes each source index and preserves the original amplitude words. -/
theorem core_reflected_returns (j : Fin 3) :
    ∃ r, mixed_core.Core.reflected (coreAt j) = ok r ∧
      modeOfWords r.mode = -(fun i => Lattice.fixtureK i j) ∧
      r.amplitude = (coreAt j).amplitude := by
  fin_cases j <;> simp only [coreAt, mixed_core.CORE, wordAt]
  all_goals
    refine ⟨_, rfl, ?_, rfl⟩
    funext i
    fin_cases i <;> decide


private def seedMode (j : Fin 3) : Mode := fun i => Lattice.fixtureK i j

private theorem seed_eq (j k : Fin 3) : seedMode j = seedMode k ↔ j = k := by
  constructor
  · intro h
    fin_cases j <;> fin_cases k <;> try rfl
    all_goals
      first
      | have contra := congrFun h (0 : Fin 3)
        exact False.elim ((by decide : ¬ seedMode _ (0 : Fin 3) = seedMode _ 0) contra)
      | have contra := congrFun h (1 : Fin 3)
        exact False.elim ((by decide : ¬ seedMode _ (1 : Fin 3) = seedMode _ 1) contra)
  · exact fun h => congrArg seedMode h

private theorem seed_ne_neg (j k : Fin 3) : seedMode j ≠ -seedMode k := by
  intro h
  have contra := congrFun h (0 : Fin 3)
  fin_cases j <;> fin_cases k <;> exact (by decide : ¬ (_ = _)) contra

private noncomputable def seedPhase (j : Fin 3) : ℂ :=
  -Complex.I * Reference.Residual.phase
    (fun i => (Reference.PrimarySeeds.turns i : ℝ)) (Reference.Supplier.unit j)

private theorem norm_seedPhase (j : Fin 3) : ‖seedPhase j‖ = 1 := by
  rw [seedPhase, norm_mul, norm_neg, Complex.norm_I, Reference.Residual.norm_phase, one_mul]

private theorem seed_velocity (j i : Fin 3) :
    Reference.PrimarySeeds.velocity (seedMode j) i =
      seedPhase j * ((waveCoordinate (coreAt j).amplitude i : ℂ) / 400) := by
  classical
  have mode (k : Fin 3) :
      Reference.Supplier.frequency Lattice.fixtureK (Reference.Supplier.unit k) = seedMode k :=
    Reference.Supplier.frequency_unit _ _
  have coefficient :
      (((Reference.PrimarySeeds.amplitudes j i / 2 : ℚ) : ℝ) : ℂ) =
        (waveCoordinate (coreAt j).amplitude i : ℂ) / 400 := by
    rw [← core_amplitude j i]
    push_cast
    ring
  rw [Reference.PrimarySeeds.velocity, Reference.Supplier.initialField_apply]
  simp only [Reference.Supplier.pairScalar, mode, seed_ne_neg, if_false, add_zero, seed_eq]
  rw [Finset.sum_ite_eq Finset.univ j]
  simp only [Finset.mem_univ, if_true, Reference.Supplier.sineAmplitude, seedPhase, coefficient]

private theorem real_core_dot (j : Fin 3) (l : Mode) :
    ‖Bilinear.dot Lattice.fixtureLengths l (Reference.PrimarySeeds.velocity (seedMode j))‖ =
      (Real.pi / 15) * |((∑ i, EnergyBasis.wave EnergyBasis.fixtureScale l i *
        waveCoordinate (coreAt j).amplitude i : ℤ) : ℝ)| / 400 := by
  have complexDot :
      Bilinear.dot Lattice.fixtureLengths l (Reference.PrimarySeeds.velocity (seedMode j)) =
        seedPhase j * (((Real.pi / 15) *
          (∑ i, EnergyBasis.wave EnergyBasis.fixtureScale l i *
            waveCoordinate (coreAt j).amplitude i : ℤ) / 400 : ℝ) : ℂ) := by
    simp only [Bilinear.dot, seed_velocity, EnergyBasis.fixture_kappa, Nat.cast_ofNat,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_intCast,
      Int.cast_sum, Int.cast_mul]
    simp only [Fin.sum_univ_three]
    push_cast
    ring
  rw [complexDot, norm_mul, norm_seedPhase, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_div, abs_mul, abs_of_nonneg (div_nonneg Real.pi_pos.le (by norm_num)),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 400)]

/-- The actual positive core amplitude word denotes the absolute physical dot with its
phase retained. The original sine coefficient contributes the factor 1/400. -/
theorem positive_amplitude_dot (j : Fin 3) (out : ModeWords) (w : WaveWords)
    (call : mixed_core.wave out = ok w) :
    ‖Bilinear.dot Lattice.fixtureLengths (modeOfWords out)
        (Reference.PrimarySeeds.velocity (modeOfWords (coreAt j).mode))‖ =
      (Real.pi / 15) * |(waveDot w (coreAt j).amplitude : ℝ)| / 400 := by
  obtain ⟨wave, eq, value⟩ := wave_returns out
  rw [call, ok.injEq] at eq
  subst wave
  have mode : modeOfWords (coreAt j).mode = seedMode j := funext (core_mode j)
  rw [mode, real_core_dot]
  simp only [Fin.sum_univ_three, waveDot, value]

/-- The actual reflected core word binds the same magnitude to the negative coefficient. -/
theorem reflected_amplitude_dot (j : Fin 3) (out : ModeWords) (w : WaveWords)
    (call : mixed_core.wave out = ok w) (r : mixed_core.Core)
    (reflection : mixed_core.Core.reflected (coreAt j) = ok r) :
    ‖Bilinear.dot Lattice.fixtureLengths (modeOfWords out)
        (Reference.PrimarySeeds.velocity (modeOfWords r.mode))‖ =
      (Real.pi / 15) * |(waveDot w r.amplitude : ℝ)| / 400 := by
  obtain ⟨actual, reflected, mode, amplitude⟩ := core_reflected_returns j
  rw [reflection, ok.injEq] at reflected
  subst actual
  have frequency : modeOfWords (coreAt j).mode = seedMode j := funext (core_mode j)
  change modeOfWords r.mode = -seedMode j at mode
  rw [mode, amplitude, ← frequency, ← positive_amplitude_dot j out w call]
  have reflectedDot : Bilinear.dot Lattice.fixtureLengths (modeOfWords out)
        (Reference.PrimarySeeds.velocity (-modeOfWords (coreAt j).mode)) =
      starRingEnd ℂ (Bilinear.dot Lattice.fixtureLengths (modeOfWords out)
        (Reference.PrimarySeeds.velocity (modeOfWords (coreAt j).mode))) := by
    unfold Bilinear.dot
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_mul, Complex.conj_ofReal, Reference.PrimarySeeds.velocity_real]
  rw [reflectedDot, Complex.norm_conj]

end NavierStokes3MixedCoreCapture

/-- info: 'NavierStokes3MixedCoreCapture.wave_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedCoreCapture.wave_returns

/-- info: 'NavierStokes3MixedCoreCapture.reflected_amplitude_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3MixedCoreCapture.reflected_amplitude_dot
