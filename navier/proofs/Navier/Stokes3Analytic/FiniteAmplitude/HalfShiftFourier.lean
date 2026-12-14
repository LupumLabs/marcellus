import Navier.Stokes3Analytic.Momentum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! The half-period character of the repeated torus and its Fourier operators. -/

namespace Navier.Stokes3Analytic.FiniteAmplitude.HalfShiftFourier

open Bilinear Momentum Physical Trace

set_option autoImplicit false

noncomputable section

/-- The repeated cell has periods `(128, 3, 5)` metres. -/
def lengths : Lengths := ⟨![128, 3, 5], by intro i; fin_cases i <;> norm_num⟩

/-- Translation by 64 metres along the repeated coordinate, lifted to representatives. -/
def shiftPoint (x : Fin 3 → ℝ) : Fin 3 → ℝ := x + (64 : ℝ) • Pi.single 0 1

/-- The character of the 64-metre shift on the integer Fourier lattice. -/
def sign (n : Mode) : ℂ := (-1 : ℂ) ^ (n 0)

theorem sign_add (n m : Mode) : sign (n + m) = sign n * sign m := by
  simpa only [sign, Pi.add_apply] using zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0) (n 0) (m 0)

@[simp] theorem sign_zero : sign 0 = 1 := by simp [sign]

theorem sign_eq_one_or_neg_one (n : Mode) : sign n = 1 ∨ sign n = -1 := by
  simp only [sign, neg_one_zpow_eq_ite]
  split_ifs <;> simp

@[simp] theorem sign_neg (n : Mode) : sign (-n) = sign n := by
  rcases sign_eq_one_or_neg_one n with h | h
  all_goals
    change (-1 : ℂ) ^ (-(n 0)) = sign n
    rw [zpow_neg, ← sign, h]
    simp

@[simp] theorem conj_sign (n : Mode) : starRingEnd ℂ (sign n) = sign n := by
  rcases sign_eq_one_or_neg_one n with h | h <;> simp [h]

@[simp] theorem norm_sign (n : Mode) : ‖sign n‖ = 1 := by
  simp [sign, norm_zpow]

@[simp] theorem sign_mul_self (n : Mode) : sign n * sign n = 1 := by
  rcases sign_eq_one_or_neg_one n with h | h <;> simp [h]

/-- Translation of a Fourier coefficient array. -/
def shift : Coeff →ₗ[ℂ] Coeff where
  toFun z n := sign n • z n
  map_add' z w := by funext n; exact smul_add (sign n) (z n) (w n)
  map_smul' c z := by funext n; exact smul_comm (sign n) c (z n)

@[simp] theorem shift_apply (z : Coeff) (n : Mode) : shift z n = sign n • z n := rfl

theorem shift_involutive : Function.Involutive shift := fun z => by
  funext n
  simp only [shift_apply, smul_smul, sign_mul_self, one_smul]

@[simp] theorem norm_shift_apply (z : Coeff) (n : Mode) : ‖shift z n‖ = ‖z n‖ := by
  rw [shift_apply, norm_smul, norm_sign, one_mul]

theorem shift_isReal {z : Coeff} (hz : IsReal z) : IsReal (shift z) := fun n i => by
  simp only [shift_apply, PiLp.smul_apply, smul_eq_mul, sign_neg, hz n i, map_mul, conj_sign]

theorem shift_meanZero {z : Coeff} (hz : MeanZero z) : MeanZero (shift z) := by
  simpa [MeanZero] using hz

theorem shift_solenoidal {L : Lengths} {z : Coeff} (hz : Solenoidal L z) :
    Solenoidal L (shift z) := by
  intro n
  simp only [shift_apply, PiLp.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm _ (sign n), ← Finset.mul_sum, hz n, mul_zero]

/-- Each physical wave acquires precisely the half-period sign. -/
theorem wave_shiftPoint (n : Mode) (x : Fin 3 → ℝ) :
    wave lengths n (shiftPoint x) = sign n * wave lengths n x := by
  have phase_shift : (64 : ℝ) * kappa lengths n 0 = (n 0 : ℝ) * Real.pi := by
    rw [kappa_apply]
    change 64 * (2 * Real.pi * ↑(n 0) / 128) = _
    ring
  rw [wave, shiftPoint, pairing_line, phase_shift, phase, Complex.ofReal_add, add_mul,
    Complex.exp_add, wave, phase, mul_comm]
  congr 1
  rw [Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc, Complex.exp_int_mul,
    Complex.exp_pi_mul_I]
  rfl

/-- When the series represents a field, the coefficient action is physical translation. -/
theorem field_shiftPoint (z : Coeff) (x : Fin 3 → ℝ) :
    field lengths z (shiftPoint x) = field lengths (shift z) x := by
  refine tsum_congr fun n => ?_
  rw [wave_shiftPoint, shift_apply, smul_smul, mul_comm (sign n)]

/-! ### Primitive modes and the real pair -/

/-- The repeated image of a reference-cell index. -/
def embed (n : Mode) : Mode := ![64 * n 0, n 1, n 2]

/-- The primitive lattice in the reference indices. -/
def Primitive (n : Mode) : Prop := (7 : ℤ) ∣ n 0 - (5 * n 1 + 3 * n 2)

/-- Bloch class in the repeated cell. -/
def classIndex : Mode →+ ZMod 448 where
  toFun n := ((n 0 - 64 * (5 * n 1 + 3 * n 2) : ℤ) : ZMod 448)
  map_zero' := by norm_num
  map_add' n m := by simp only [Pi.add_apply, Int.cast_sub, Int.cast_mul, Int.cast_add]; ring

theorem class_eq_zero_iff (n : Mode) : classIndex n = 0 ↔ ∃ m, Primitive m ∧ embed m = n := by
  change ((n 0 - 64 * (5 * n 1 + 3 * n 2) : ℤ) : ZMod 448) = 0 ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨![7 * k + (5 * n 1 + 3 * n 2), n 1, n 2], ⟨k, ?_⟩, ?_⟩
    · simp
    · funext i
      fin_cases i
      · simp [embed]
        norm_num at hk
        linarith only [hk]
      · simp [embed]
      · simp [embed]
  · rintro ⟨m, ⟨k, hk⟩, rfl⟩
    refine ⟨k, ?_⟩
    simp [embed]
    linarith only [hk]

theorem sign_embed (n : Mode) : sign (embed n) = 1 := by
  apply Even.neg_one_zpow
  refine ⟨32 * n 0, ?_⟩
  simp [embed]
  ring

theorem sign_of_class_zero {n : Mode} (hn : classIndex n = 0) : sign n = 1 := by
  obtain ⟨m, _, rfl⟩ := (class_eq_zero_iff n).1 hn
  exact sign_embed m

/-- Parity descends to the 448-class quotient. -/
theorem sign_eq_of_class_eq {n m : Mode} (h : classIndex n = classIndex m) : sign n = sign m := by
  have hz : classIndex (n - m) = 0 := by simp [h]
  simpa only [sub_add_cancel, sign_of_class_zero hz, one_mul] using sign_add (n - m) m

/-- A field supported on the embedded primitive lattice is fixed by translation. -/
theorem shift_eq_of_primitive_support {z : Coeff} (hz : ∀ n, classIndex n ≠ 0 → z n = 0) :
    shift z = z := by
  funext n
  by_cases hn : classIndex n = 0
  · rw [shift_apply, sign_of_class_zero hn, one_smul]
  · rw [shift_apply, hz n hn, smul_zero]

/-- An index on the streamwise axis. -/
def streamMode (k : ℤ) : Mode := ![k, 0, 0]

@[simp] theorem neg_streamMode (k : ℤ) : -streamMode k = streamMode (-k) := by
  funext i
  fin_cases i <;> simp [streamMode]

@[simp] theorem class_streamMode (k : ℤ) : classIndex (streamMode k) = (k : ZMod 448) := by
  simp [classIndex, streamMode]

theorem classIndex_surjective : Function.Surjective classIndex := by
  intro j
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective j
  exact ⟨streamMode k, class_streamMode k⟩

theorem longWave_class_order : addOrderOf (classIndex (streamMode 1)) = 448 := by
  simp

/-- A displacement of 64 in the class index returns to the same parity and a different class. -/
theorem sixty_four_same_parity_different_class :
    sign (streamMode 64) = 1 ∧ classIndex (streamMode 64) ≠ 0 := by
  constructor
  · apply Even.neg_one_zpow
    exact ⟨32, rfl⟩
  · rw [class_streamMode]
    decide

/-- The three sine inputs of the force in repeated indices. -/
def forceMode (j : Fin 3) : Mode := ![![64, 1, 1], ![64, -1, 2], ![128, 1, -1]] j

@[simp] theorem forceMode_class_zero (j : Fin 3) : classIndex (forceMode j) = 0 := by
  fin_cases j <;> decide

/-- This applies to the trial sine field and to its diagonal viscous force, independently of
the sine amplitudes. -/
theorem shift_force_of_support {g : Coeff}
    (hg : ∀ n, (∀ j, n ≠ forceMode j ∧ n ≠ -forceMode j) → g n = 0) : shift g = g := by
  apply shift_eq_of_primitive_support
  intro n hn
  apply hg
  intro j
  constructor
  · intro h
    exact hn (h.symm ▸ forceMode_class_zero j)
  · intro h
    exact hn (by rw [h, map_neg, forceMode_class_zero, neg_zero])

/-- The three prescribed real trial amplitudes, with rows indexed by `forceMode`. -/
def trialAmplitude (j : Fin 3) : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2
  (![![1 / 10, -3 / 10, 1 / 4], ![1 / 20, 9 / 40, 1 / 8], ![1 / 25, -3 / 50, 1 / 10]] j)

def trialCoefficients : Coeff := fun n => ∑ j,
  if n = forceMode j then -(Complex.I / 2) • trialAmplitude j
  else if n = -forceMode j then (Complex.I / 2) • trialAmplitude j else 0

/-- The prescribed force `ν(-Δ)U` in repeated coordinates. -/
def forceCoefficients : Coeff := (-(1 / 20 : ℂ)) • lapCoeff lengths trialCoefficients

theorem shift_forceCoefficients : shift forceCoefficients = forceCoefficients := by
  apply shift_force_of_support
  intro n hn
  have hz : trialCoefficients n = 0 := Finset.sum_eq_zero (fun j _ => by simp [(hn j).1, (hn j).2])
  simp [forceCoefficients, lapCoeff, hz]

/-- Equal coefficients at opposite longitudinal modes give a cosine. -/
def cosinePair (k : ℤ) (v : EuclideanSpace ℂ (Fin 3)) : Coeff :=
  fun n => if n = streamMode k ∨ n = streamMode (-k) then v else 0

theorem shift_cosinePair (k : ℤ) (v : EuclideanSpace ℂ (Fin 3)) :
    shift (cosinePair k v) = sign (streamMode k) • cosinePair k v := by
  funext n
  by_cases hn : n = streamMode k ∨ n = streamMode (-k)
  · have hs : sign n = sign (streamMode k) := by
      rcases hn with rfl | rfl
      · rfl
      · rw [← neg_streamMode, sign_neg]
    simp [hs]
  · simp [cosinePair, hn]

theorem wave_streamMode (k : ℤ) (x : Fin 3 → ℝ) :
    wave lengths (streamMode k) x = phase (Real.pi * k * x 0 / 64) := by
  rw [wave]
  congr 1
  simp [pairing, kappa_apply, lengths, streamMode, Fin.sum_univ_three]
  ring

private theorem streamMode_ne_neg {k : ℤ} (hk : k ≠ 0) : streamMode k ≠ streamMode (-k) := by
  intro h
  have h₀ : k = -k := congrFun h 0
  omega

theorem field_cosinePair {k : ℤ} (hk : k ≠ 0) (v : EuclideanSpace ℂ (Fin 3)) (x : Fin 3 → ℝ) :
    field lengths (cosinePair k v) x = ((2 * Real.cos (Real.pi * k * x 0 / 64) : ℝ) : ℂ) • v := by
  classical
  rw [field, tsum_eq_sum (s := {streamMode k, streamMode (-k)})]
  · rw [Finset.sum_pair (streamMode_ne_neg hk)]
    simp only [cosinePair, true_or, or_true, ↓reduceIte, wave_streamMode, Int.cast_neg, mul_neg,
      neg_mul, neg_div, ← add_smul]
    rw [phase, phase, Complex.ofReal_neg, ← Complex.two_cos, Complex.ofReal_mul, Complex.ofReal_cos]
    norm_num
  · intro n hn
    have h : ¬ (n = streamMode k ∨ n = streamMode (-k)) := by simpa using hn
    simp [cosinePair, h]

/-- The specified transverse `e` and the coefficient of either member of the actual pair. -/
def transverse : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![0, 225 / 256, 121 / 256]

def initialCoefficients : Coeff := cosinePair 1 (((Real.sqrt 2 * ‖transverse‖ : ℝ) : ℂ)⁻¹ • transverse)

theorem shift_initialCoefficients : shift initialCoefficients = -initialCoefficients := by
  rw [initialCoefficients, shift_cosinePair]
  norm_num [sign, streamMode]

/-- The two coefficients synthesize the prescribed transverse cosine. -/
theorem field_initialCoefficients (x : Fin 3 → ℝ) :
    field lengths initialCoefficients x =
      ((2 * Real.cos (Real.pi * x 0 / 64) : ℝ) : ℂ) •
        (((Real.sqrt 2 * ‖transverse‖ : ℝ) : ℂ)⁻¹ • transverse) := by
  rw [initialCoefficients, field_cosinePair (by decide : (1 : ℤ) ≠ 0)]
  norm_num

/-- A real solenoidal nonconstant primitive mode survives removal of the spatial mean. -/
theorem meanZero_does_not_remove_class_zero :
    ∃ z : Coeff, MeanZero z ∧ IsReal z ∧ Solenoidal lengths z ∧ shift z = z ∧
      (∀ n, classIndex n ≠ 0 → z n = 0) ∧ z (streamMode 448) ≠ 0 := by
  let v : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 (1 : ℂ)
  let z := cosinePair 448 v
  have support : ∀ n, classIndex n ≠ 0 → z n = 0 := by
    intro n hn
    have h : ¬ (n = streamMode 448 ∨ n = streamMode (-448)) := by
      rintro (rfl | rfl) <;> apply hn <;> decide
    simp [z, cosinePair, h]
  refine ⟨z, ?_, ?_, ?_, shift_eq_of_primitive_support support, support, ?_⟩
  · have hz₁ : (0 : Mode) ≠ streamMode 448 := fun h => by have eq := congrFun h 0; norm_num [streamMode] at eq
    have hz₂ : (0 : Mode) ≠ streamMode (-448) := fun h => by have eq := congrFun h 0; norm_num [streamMode] at eq
    simp [z, MeanZero, cosinePair, hz₁, hz₂]
  · intro n i
    have hn : (-n = streamMode 448 ∨ -n = streamMode (-448)) ↔
        (n = streamMode 448 ∨ n = streamMode (-448)) := by
      rw [neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, neg_streamMode, neg_streamMode, neg_neg, or_comm]
    simp only [z, cosinePair, hn]
    split_ifs
    · fin_cases i <;> simp [v, EuclideanSpace.single]
    · simp
  · intro n
    by_cases hn : n = streamMode 448 ∨ n = streamMode (-448)
    · rw [show z n = v by simp [z, cosinePair, hn]]
      rcases hn with rfl | rfl <;>
        norm_num [v, EuclideanSpace.single, PiLp.single_apply, Fin.sum_univ_three, kappa_apply,
          lengths, streamMode]
    · simp [z, cosinePair, hn]
  · intro hz
    have h := congrArg (fun q : EuclideanSpace ℂ (Fin 3) => q 1) hz
    norm_num [z, cosinePair, v, EuclideanSpace.single, PiLp.single_apply] at h

/-! ### Equivariance of the repeated Fourier operators -/

private theorem dot_smul (L : Lengths) (m : Mode) (c : ℂ) (v : EuclideanSpace ℂ (Fin 3)) :
    dot L m (c • v) = c * dot L m v := by
  simp only [dot, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

private theorem leray_smul (L : Lengths) (n : Mode) (c : ℂ) (v : EuclideanSpace ℂ (Fin 3)) :
    leray L n (c • v) = c • leray L n v := by
  by_cases hn : n = 0
  · simp [leray, hn]
  · rw [leray_eq_starProjection L hn, leray_eq_starProjection L hn, map_smul]

theorem term_shift (L : Lengths) (v w : Coeff) (n m : Mode) :
    term L (shift v) (shift w) n m = sign n • term L v w n m := by
  have h : sign n = sign (n - m) * sign m := by simpa using sign_add (n - m) m
  simp only [term, shift_apply, dot_smul, smul_smul, h]
  congr 1
  ring

theorem convolve_shift (L : Lengths) (v w : Coeff) (n : Mode) :
    convolve L (shift v) (shift w) n = sign n • convolve L v w n := by
  simp only [convolve, term_shift, tsum_const_smul'']

/-- Projected Fourier advection is equivariant for the actual shift. -/
theorem shift_B (L : Lengths) (v w : Coeff) : shift (B L v w) = B L (shift v) (shift w) := by
  funext n
  simp only [shift_apply, B, convolve_shift, leray_smul]

theorem shift_lapCoeff (L : Lengths) (v : Coeff) :
    shift (lapCoeff L v) = lapCoeff L (shift v) := by
  funext n
  simp only [shift_apply, lapCoeff]
  exact smul_comm _ _ _

/-- Viscosity and the two advections around the exact base, using the repository's sign
convention for `B`. -/
def linearized (nu : ℝ) (L : Lengths) (base v : Coeff) : Coeff :=
  (nu : ℂ) • lapCoeff L v - B L base v - B L v base

theorem shift_linearized (nu : ℝ) (L : Lengths) {base : Coeff} (hbase : shift base = base)
    (v : Coeff) : shift (linearized nu L base v) = linearized nu L base (shift v) := by
  simp only [linearized, map_sub, map_smul, shift_lapCoeff, shift_B, hbase]

/-- Odd projection on the Fourier side. -/
def oddCoefficients (v : Coeff) : Coeff := (1 / 2 : ℂ) • (v - shift v)

/-- Projection cannot increase the norm of a single coefficient. -/
theorem norm_oddCoefficients_apply_le (v : Coeff) (n : Mode) : ‖oddCoefficients v n‖ ≤ ‖v n‖ := by
  rcases sign_eq_one_or_neg_one n with h | h
  · simp [oddCoefficients, h]
  · simp only [oddCoefficients, Pi.smul_apply, Pi.sub_apply, shift_apply, h, neg_smul, one_smul]
    rw [show v n - -v n = (2 : ℂ) • v n by rw [sub_neg_eq_add, two_smul], smul_smul]
    norm_num

/-- Projection does not spend any extra Wiener norm budget. -/
theorem inX_oddCoefficients {L : Lengths} {ρ : ℝ} {v : Coeff} (hv : InX ρ L v) :
    InX ρ L (oddCoefficients v) :=
  hv.of_nonneg_of_le (term_nonneg ρ L _) fun n =>
    mul_le_mul_of_nonneg_left (norm_oddCoefficients_apply_le v n) (weight_pos ρ L n).le

theorem normRho_oddCoefficients_le {L : Lengths} {ρ : ℝ} {v : Coeff} (hv : InX ρ L v) :
    normRho ρ L (oddCoefficients v) ≤ normRho ρ L v :=
  Summable.tsum_le_tsum (fun n =>
    mul_le_mul_of_nonneg_left (norm_oddCoefficients_apply_le v n) (weight_pos ρ L n).le)
    (inX_oddCoefficients hv) hv

end

end Navier.Stokes3Analytic.FiniteAmplitude.HalfShiftFourier
