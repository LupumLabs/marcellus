import Navier.FreeSurfaceResponseCurl.GraphHeightUpdate.Quadrature

/-! Signed phase output and reconstruction on the original and generated
waves. The positive half of the signed lattice indexes each real pair once. -/

namespace Navier.FreeSurfaceResponseCurl.GraphHeightUpdate

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open FreeSurfaceCellCertificate (PhaseVector)
open GraphFlux (ExactSpectrum Spectrum)
open GraphFlux.ExactSpectrum (lift value)
open GraphWindImpulse (Trajectory)
open scoped BigOperators ComplexConjugate

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section

theorem physical_spectrum (c : Trajectory) :
    Spectrum.physical c.parameters (lift (spectrum c)) = impulse c :=
  funext fun x => congrArg Complex.re (value_spectrum c x)

theorem spectrum_hermitian (c : Trajectory) : Spectrum.Hermitian (lift (spectrum c)) := by
  apply Spectrum.Hermitian.of_real (f := fun y => impulse c (c.parameters.fundamental⁻¹ • y))
  intro y
  simpa only [value, RingHom.comp_apply, smul_smul, mul_inv_cancel₀ c.parameters.fundamental_pos.ne',
    one_smul] using value_spectrum c (c.parameters.fundamental⁻¹ • y)

theorem spectrum_dc_zero (c : Trajectory) : spectrum c 0 = 0 := by
  have zero := (Spectrum.normalizedMean_physical c.parameters (lift (spectrum c))).symm
  rw [physical_spectrum, impulse_mean_zero] at zero
  apply GraphFlux.ExactSpectrum.complexRadical_injective
  rw [← GraphFlux.ExactSpectrum.lift_coeff, ← (spectrum_hermitian c).zero_mode_real, zero]
  simp

def positiveWave (k : Wavevector) : Prop :=
  0 < k 0 ∨ k 0 = 0 ∧ 0 < k 1

theorem positiveWave_nonzero {k : Wavevector} (positive : positiveWave k) : k ≠ 0 := by
  rintro rfl
  simp [positiveWave] at positive

theorem positiveWave_not_neg {k : Wavevector} (positive : positiveWave k) : ¬ positiveWave (-k) := by
  simp only [positiveWave, Pi.neg_apply] at positive ⊢
  omega

theorem positiveWave_or_neg (k : Wavevector) (nonzero : k ≠ 0) :
    positiveWave k ∨ positiveWave (-k) := by
  by_contra neither
  simp only [positiveWave, Pi.neg_apply] at neither
  have h₀ : k 0 = 0 := by omega
  have h₁ : k 1 = 0 := by omega
  apply nonzero
  funext j
  fin_cases j <;> assumption

def positiveSupport (a : ExactSpectrum) : Finset Wavevector := by
  classical
  exact a.coeff.support.filter positiveWave

theorem mem_positiveSupport {a : ExactSpectrum} {k : Wavevector} :
    k ∈ positiveSupport a ↔ a k ≠ 0 ∧ positiveWave k := by
  classical
  exact Finset.mem_filter.trans (and_congr_left' Finsupp.mem_support_iff)

/-- The two native limbs of one signed normalized phase, in the order
rational part then coefficient of the inverse square root of two. -/
def phaseLimbs (a : ExactSpectrum) (k : Wavevector) (ph : Fin 2) : ℚ × ℚ :=
  if ph = 0 then (2 * (a k).re.im, 2 * (a k).re.re)
  else (-(2 * (a k).im.im), -(2 * (a k).im.re))

def phaseVector (a : ExactSpectrum) (k : Wavevector) : PhaseVector :=
  WithLp.toLp 2 (fun ph => ((phaseLimbs a k ph).1 : ℝ) +
    ((phaseLimbs a k ph).2 : ℝ) / Real.sqrt 2)

theorem phaseVector_apply (a : ExactSpectrum) (k : Wavevector) (ph : Fin 2) :
    phaseVector a k ph = ((phaseLimbs a k ph).1 : ℝ) + ((phaseLimbs a k ph).2 : ℝ) / Real.sqrt 2 :=
  rfl

private theorem sqrt_two_square : Real.sqrt 2 * Real.sqrt 2 = 2 :=
  Real.mul_self_sqrt (by norm_num)

private theorem phase_reduce (a b : ℝ) :
    2 * b + 2 * a / Real.sqrt 2 = Real.sqrt 2 * (a + b * Real.sqrt 2) := by
  have sqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have inverse : 2 / Real.sqrt 2 = Real.sqrt 2 := (div_eq_iff sqrt_ne).2 sqrt_two_square.symm
  rw [show 2 * a / Real.sqrt 2 = (2 / Real.sqrt 2) * a by ring, inverse, mul_add,
    mul_left_comm (Real.sqrt 2) b, sqrt_two_square]
  ring

theorem phaseVector_cos (a : ExactSpectrum) (k : Wavevector) :
    phaseVector a k 0 = Real.sqrt 2 * (lift a k).re := by
  simp only [phaseVector_apply, phaseLimbs, if_true, Rat.cast_mul, Rat.cast_ofNat,
    GraphFlux.ExactSpectrum.lift_coeff, GraphFlux.ExactSpectrum.complexRadical_re,
    GraphFlux.ExactSpectrum.realRadical_apply]
  exact phase_reduce _ _

theorem phaseVector_sin (a : ExactSpectrum) (k : Wavevector) :
    phaseVector a k 1 = -(Real.sqrt 2 * (lift a k).im) := by
  simp only [phaseVector_apply, phaseLimbs, show (1 : Fin 2) ≠ 0 by decide, if_false,
    Rat.cast_mul, Rat.cast_ofNat,
    Rat.cast_neg, GraphFlux.ExactSpectrum.lift_coeff, GraphFlux.ExactSpectrum.complexRadical_im,
    GraphFlux.ExactSpectrum.realRadical_apply, neg_div]
  rw [← neg_add, phase_reduce]

def wavePair (a : ExactSpectrum) (k : Wavevector) : ExactSpectrum :=
  AddMonoidAlgebra.single k (a k) + AddMonoidAlgebra.single (-k) (a (-k))

theorem physical_wavePair (p : Parameters) {a : ExactSpectrum} (real : Spectrum.Hermitian (lift a))
    (k : Wavevector) (x : Horizontal) :
    Spectrum.physical p (lift (wavePair a k)) x = height k (phaseVector a k) (p.fundamental • x) := by
  rw [height_apply, phaseVector_cos, phaseVector_sin]
  have conjugate := (Spectrum.hermitian_iff _).mp real k
  have atNegative : GraphFlux.ExactSpectrum.complexRadical (a (-k)) = conj (lift a k) :=
    (GraphFlux.ExactSpectrum.lift_coeff a (-k)).symm.trans conjugate
  simp only [Spectrum.physical, Spectrum.denote, wavePair, map_add,
    GraphFlux.ExactSpectrum.lift_single, Spectrum.evaluate_single, Spectrum.phase_neg, Complex.add_re,
    ← GraphFlux.ExactSpectrum.lift_coeff a k, atNegative, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Spectrum.phase_re, Spectrum.phase_im]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem hermitian_coeff_nonzero {a : ExactSpectrum} (real : Spectrum.Hermitian (lift a))
    (k : Wavevector) : a (-k) ≠ 0 ↔ a k ≠ 0 := by
  have exactZero (l : Wavevector) : lift a l = 0 ↔ a l = 0 := by
    rw [GraphFlux.ExactSpectrum.lift_coeff, ← map_zero GraphFlux.ExactSpectrum.complexRadical]
    exact GraphFlux.ExactSpectrum.complexRadical_injective.eq_iff
  calc
    a (-k) ≠ 0 ↔ lift a (-k) ≠ 0 := (not_congr (exactZero (-k))).symm
    _ ↔ lift a k ≠ 0 := by rw [(Spectrum.hermitian_iff _).mp real k]; simp
    _ ↔ a k ≠ 0 := not_congr (exactZero k)

theorem eq_positivePairs {a : ExactSpectrum} (real : Spectrum.Hermitian (lift a))
    (zero : a 0 = 0) : a = ∑ k ∈ positiveSupport a, wavePair a k := by
  classical
  apply AddMonoidAlgebra.ext
  intro l
  have single (k : Wavevector) (v : GraphFlux.GaussianRadical) :
      (AddMonoidAlgebra.single k v : ExactSpectrum).coeff l = if k = l then v else 0 :=
    AddMonoidAlgebra.single_apply
  change a l = (∑ k ∈ positiveSupport a, wavePair a k).coeff l
  simp only [wavePair, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_add, Finsupp.finsetSum_apply,
    Finsupp.add_apply, single, neg_eq_iff_eq_neg, Finset.sum_add_distrib, Finset.sum_ite_eq', neg_neg]
  by_cases hz : a l = 0
  · simp [mem_positiveSupport, hz]
  · have nonzero : l ≠ 0 := fun h => hz (h ▸ zero)
    rcases positiveWave_or_neg l nonzero with positive | negative
    · simp [mem_positiveSupport, hz, positive, positiveWave_not_neg positive]
    · have notPositive : ¬ positiveWave l := by
        simpa only [neg_neg] using positiveWave_not_neg negative
      simp [mem_positiveSupport, hz, (hermitian_coeff_nonzero real l).2 hz, negative, notPositive]

theorem lift_restrict (a : ExactSpectrum) (keep : Wavevector → Prop) :
    lift (Spectrum.restrict a keep) = Spectrum.restrict (lift a) keep := by
  classical
  apply AddMonoidAlgebra.ext
  intro k
  by_cases hk : keep k <;> simp [hk]

def retainedSpectrum (c : Trajectory) : ExactSpectrum :=
  Spectrum.restrict (spectrum c) Spectrum.InCatalogue

def generatedSpectrum (c : Trajectory) : ExactSpectrum :=
  Spectrum.omitted (spectrum c)

def retainedField (c : Trajectory) : Horizontal → ℝ :=
  Spectrum.physical c.parameters (lift (retainedSpectrum c))

def generatedField (c : Trajectory) : Horizontal → ℝ :=
  Spectrum.physical c.parameters (lift (generatedSpectrum c))

theorem retainedField_add_generatedField (c : Trajectory) (x : Horizontal) :
    retainedField c x + generatedField c x = impulse c x := by
  rw [retainedField, generatedField, retainedSpectrum, generatedSpectrum, lift_restrict,
    GraphFlux.ExactSpectrum.lift_omitted, Spectrum.omitted, ← Spectrum.physical_add,
    Spectrum.restrict_add_compl, physical_spectrum]

def retainedPhaseLimbs (c : Trajectory) (m : Fin 3) (ph : Fin 2) : ℚ × ℚ :=
  phaseLimbs (spectrum c) (responseBand.frequency m).wavevector ph

def generatedWaves (c : Trajectory) : Finset Wavevector :=
  positiveSupport (generatedSpectrum c)

theorem generatedWave_positive {c : Trajectory} {k : Wavevector} (member : k ∈ generatedWaves c) :
    positiveWave k :=
  (mem_positiveSupport.1 member).2

theorem generatedWave_nonzero {c : Trajectory} {k : Wavevector} (member : k ∈ generatedWaves c) :
    k ≠ 0 :=
  positiveWave_nonzero (generatedWave_positive member)

theorem generatedWave_outsideCatalogue {c : Trajectory} {k : Wavevector}
    (member : k ∈ generatedWaves c) : ¬ Spectrum.InCatalogue k := by
  classical
  intro retained
  exact (mem_positiveSupport.1 member).1 (by simp [generatedSpectrum, Spectrum.omitted, retained])

private theorem wavePair_restrict (a : ExactSpectrum) (keep : Wavevector → Prop) (k : Wavevector)
    (pos : keep k) (neg : keep (-k)) : wavePair (Spectrum.restrict a keep) k = wavePair a k := by
  classical
  simp [wavePair, pos, neg]

private theorem physical_pairs (p : Parameters) {a b : ExactSpectrum} (real : Spectrum.Hermitian (lift b))
    {W : Finset Wavevector} (decomposition : a = ∑ k ∈ W, wavePair b k) (x : Horizontal) :
    Spectrum.physical p (lift a) x = ∑ k ∈ W, height k (phaseVector b k) (p.fundamental • x) := by
  rw [decomposition]
  change Complex.reAddGroupHom (value (p.fundamental • x) (∑ k ∈ W, wavePair b k)) = _
  simp only [map_sum]
  exact Finset.sum_congr rfl fun k _ => physical_wavePair p real k x

theorem generatedField_eq_phase (c : Trajectory) (x : Horizontal) :
    generatedField c x =
      ∑ k ∈ generatedWaves c, height k (phaseVector (spectrum c) k) (c.parameters.fundamental • x) := by
  apply physical_pairs _ (spectrum_hermitian c)
  have real : Spectrum.Hermitian (lift (generatedSpectrum c)) := by
    rw [generatedSpectrum, GraphFlux.ExactSpectrum.lift_omitted]
    exact (spectrum_hermitian c).omitted
  have zero : generatedSpectrum c 0 = 0 := by
    simp [generatedSpectrum, Spectrum.omitted, spectrum_dc_zero]
  conv_lhs => rw [eq_positivePairs real zero]
  apply Finset.sum_congr rfl
  intro k hk
  have outside := generatedWave_outsideCatalogue hk
  exact wavePair_restrict _ _ _ outside (fun h => outside ((Spectrum.inCatalogue_neg k).1 h))

private theorem catalogue_positive (m : Fin 3) : positiveWave (responseBand.frequency m).wavevector := by
  fin_cases m <;> norm_num [positiveWave, catalogue_words]

theorem retainedField_eq_phase (c : Trajectory) (x : Horizontal) :
    retainedField c x = physicalHeight c.parameters
      (fun m => phaseVector (spectrum c) (responseBand.frequency m).wavevector) x := by
  classical
  let W := (Finset.univ : Finset (Fin 3)).image (fun m => (responseBand.frequency m).wavevector)
  have real : Spectrum.Hermitian (lift (retainedSpectrum c)) := by
    rw [retainedSpectrum, lift_restrict]
    exact (spectrum_hermitian c).restrict _ Spectrum.inCatalogue_neg
  have zero : retainedSpectrum c 0 = 0 := by simp [retainedSpectrum]
  have subset : positiveSupport (retainedSpectrum c) ⊆ W := by
    intro k hk
    obtain ⟨nonzero, positive⟩ := mem_positiveSupport.1 hk
    have catalog : Spectrum.InCatalogue k := by
      by_contra outside
      exact nonzero (by simp [retainedSpectrum, outside])
    obtain ⟨m, rfl | hm⟩ := catalog
    · exact Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩
    · exact (positiveWave_not_neg (catalogue_positive m) (hm ▸ positive)).elim
  have pair_eq (k : Wavevector) (hk : k ∈ W) :
      wavePair (retainedSpectrum c) k = wavePair (spectrum c) k := by
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hk
    exact wavePair_restrict _ _ _ ⟨m, Or.inl rfl⟩ ⟨m, Or.inr rfl⟩
  have decomposition : retainedSpectrum c = ∑ k ∈ W, wavePair (spectrum c) k := by
    conv_lhs => rw [eq_positivePairs real zero]
    rw [← Finset.sum_congr rfl pair_eq]
    apply Finset.sum_subset subset
    intro k hk absent
    have positive : positiveWave k := by
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hk
      exact catalogue_positive m
    have hk₀ : retainedSpectrum c k = 0 := by
      by_contra nonzero
      exact absent (mem_positiveSupport.2 ⟨nonzero, positive⟩)
    have hkn : retainedSpectrum c (-k) = 0 := by
      by_contra nonzero
      exact (hermitian_coeff_nonzero real k).1 nonzero hk₀
    simp only [wavePair, hk₀, hkn, AddMonoidAlgebra.single_zero, add_zero]
  have distinct : Function.Injective (fun m : Fin 3 => (responseBand.frequency m).wavevector) :=
    responseBand.distinct
  rw [retainedField, physical_pairs _ (spectrum_hermitian c) decomposition]
  rw [Finset.sum_image (fun _ _ _ _ same => distinct same)]
  rfl

end
end Navier.FreeSurfaceResponseCurl.GraphHeightUpdate
