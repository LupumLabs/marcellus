import Navier.FreeSurfaceResponse.Readout
import Navier.FreeSurfaceResponseCurl.GraphFlux.Fourier

/-! Parseval on the normalized physical patch for finite signed spectra. -/

namespace Navier.FreeSurfaceResponseCurl.GraphFlux.Spectrum

open Navier.FreeSurfaceResponse
open Navier.Semantics.FreeSurfaceHorizontalRealization
open scoped BigOperators ComplexConjugate

set_option autoImplicit false
set_option warningAsError true

noncomputable section

@[simp] theorem denote_zero : denote (0 : Spectrum) = 0 := by
  funext x
  simp [denote]

@[simp] theorem denote_add (a b : Spectrum) (x : Horizontal) :
    denote (a + b) x = denote a x + denote b x := by
  simp [denote]

@[simp] theorem denote_sub (a b : Spectrum) (x : Horizontal) :
    denote (a - b) x = denote a x - denote b x := by
  simp [denote]

private theorem denote_single_eq (k : Wavevector) (c : ℂ) :
    denote (AddMonoidAlgebra.single k c) =
      c.re • (fun x => Real.cos (angle k x)) + (-c.im) • (fun x => Real.sin (angle k x)) := by
  funext x
  simp [denote, Complex.mul_re, sub_eq_add_neg]

private theorem cos_continuous (k : Wavevector) :
    Continuous (fun x => Real.cos (angle k x)) := by
  unfold angle
  fun_prop

private theorem sin_continuous (k : Wavevector) :
    Continuous (fun x => Real.sin (angle k x)) := by
  unfold angle
  fun_prop

@[fun_prop] theorem denote_continuous (a : Spectrum) : Continuous (denote a) := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => rw [denote_zero]; exact continuous_const
  | add a b ha hb => exact ha.add hb |>.congr (fun x => (denote_add a b x).symm)
  | single k c =>
    rw [denote_single_eq]
    exact ((cos_continuous k).const_mul c.re).add ((sin_continuous k).const_mul (-c.im))

/-- Averaging removes every signed wave except the constant coefficient. -/
theorem patchMean_denote (a : Spectrum) : patchMean (denote a) = (a 0).re := by
  classical
  induction a using AddMonoidAlgebra.induction_linear with
  | zero =>
    change patchMean (denote 0) = (0 : ℂ).re
    rw [denote_zero]
    exact patchMean_const 0
  | add a b ha hb =>
    rw [show denote (a + b) = denote a + denote b by funext x; exact denote_add a b x,
      patchMean_add (denote_continuous a) (denote_continuous b), ha, hb]
    exact (Complex.add_re (a 0) (b 0)).symm
  | single k c =>
    have hc : Continuous (c.re • (fun x => Real.cos (angle k x))) :=
      (cos_continuous k).const_mul c.re
    have hs : Continuous ((-c.im) • (fun x => Real.sin (angle k x))) :=
      (sin_continuous k).const_mul (-c.im)
    rw [denote_single_eq, patchMean_add hc hs, patchMean_smul, patchMean_smul,
      patchMean_cos, patchMean_sin]
    by_cases hk : k = 0 <;> simp [hk]

/-- Positive and negative waves each contribute their own squared magnitude.
The zero wave contributes once. -/
def power (a : Spectrum) : ℝ :=
  ∑ k ∈ a.support, Complex.normSq (a k)

theorem Hermitian.normSq_neg {a : Spectrum} (ha : Hermitian a) (k : Wavevector) :
    Complex.normSq (a (-k)) = Complex.normSq (a k) := by
  rw [(hermitian_iff a).mp ha k, Complex.normSq_conj]

theorem power_nonneg (a : Spectrum) : 0 ≤ power a :=
  Finset.sum_nonneg fun k _ => Complex.normSq_nonneg (a k)

theorem power_eq_zero_iff (a : Spectrum) : power a = 0 ↔ a = 0 := by
  classical
  constructor
  · intro zero
    apply AddMonoidAlgebra.ext
    intro k
    change a k = (0 : ℂ)
    by_contra nonzero
    have mem : k ∈ a.support := Finsupp.mem_support_iff.2 nonzero
    have := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ a.support) => Complex.normSq_nonneg (a j))).mp zero k mem
    exact nonzero (by simpa using this)
  · rintro rfl
    change (∑ k ∈ (0 : Wavevector →₀ ℂ).support, Complex.normSq ((0 : Spectrum) k)) = 0
    simp

theorem patchMean_complex_cross (a b : Spectrum) :
    patchMean (fun x => (evaluate x a * conj (evaluate x b)).re) =
      ∑ k ∈ a.support, (a k * conj (b k)).re := by
  have field : (fun x => (evaluate x a * conj (evaluate x b)).re) =
      denote (a * conjugate b) := by funext x; simp [denote]
  rw [field, patchMean_denote, AddMonoidAlgebra.mul_apply_left]
  change Complex.reAddGroupHom (∑ k ∈ a.support, a k * conjugate b (-k + 0)) = _
  rw [map_sum]
  simp

theorem patchMean_normSq (a : Spectrum) :
    patchMean (fun x => Complex.normSq (evaluate x a)) = power a := by
  simpa only [Complex.mul_conj, Complex.ofReal_re, power] using patchMean_complex_cross a a

theorem evaluate_ext {a b : Spectrum} (same : ∀ x, evaluate x a = evaluate x b) :
    a = b := by
  apply sub_eq_zero.mp
  rw [← power_eq_zero_iff, ← patchMean_normSq]
  simp only [map_sub, same, sub_self, Complex.normSq_zero, patchMean_const]

theorem Hermitian.of_real {a : Spectrum} {f : Horizontal → ℝ}
    (real : ∀ x, evaluate x a = (f x : ℂ)) : Hermitian a := by
  apply evaluate_ext
  intro x
  simp [real]

theorem patchMean_cross {a b : Spectrum} (ha : Hermitian a) (hb : Hermitian b) :
    patchMean (fun x => denote a x * denote b x) =
      ∑ k ∈ a.support, (a k * conj (b k)).re := by
  rw [← patchMean_complex_cross]
  congr 1
  funext x
  rw [← ha.ofReal_denote, ← hb.ofReal_denote]
  simp [← Complex.ofReal_mul]

theorem patchMean_square {a : Spectrum} (ha : Hermitian a) :
    patchMean (fun x => denote a x ^ 2) = power a := by
  simp only [pow_two, patchMean_cross ha ha, Complex.mul_conj, Complex.ofReal_re, power]

/-- Radian synthesis on a patch whose coordinates are in physical metres. -/
def physical (p : Parameters) (a : Spectrum) (x : Horizontal) : ℝ :=
  denote a (p.fundamental • x)

theorem normalizedMean_physical (p : Parameters) (a : Spectrum) :
    normalizedMean p (physical p a) = (a 0).re := by
  simpa only [normalizedMean, physical, smul_smul, mul_inv_cancel₀ p.fundamental_pos.ne',
    one_smul] using patchMean_denote a

@[simp] theorem physical_add (p : Parameters) (a b : Spectrum) (x : Horizontal) :
    physical p (a + b) x = physical p a x + physical p b x :=
  denote_add a b _

@[simp] theorem physical_sub (p : Parameters) (a b : Spectrum) (x : Horizontal) :
    physical p (a - b) x = physical p a x - physical p b x :=
  denote_sub a b _

theorem normalizedMean_cross (p : Parameters) {a b : Spectrum}
    (ha : Hermitian a) (hb : Hermitian b) :
    normalizedMean p (fun x => physical p a x * physical p b x) =
      ∑ k ∈ a.support, (a k * conj (b k)).re := by
  simpa only [normalizedMean, physical, smul_smul, mul_inv_cancel₀ p.fundamental_pos.ne',
    one_smul] using patchMean_cross ha hb

theorem normalizedMean_square (p : Parameters) {a : Spectrum} (ha : Hermitian a) :
    normalizedMean p (fun x => physical p a x ^ 2) = power a := by
  simpa only [normalizedMean, physical, smul_smul, mul_inv_cancel₀ p.fundamental_pos.ne',
    one_smul] using patchMean_square ha

end
end Navier.FreeSurfaceResponseCurl.GraphFlux.Spectrum
