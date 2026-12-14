import Navier.Semantics.FreeSurfaceHorizontalRealization
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-! Finite Fourier spectra on the signed integer lattice. Multiplication is
convolution over all wavevectors, including the constant mode. -/

namespace Navier.FreeSurfaceResponseCurl.GraphFlux

open Navier.Semantics.FreeSurfaceHorizontalRealization
open scoped BigOperators ComplexConjugate

set_option autoImplicit false
set_option warningAsError true

noncomputable section

abbrev Spectrum := AddMonoidAlgebra ℂ Wavevector

namespace Spectrum

def phase (k : Wavevector) (x : Horizontal) : ℂ :=
  Complex.exp ((angle k x : ℂ) * Complex.I)

@[simp] theorem phase_re (k : Wavevector) (x : Horizontal) :
    (phase k x).re = Real.cos (angle k x) :=
  Complex.exp_ofReal_mul_I_re _

@[simp] theorem phase_im (k : Wavevector) (x : Horizontal) :
    (phase k x).im = Real.sin (angle k x) :=
  Complex.exp_ofReal_mul_I_im _

@[simp] theorem phase_zero (x : Horizontal) : phase 0 x = 1 := by
  simp [phase, angle]

private theorem angle_neg (k : Wavevector) (x : Horizontal) :
    angle (-k) x = -angle k x := by
  simp only [angle, Pi.neg_apply, Int.cast_neg, neg_mul, neg_add]

@[simp] theorem phase_neg (k : Wavevector) (x : Horizontal) :
    phase (-k) x = conj (phase k x) := by
  apply Complex.ext
  · simp [angle_neg]
  · simp [angle_neg]

private def character (x : Horizontal) : Multiplicative Wavevector →* ℂ where
  toFun k := phase k.toAdd x
  map_one' := phase_zero x
  map_mul' k l := by
    change phase (k.toAdd + l.toAdd) x = phase k.toAdd x * phase l.toAdd x
    rw [phase, phase, phase, angle_add, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- Evaluating the finite sum is a ring map, so exact convolution synthesizes
pointwise products even when several pairs add to the same wavevector. -/
def evaluate (x : Horizontal) : Spectrum →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id ℂ) (character x) (fun _ _ => mul_comm _ _)

@[simp] theorem evaluate_single (k : Wavevector) (c : ℂ) (x : Horizontal) :
    evaluate x (AddMonoidAlgebra.single k c) = c * phase k x := by
  simp [evaluate, character]

/-- The coefficient at `m` receives every pair of signed input waves adding to
`m`, independent of how a sparse associative map organizes that sum. -/
theorem convolution_coeff (a b : Spectrum) (m : Wavevector) :
    (a * b) m = ∑ k ∈ a.support, ∑ l ∈ b.support, if k + l = m then a k * b l else 0 := by
  classical
  exact AddMonoidAlgebra.mul_apply a b m

private def negWaves : Wavevector ≃+ Wavevector where
  toFun k := -k
  invFun k := -k
  left_inv := neg_neg
  right_inv := neg_neg
  map_add' := neg_add

/-- Conjugation of a Fourier sum reverses the wavevector and conjugates its
coefficient. -/
def conjugate : Spectrum →+* Spectrum :=
  (AddMonoidAlgebra.mapDomainRingEquiv ℂ negWaves).toRingHom.comp
    (AddMonoidAlgebra.mapRingHom Wavevector (starRingEnd ℂ))

@[simp] theorem conjugate_coeff (a : Spectrum) (k : Wavevector) :
    conjugate a k = conj (a (-k)) := by
  simp [conjugate, negWaves]

@[simp] theorem conjugate_single (k : Wavevector) (c : ℂ) :
    conjugate (AddMonoidAlgebra.single k c) = AddMonoidAlgebra.single (-k) (conj c) := by
  simp [conjugate, negWaves]

@[simp] theorem evaluate_conjugate (a : Spectrum) (x : Horizontal) :
    evaluate x (conjugate a) = conj (evaluate x a) := by
  have same : (evaluate x).comp conjugate = (starRingEnd ℂ).comp (evaluate x) := by
    apply AddMonoidAlgebra.ringHom_ext <;> intro t <;> simp
  exact RingHom.congr_fun same a

/-- The real part of the Fourier sum in radian coordinates. -/
def denote (a : Spectrum) (x : Horizontal) : ℝ := (evaluate x a).re

/-- Both signs are stored. A real spectrum is fixed by Fourier conjugation. -/
def Hermitian (a : Spectrum) : Prop := conjugate a = a

theorem hermitian_iff (a : Spectrum) : Hermitian a ↔ ∀ k, a (-k) = conj (a k) := by
  constructor
  · intro h k
    have same := congrArg (fun s : Spectrum => s (-k)) h
    simpa using same.symm
  · intro h
    apply AddMonoidAlgebra.ext
    intro k
    rw [conjugate_coeff, h, starRingEnd_self_apply]

theorem Hermitian.ofReal_denote {a : Spectrum} (ha : Hermitian a) (x : Horizontal) :
    (denote a x : ℂ) = evaluate x a := by
  rw [denote, ← Complex.conj_eq_iff_re, ← evaluate_conjugate, ha]

theorem Hermitian.zero_mode_real {a : Spectrum} (ha : Hermitian a) :
    ((a 0).re : ℂ) = a 0 := by
  rw [← Complex.conj_eq_iff_re]
  simpa using ((hermitian_iff a).mp ha 0).symm

end Spectrum

end
end Navier.FreeSurfaceResponseCurl.GraphFlux
