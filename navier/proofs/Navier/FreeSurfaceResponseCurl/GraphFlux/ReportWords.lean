import Navier.FreeSurfaceResponseCurl.GraphFlux.Source
import Navier.FreeSurfaceResponseCurl.GraphFlux.Rounding

/-! Integer row accumulation and directed dyadic enclosures. The conditional
interface checks signed spectral coefficients before reducing them to powers. -/

namespace Navier.FreeSurfaceResponseCurl.GraphFlux

open Navier.FreeSurfaceResponse
open Navier.FreeSurfaceResponseDetail (Receipt)
open Navier.FreeSurfaceResponseVerticalEnstrophy (AdmittedParameters originalParameters)
open Navier.Semantics.FreeSurfaceHorizontalRealization
open Transport.Source (Endpoint endpointVelocity)
open ExactSpectrum (decodeLimbs realRadical)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section

/-- The rational and √2 Gaussian integer parts, each stored real then imaginary. -/
abbrev CoefficientNumerators := (ℤ × ℤ) × (ℤ × ℤ)

structure IntegerSpectrum where
  denominator : ℤ
  denominator_pos : 0 < denominator
  coefficients : Wavevector →₀ CoefficientNumerators

namespace IntegerSpectrum

def coefficient (s : IntegerSpectrum) (k : Wavevector) : GaussianRadical :=
  let c := s.coefficients k
  ⟨decodeLimbs c.1.1 c.2.1 s.denominator, decodeLimbs c.1.2 c.2.2 s.denominator⟩

/-- Check each row in the union of supports. The check rejects invented or
omitted nonzero waves and permits any positive common denominator. -/
def Matches (s : IntegerSpectrum) (reference : ExactSpectrum) : Prop := by
  classical
  exact ∀ k ∈ s.coefficients.support ∪ reference.support, s.coefficient k = reference k

private def squaredNumerators (z : CoefficientNumerators) : ℤ × ℤ :=
  let ⟨⟨a, b⟩, ⟨c, d⟩⟩ := z
  (a * a + b * b + 2 * (c * c + d * d), 2 * (a * c + b * d))

def powerNumerators (s : IntegerSpectrum) : ℤ × ℤ :=
  ∑ k ∈ s.coefficients.support, squaredNumerators (s.coefficients k)

private def decodePair (d : ℤ) : (ℤ × ℤ) →+ Radical where
  toFun n := decodeLimbs n.1 n.2 d
  map_zero' := by apply QuadraticAlgebra.ext <;> simp [decodeLimbs]
  map_add' a b := by
    apply QuadraticAlgebra.ext <;>
      simp [decodeLimbs, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, add_div]

private theorem decode_squaredNumerators (s : IntegerSpectrum) (k : Wavevector) :
    decodePair (s.denominator * s.denominator) (squaredNumerators (s.coefficients k)) =
      (s.coefficient k).re ^ 2 + (s.coefficient k).im ^ 2 := by
  have hn : (s.denominator : ℚ) ≠ 0 := by exact_mod_cast s.denominator_pos.ne'
  generalize he : s.coefficients k = z
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := z
  apply QuadraticAlgebra.ext <;>
    simp [decodePair, squaredNumerators, coefficient, he, decodeLimbs, pow_two,
      QuadraticAlgebra.re_add, QuadraticAlgebra.im_add] <;>
    field_simp [hn] <;> ring

theorem decode_powerNumerators (s : IntegerSpectrum) {reference : ExactSpectrum}
    (check : s.Matches reference) :
    decodeLimbs s.powerNumerators.1 s.powerNumerators.2 (s.denominator * s.denominator) =
      ExactSpectrum.power reference := by
  classical
  change decodePair (s.denominator * s.denominator) s.powerNumerators = _
  rw [powerNumerators, map_sum]
  simp_rw [decode_squaredNumerators]
  let domain := s.coefficients.support ∪ reference.support
  calc
    _ = ∑ k ∈ domain, ((s.coefficient k).re ^ 2 + (s.coefficient k).im ^ 2) := by
      apply Finset.sum_subset Finset.subset_union_left
      intro k _ hk
      have hz : s.coefficients k = 0 := Finsupp.notMem_support_iff.1 hk
      simp [coefficient, hz, decodeLimbs]
      change (0 : Radical) ^ 2 + 0 ^ 2 = 0
      norm_num
    _ = ∑ k ∈ domain, ((reference k).re ^ 2 + (reference k).im ^ 2) := by
      exact Finset.sum_congr rfl fun k hk => by rw [check k hk]
    _ = ExactSpectrum.power reference := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro k _ hk
      have hz : reference k = 0 := Finsupp.notMem_support_iff.1 hk
      simp [hz]

def lowerWord (s : IntegerSpectrum) : ℤ :=
  q96Lower s.powerNumerators.1 s.powerNumerators.2 (s.denominator * s.denominator)

def upperWord (s : IntegerSpectrum) : ℤ :=
  q96Upper s.powerNumerators.1 s.powerNumerators.2 (s.denominator * s.denominator)

def Encloses (s : IntegerSpectrum) (v : ℝ) : Prop :=
  (s.lowerWord : ℝ) / 2 ^ 96 ≤ v ∧ v ≤ (s.upperWord : ℝ) / 2 ^ 96

theorem encloses_spectralPower (s : IntegerSpectrum) {reference : ExactSpectrum}
    (check : s.Matches reference) : s.Encloses (realRadical (ExactSpectrum.power reference)) := by
  rw [← s.decode_powerNumerators check, ExactSpectrum.realRadical_decodeLimbs]
  exact q96_encloses _ _ _ (mul_pos s.denominator_pos s.denominator_pos)

end IntegerSpectrum

/-- The three directed Q96 bounds enclose physical mean squares when the
integer signed rows match the exact convolutions of the endpoint operands. -/
theorem successful_source_q96_enclosures {receipt : Receipt} (endpoint : Endpoint receipt)
    (admitted : AdmittedParameters receipt) (durationPositive : PositiveWord receipt.duration.bits.val)
    (correction outside remainder : IntegerSpectrum)
    (correctionChecked : let o := sourceOperands receipt; correction.Matches (o.full - o.flat))
    (outsideChecked : let o := sourceOperands receipt; outside.Matches (Spectrum.omitted o.full))
    (remainderChecked : let o := sourceOperands receipt; remainder.Matches (o.full - (o.flat + o.variation))) :
    let p := originalParameters receipt admitted
    let o := sourceOperands receipt
    let η := Continuation.resetGraph p (Continuation.sourceBase receipt)
    let f := graphFlux (endpointVelocity admitted) η
    let f₀ := graphFlux (endpointVelocity admitted) 0
    let q := firstVariation (endpointVelocity admitted) η
    correction.Encloses (normalizedMean p (fun x => (f x - f₀ x) ^ 2)) ∧
    outside.Encloses (normalizedMean p (fun x => (f x - o.retainedField p x) ^ 2)) ∧
    remainder.Encloses (normalizedMean p (fun x => (f x - (f₀ x + q x)) ^ 2)) := by
  dsimp only at *
  obtain ⟨h₁, h₂, h₃⟩ := successful_source_mean_squares endpoint admitted durationPositive
  rw [← h₁, ← h₂, ← h₃]
  exact ⟨correction.encloses_spectralPower correctionChecked,
    outside.encloses_spectralPower outsideChecked, remainder.encloses_spectralPower remainderChecked⟩

end
end Navier.FreeSurfaceResponseCurl.GraphFlux
