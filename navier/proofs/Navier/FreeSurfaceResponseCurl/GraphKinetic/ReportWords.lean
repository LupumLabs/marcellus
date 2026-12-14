import Navier.FreeSurfaceResponseCurl.GraphKinetic.Contraction
import Navier.FreeSurfaceResponseCurl.GraphKinetic.SpectrumDepth

/-! The exact sum of weighted native contractions and its signed Q96 words. -/

namespace Navier.FreeSurfaceResponseCurl.GraphKinetic

open GraphFlux (ExactSpectrum GaussianRadical IntegerSpectrum Radical q96Lower q96Upper q96_encloses)
open GraphFlux.ExactSpectrum (decodeLimbs rational realRadical realRadical_decodeLimbs)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

def constantMean : ExactSpectrum →+ Radical where
  toFun := constantCoefficient
  map_zero' := rfl
  map_add' _ _ := rfl

structure WeightedPair (α : Type) where
  weight : ℚ
  left : α
  right : α

namespace WeightedPair

def Matches (a : WeightedPair IntegerSpectrum) (b : WeightedPair ExactSpectrum) : Prop :=
  a.weight = b.weight ∧ a.left.Matches b.left ∧ a.right.Matches b.right

def accumulate (a : WeightedPair IntegerSpectrum) : Radical :=
  algebraMap ℚ Radical a.weight * oppositeMean a.left a.right

def spectrum (a : WeightedPair ExactSpectrum) : ExactSpectrum :=
  rational a.weight * a.left * a.right

theorem accumulate_eq (a : WeightedPair IntegerSpectrum) (b : WeightedPair ExactSpectrum)
    (checked : a.Matches b) : a.accumulate = constantMean b.spectrum := by
  rw [accumulate, checked.1, oppositeMean_eq _ _ checked.2.1 checked.2.2]
  unfold spectrum
  rw [mul_assoc]
  change _ = (((AddMonoidAlgebra.single 0
    (algebraMap Radical GaussianRadical (algebraMap ℚ Radical b.weight)) : ExactSpectrum) *
      (b.left * b.right)) 0).re
  rw [AddMonoidAlgebra.single_zero_mul_apply]
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im]
  ring

end WeightedPair

def accumulatePairs (pairs : List (WeightedPair IntegerSpectrum)) : Radical :=
  (pairs.map WeightedPair.accumulate).sum

def spectraOfPairs (pairs : List (WeightedPair ExactSpectrum)) : ExactSpectrum :=
  (pairs.map WeightedPair.spectrum).sum

theorem accumulatePairs_eq {native : List (WeightedPair IntegerSpectrum)}
    {reference : List (WeightedPair ExactSpectrum)}
    (checked : List.Forall₂ WeightedPair.Matches native reference) :
    accumulatePairs native = constantMean (spectraOfPairs reference) := by
  induction checked with
  | nil => simp [accumulatePairs, spectraOfPairs]
  | cons row _ ih =>
    simpa only [accumulatePairs, spectraOfPairs, List.map_cons, List.sum_cons, map_add,
      WeightedPair.accumulate_eq _ _ row] using
        congrArg (fun value => constantMean (WeightedPair.spectrum _) + value) ih

structure SignedWords where
  lower : ℤ
  upper : ℤ

def SignedWords.Encloses (words : SignedWords) (value : ℝ) : Prop :=
  (words.lower : ℝ) / 2 ^ 96 ≤ value ∧ value ≤ (words.upper : ℝ) / 2 ^ 96

private def alignedNumerator (q : ℚ) (denominator : ℕ) : ℤ :=
  q.num * ((denominator / q.den : ℕ) : ℤ)

private theorem alignedNumerator_decode (q : ℚ) (d : ℕ) (hd : 0 < d)
    (divides : q.den ∣ d) : (alignedNumerator q d : ℚ) / (d : ℚ) = q := by
  have denominator : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have common : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have aligned : ((d / q.den : ℕ) : ℚ) * (q.den : ℚ) = (d : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel divides
  calc
    _ = (q.num : ℚ) / (q.den : ℚ) := by
      apply (div_eq_div_iff common denominator).2
      simp only [alignedNumerator, Int.cast_mul, Int.cast_natCast, mul_assoc, aligned]
    _ = q := q.num_div_den

/-- The report aligns the two canonical rational parts with their least
common denominator before invoking the signed integer rounder. -/
def signedWords (mean : Radical) : SignedWords :=
  let d := Nat.lcm mean.re.den mean.im.den
  let a := alignedNumerator mean.re d
  let b := alignedNumerator mean.im d
  ⟨q96Lower a b d, q96Upper a b d⟩

theorem signedWords_encloses (mean : Radical) : (signedWords mean).Encloses (realRadical mean) := by
  let d := Nat.lcm mean.re.den mean.im.den
  have dp : 0 < d := Nat.lcm_pos mean.re.den_pos mean.im.den_pos
  have decoded : decodeLimbs (alignedNumerator mean.re d) (alignedNumerator mean.im d) d = mean := by
    apply QuadraticAlgebra.ext
    · simpa only [decodeLimbs, Int.cast_natCast] using
        alignedNumerator_decode mean.re d dp (Nat.dvd_lcm_left _ _)
    · simpa only [decodeLimbs, Int.cast_natCast] using
        alignedNumerator_decode mean.im d dp (Nat.dvd_lcm_right _ _)
  rw [← decoded, realRadical_decodeLimbs]
  rw [decoded]
  exact q96_encloses _ _ _ (by exact_mod_cast dp)

end
end Navier.FreeSurfaceResponseCurl.GraphKinetic
