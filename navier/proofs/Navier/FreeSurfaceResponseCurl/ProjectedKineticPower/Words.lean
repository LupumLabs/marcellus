import Navier.FreeSurfaceResponseCurl.GraphKinetic.ReportWords
import Navier.KineticPowerSource.Meaning

/-! Directed conversion from exact radical accumulators to signed picowatt
intervals and an integer cap on the product of the omitted RMS values. -/

namespace Navier.FreeSurfaceResponseCurl.ProjectedKineticPower

open GraphFlux (Radical)
open GraphFlux.ExactSpectrum (realRadical)
open GraphKinetic (SignedWords signedWords signedWords_encloses)
open NavierKineticPowerSource (wattsPerSquareMetre)

set_option autoImplicit false
set_option warningAsError true

noncomputable section

private def floorQ96 (word : ℤ) : ℤ := word / 2 ^ 96

private def ceilQ96 (word : ℤ) : ℤ := -floorQ96 (-word)

private theorem floorQ96_le (word : ℤ) : (floorQ96 word : ℝ) ≤ (word : ℝ) / 2 ^ 96 := by
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 96)).2
  exact_mod_cast Int.ediv_mul_le word (by norm_num : (2 : ℤ) ^ 96 ≠ 0)

private theorem le_ceilQ96 (word : ℤ) : (word : ℝ) / 2 ^ 96 ≤ (ceilQ96 word : ℝ) := by
  simpa only [ceilQ96, Int.cast_neg, neg_div, neg_neg] using neg_le_neg (floorQ96_le (-word))

/-- The scaled radical is rounded out to Q96, then rounded out to integer
picowatts per square metre. Integer division floors even negative words. -/
def signedPicowattWords (mean : Radical) : SignedWords :=
  let words := signedWords ((1000000000000 : Radical) * mean)
  ⟨floorQ96 words.lower, ceilQ96 words.upper⟩

theorem signedPicowattWords_encloses (mean : Radical) :
    let words := signedPicowattWords mean
    wattsPerSquareMetre words.lower ≤ realRadical mean ∧
      realRadical mean ≤ wattsPerSquareMetre words.upper := by
  let q96 := signedWords ((1000000000000 : Radical) * mean)
  have enclosure : q96.Encloses (1000000000000 * realRadical mean) := by
    simpa only [q96, map_mul, map_ofNat] using signedWords_encloses ((1000000000000 : Radical) * mean)
  change wattsPerSquareMetre (floorQ96 q96.lower) ≤ realRadical mean ∧
    realRadical mean ≤ wattsPerSquareMetre (ceilQ96 q96.upper)
  unfold wattsPerSquareMetre
  have scale : (0 : ℝ) < 1000000000000 := by norm_num
  rw [div_le_iff₀ scale, le_div_iff₀ scale, mul_comm (realRadical mean)]
  exact ⟨(floorQ96_le _).trans enclosure.1, enclosure.2.trans (le_ceilQ96 _)⟩

private def ceilSqrt (n : ℕ) : ℕ :=
  let root := n.sqrt
  if root ^ 2 = n then root else root + 1

private theorem le_ceilSqrt_sq (n : ℕ) : n ≤ ceilSqrt n ^ 2 := by
  change n ≤ (if n.sqrt ^ 2 = n then n.sqrt else n.sqrt + 1) ^ 2
  split_ifs with exactSquare
  · exact exactSquare.ge
  · exact (Nat.lt_succ_sqrt' n).le

/-- The upper Q96 word of the scaled product of the mean squares is rounded
up to an integer. An integer square root rounded up yields a picowatt cap. -/
def rmsCapWord (kineticSquare fluxSquare : Radical) : ℤ :=
  let q96 := signedWords ((1000000000000 : Radical) ^ 2 * (kineticSquare * fluxSquare))
  ceilSqrt (ceilQ96 q96.upper).toNat

theorem rmsCapWord_bounds (kineticSquare fluxSquare : Radical)
    (nonnegativeK : 0 ≤ realRadical kineticSquare) (nonnegativeQ : 0 ≤ realRadical fluxSquare) :
    Real.sqrt (realRadical kineticSquare) * Real.sqrt (realRadical fluxSquare) ≤
      wattsPerSquareMetre (rmsCapWord kineticSquare fluxSquare) := by
  let scaled := (1000000000000 : Radical) ^ 2 * (kineticSquare * fluxSquare)
  let q96 := signedWords scaled
  let upper := ceilQ96 q96.upper
  have enclosure := (signedWords_encloses scaled).2.trans (le_ceilQ96 q96.upper)
  have productBound : (1000000000000 : ℝ) ^ 2 * (realRadical kineticSquare * realRadical fluxSquare) ≤
      (upper : ℝ) := by
    simpa only [scaled, map_mul, map_pow, map_ofNat] using enclosure
  have upperNonnegative : 0 ≤ upper := by
    exact_mod_cast (mul_nonneg (sq_nonneg (1000000000000 : ℝ))
      (mul_nonneg nonnegativeK nonnegativeQ)).trans productBound
  have castUpper : (upper.toNat : ℝ) = (upper : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg upperNonnegative
  have squareCap : (upper : ℝ) ≤ (rmsCapWord kineticSquare fluxSquare : ℝ) ^ 2 := by
    rw [← castUpper]
    change (upper.toNat : ℝ) ≤ (↑(↑(ceilSqrt upper.toNat) : ℤ) : ℝ) ^ 2
    rw [Int.cast_natCast]
    exact_mod_cast le_ceilSqrt_sq upper.toNat
  have squareProduct :
      (Real.sqrt (realRadical kineticSquare) * Real.sqrt (realRadical fluxSquare) * 1000000000000) ^ 2 =
        (1000000000000 : ℝ) ^ 2 * (realRadical kineticSquare * realRadical fluxSquare) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt nonnegativeK, Real.sq_sqrt nonnegativeQ, mul_comm]
  have capNonnegative : 0 ≤ (rmsCapWord kineticSquare fluxSquare : ℝ) := by
    change 0 ≤ (↑(↑(ceilSqrt upper.toNat) : ℤ) : ℝ)
    positivity
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000)).2
  apply (sq_le_sq₀ (by positivity) capNonnegative).1
  rw [squareProduct]
  exact productBound.trans squareCap

end
end Navier.FreeSurfaceResponseCurl.ProjectedKineticPower
