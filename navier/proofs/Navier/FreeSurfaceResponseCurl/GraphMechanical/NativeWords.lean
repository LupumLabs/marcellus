import Navier.FreeSurfaceResponseCurl.GraphMechanical.Enclosure
import Navier.FreeSurfaceResponseCurl.GraphKinetic.ReportWords

/-! Compute physical remainder shifts from the native Gaussian integer
limbs, then apply signed Q96 rounding to the shifted exact radical means. -/

namespace Navier.FreeSurfaceResponseCurl.GraphMechanical

open Navier.Semantics.FreeSurfaceHorizontalRealization (Wavevector)
open GraphFlux (CoefficientNumerators ExactSpectrum IntegerSpectrum Radical)
open GraphFlux.ExactSpectrum (decodeLimbs realRadical realRadical_apply)
open GraphKinetic (SignedWords signedWords signedWords_encloses)
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

/-- The absolute sum of both Gaussian limbs with √2 bounded by 2. -/
def limbMass (z : CoefficientNumerators) : ℤ :=
  |z.1.1| + |z.1.2| + 2 * (|z.2.1| + |z.2.2|)

def integerSpectrumL1 (s : IntegerSpectrum) : ℚ :=
  ((∑ k ∈ s.coefficients.support, limbMass (s.coefficients k) : ℤ) : ℚ) / s.denominator

private theorem decode_limbMass (s : IntegerSpectrum) (k : Wavevector) :
    (limbMass (s.coefficients k) : ℚ) / s.denominator = coefficientL1 (s.coefficient k) := by
  have positive : 0 < (s.denominator : ℚ) := by exact_mod_cast s.denominator_pos
  simp only [limbMass, IntegerSpectrum.coefficient, coefficientL1, decodeLimbs,
    Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_abs, abs_div, abs_of_pos positive]
  ring

/-- Match all nonzero waves in either operand, including DC and generated
harmonics. The limb reduction is independent of the chosen denominator. -/
theorem integerSpectrumL1_eq (s : IntegerSpectrum) {a : ExactSpectrum}
    (checked : s.Matches a) : integerSpectrumL1 s = spectrumL1 a := by
  classical
  rw [integerSpectrumL1, Int.cast_sum, Finset.sum_div]
  simp_rw [decode_limbMass]
  let domain := s.coefficients.support ∪ a.support
  calc
    _ = ∑ k ∈ domain, coefficientL1 (s.coefficient k) := by
      apply Finset.sum_subset Finset.subset_union_left
      intro k _ hk
      simp [IntegerSpectrum.coefficient, Finsupp.notMem_support_iff.1 hk,
        decodeLimbs, coefficientL1]
    _ = ∑ k ∈ domain, coefficientL1 (a k) := by
      exact Finset.sum_congr rfl fun k hk => congrArg coefficientL1 (checked k hk)
    _ = spectrumL1 a := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro k _ hk
      simp [Finsupp.notMem_support_iff.1 hk, coefficientL1]

structure NativeErrorSpectra where
  loadPower : IntegerSpectrum
  slopeRate : IntegerSpectrum
  laplacianFlux : IntegerSpectrum
  hessianFlux : IntegerSpectrum
  laplacianSlip : IntegerSpectrum
  hessianSlip : IntegerSpectrum

namespace NativeErrorSpectra

structure Matches (s : NativeErrorSpectra) (o : Operands) : Prop where
  loadPower : s.loadPower.Matches (GraphMechanical.loadPower o)
  slopeRate : s.slopeRate.Matches (GraphMechanical.slopeRate o)
  laplacianFlux : s.laplacianFlux.Matches (GraphMechanical.laplacianFlux o)
  hessianFlux : s.hessianFlux.Matches (GraphMechanical.hessianFlux o)
  laplacianSlip : s.laplacianSlip.Matches (GraphMechanical.laplacianSlip o)
  hessianSlip : s.hessianSlip.Matches (GraphMechanical.hessianSlip o)

/-- The squared slope cap and the capillary weight use the receipt's
original height coefficients and parameters, as in the stress report. -/
def shifts (s : NativeErrorSpectra) (o : Operands) : Ledger (ℚ × ℚ) :=
  let a := areaErrorQ o.stress.slopeCap
  let t := slopeErrorQ o.stress.slopeCap
  let v := hessianErrorQ o.stress.slopeCap
  let γ := capillaryWeight o
  let e := γ * a
  let r := γ * t * integerSpectrumL1 s.slopeRate
  let w := a * integerSpectrumL1 s.loadPower
  let f := w + γ * (t * integerSpectrumL1 s.laplacianFlux + v * integerSpectrumL1 s.hessianFlux)
  let k := γ * (t * integerSpectrumL1 s.laplacianSlip + v * integerSpectrumL1 s.hessianSlip)
  { gravityEnergy := (0, 0)
    capillaryEnergy := (-e, 0)
    totalEnergy := (-e, 0)
    gravityRate := (0, 0)
    capillaryRate := (-r, r)
    totalRate := (-r, r)
    windWork := (-w, w)
    tractionDefectWork := (-f, f)
    surfaceKinematicWork := (-k, k)
    dissipation := (0, 0)
    linearBulkWork := (0, 0)
    advectiveBulkWork := (0, 0)
    kineticSurfaceSlip := (0, 0) }

theorem shifts_eq (s : NativeErrorSpectra) (o : Operands) (checked : s.Matches o) :
    s.shifts o = intervalShifts o := by
  simp only [shifts, intervalShifts, energyError, rateError, windError, tractionError,
    kinematicError, integerSpectrumL1_eq _ checked.loadPower,
    integerSpectrumL1_eq _ checked.slopeRate, integerSpectrumL1_eq _ checked.laplacianFlux,
    integerSpectrumL1_eq _ checked.hessianFlux, integerSpectrumL1_eq _ checked.laplacianSlip,
    integerSpectrumL1_eq _ checked.hessianSlip]

end NativeErrorSpectra

private def offsetMean (mean : Radical) (shift : ℚ) : Radical :=
  ⟨mean.re + shift, mean.im⟩

private theorem realRadical_offsetMean (mean : Radical) (shift : ℚ) :
    realRadical (offsetMean mean shift) = realRadical mean + shift := by
  simp only [offsetMean, realRadical_apply, Rat.cast_add]
  ring

/-- Each rational offset is added to its radical mean before the signed
rounder is called. The lower and upper offsets may differ in magnitude. -/
def shiftedWords (mean : Radical) (shift : ℚ × ℚ) : SignedWords :=
  ⟨(signedWords (offsetMean mean shift.1)).lower,
    (signedWords (offsetMean mean shift.2)).upper⟩

theorem shiftedWords_encloses {mean : Radical} {shift : ℚ × ℚ} {value : ℝ}
    (interval : Encloses (shiftedInterval mean shift) value) :
    (shiftedWords mean shift).Encloses value := by
  have lower := (signedWords_encloses (offsetMean mean shift.1)).1
  have upper := (signedWords_encloses (offsetMean mean shift.2)).2
  rw [realRadical_offsetMean] at lower upper
  exact ⟨lower.trans interval.1, interval.2.trans upper⟩

def nativeWords (o : Operands) (native : NativeErrorSpectra) (centers : Ledger Radical) :
    Ledger SignedWords :=
  centers.zipWith shiftedWords (native.shifts o)

/-- The six integer product spectra and the exact proxy centers suffice to
certify all thirteen directed intervals. -/
theorem nativeWords_encloses (o : Operands) (native : NativeErrorSpectra)
    (checked : native.Matches o) :
    Ledger.Rel SignedWords.Encloses (nativeWords o native (proxyMeans o))
      (physicalLedger .exact o) := by
  have bounds := physical_bounds o
  unfold nativeWords
  rw [native.shifts_eq o checked]
  constructor
  · exact shiftedWords_encloses bounds.gravityEnergy
  · exact shiftedWords_encloses bounds.capillaryEnergy
  · exact shiftedWords_encloses bounds.totalEnergy
  · exact shiftedWords_encloses bounds.gravityRate
  · exact shiftedWords_encloses bounds.capillaryRate
  · exact shiftedWords_encloses bounds.totalRate
  · exact shiftedWords_encloses bounds.windWork
  · exact shiftedWords_encloses bounds.tractionDefectWork
  · exact shiftedWords_encloses bounds.surfaceKinematicWork
  · exact shiftedWords_encloses bounds.dissipation
  · exact shiftedWords_encloses bounds.linearBulkWork
  · exact shiftedWords_encloses bounds.advectiveBulkWork
  · exact shiftedWords_encloses bounds.kineticSurfaceSlip

end
end Navier.FreeSurfaceResponseCurl.GraphMechanical
