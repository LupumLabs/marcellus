import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedNormalEnclosure
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedFineHigh
import Navier.Stokes3ArchivedRowMaximumCapture.CheckedPriceMaximum

/-! The original fine word against the verified two-slab solution. -/

open Aeneas Aeneas.Std Result Set
open Navier.Stokes3Analytic Navier.Stokes3Analytic.Observation Navier.Stokes3Analytic.Reference
open NavierStokes3NormalJudgmentCapture (RationalProviders)
open NavierStokes3NormalJudgmentCapture.Meaning
open NavierStokes3NormalJudgmentCapture.cartesian.stokes3.certificate.arithmetic
open NavierStokes3NormalJudgmentCapture.cartesian.stokes3.certificate.verdict
open NavierStokes3NormalJudgmentCapture.cartesian.stokes3.certificate.observation.row.reference_normal

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedExistence

open ArchivedCorrection Lattice
open DegreeTwoFixtureNormal (primaryPatch)
open FinitePolynomialNormal (normalTraction)

set_option autoImplicit false

/-- The same original solution lies in the directed interval used by the emitted fine comparison. -/
theorem exists_with_verified_fine_failure [RationalProviders] (laws : ProviderLaws)
    {lower upper : ℝ}
    (signed : TwoSlabNormal.referenceNormal (1 / 20) fixtureLengths primaryPatch endpointCarrier
      (PrescribedCosines.carrier PrescribedCosines.fixtureModes) endpoint
      PrescribedCosines.fixturePressure ∈ Icc lower upper)
    (lo hi : CertificateRational) (τ : TractionTolerance)
    (loValid : ValidRational lo) (hiValid : ValidRational hi) (tolValid : ValidRational τ)
    (tol : value τ = 1 / 500)
    (outwardLower : (value lo : ℝ) ≤ lower -
      ((863 / 1000 : ℝ) * (145 / 10 ^ 6) + (12 / 25 : ℝ) * (145 / 10 ^ 6) ^ 2))
    (outwardUpper : upper +
      ((863 / 1000 : ℝ) * (145 / 10 ^ 6) + (12 / 25 : ℝ) * (145 / 10 ^ 6) ^ 2) ≤ (value hi : ℝ))
    (ceiling : (value hi : ℝ) ≤ 20020325 / 10 ^ 9 +
      ((863 / 1000 : ℝ) * (145 / 10 ^ 6) + (12 / 25 : ℝ) * (145 / 10 ^ 6) ^ 2))
    {out : NormalVerdict}
    (actual : compare_normal_word primaryFineWord .X (Array.make 2#usize [lo, hi]) τ =
      ok (.Ok out)) :
    let f := PrescribedCosines.fixturePressure
    ∃ u, Solution u ∧ normRho 0 fixtureLengths (u (1 / 16) - endpoint) ≤ 145 / 10 ^ 6 ∧
      (Pressure.pressure fixtureLengths (u (1 / 16)) (u (1 / 16)) + f) 0 = 0 ∧
      let truth := normalTraction (1 / 20) fixtureLengths primaryPatch (u (1 / 16)) f
      truth ∈ Icc (value lo : ℝ) (value hi : ℝ) ∧
      (19668 / 10 ^ 9 : ℝ) < (wordValue primaryFineWord : ℝ) - truth - 1 / 500 ∧
      out.word = primaryFineWord ∧ out.evidence = .Conditional ∧ out.judgment = .LowerFailure ∧
      out.signed_error.val.map value =
        [wordValue primaryFineWord - value hi, wordValue primaryFineWord - value lo] := by
  obtain ⟨maximum, maximumSuccess, _⟩ := fixture_maximum_succeeds
  obtain ⟨u, solution, radius, gauge, _, enclosed⟩ :=
    exists_with_verified_normal_enclosure maximum maximumSuccess signed
  have lowTruth := outwardLower.trans enclosed.1
  have highTruth := enclosed.2.trans outwardUpper
  have orderedReal := lowTruth.trans highTruth
  have ordered : value lo ≤ value hi := by exact_mod_cast orderedReal
  obtain ⟨word, evidence, verdict, errors, margin⟩ :=
    ArchivedFineHigh.fine_failure laws lo hi τ loValid hiValid tolValid tol ordered ceiling actual
  refine ⟨u, solution, radius, gauge, ⟨lowTruth, highTruth⟩, ?_, word, evidence, verdict, errors⟩
  linarith only [margin, highTruth]

end NavierStokes3ArchivedRowMaximumCapture.ArchivedExistence

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedExistence.exists_with_verified_fine_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedExistence.exists_with_verified_fine_failure
