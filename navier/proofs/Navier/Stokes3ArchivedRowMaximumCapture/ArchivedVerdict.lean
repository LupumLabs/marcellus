import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedCorrection
import Navier.Stokes3Analytic.Observation.TwoSlabVerdict

/-! The original primary fine X-normal word against the exact archived two-slab endpoint. -/

open Aeneas Aeneas.Std Result
open Set MeasureTheory
open Navier.Stokes3Analytic Navier.Stokes3Analytic.Observation
open Navier.Stokes3Analytic.Reference
open NavierStokes3NormalJudgmentCapture
open NavierStokes3NormalJudgmentCapture.Meaning
open NavierStokes3NormalJudgmentCapture.cartesian.grid3
open NavierStokes3NormalJudgmentCapture.cartesian.stokes3.certificate.arithmetic
open NavierStokes3NormalJudgmentCapture.cartesian.stokes3.certificate.verdict
open NavierStokes3NormalJudgmentCapture.cartesian.stokes3.certificate.observation.row.reference_normal
open scoped ENNReal

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedCorrection

open NavierStokes3ArchivedRowMaximumCapture.cartesian.stokes3.certificate.observation.row.mixed_core
  (Maximum fixture_maximum)
open DegreeTwoFixtureNormal (primaryPatch)
open FinitePolynomialNormal (normalTraction mem_interval_of_error)
open Lattice FinitePath Mild TwoSlab
open TwoSlabVerdict (axisIndex)

set_option autoImplicit false

/-- The original fine-grid X-normal word at time 1/16. -/
def primaryFineWord : U64 := 0x3f96b275476698f2#u64

private theorem fine_comparison [RationalProviders] (laws : ProviderLaws)
    (lo hi : CertificateRational) (τ : TractionTolerance) (tol : value τ = 1 / 500)
    (loValid : ValidRational lo) (hiValid : ValidRational hi) (tolValid : ValidRational τ)
    {out : NormalVerdict} {truth : ℝ} (lower : (value lo : ℝ) ≤ truth) (upper : truth ≤ (value hi : ℝ))
    (actual : compare_normal_word primaryFineWord .X (Array.make 2#usize [lo, hi]) τ = ok (.Ok out)) :
    out.word = primaryFineWord ∧ out.evidence = .Conditional ∧
      let centre := wordValue primaryFineWord
      let a := centre - value hi
      let b := centre - value lo
      out.signed_error.val.map value = [a, b] ∧
      match out.judgment with
      | .Success => |(centre : ℝ) - truth| ≤ 1 / 500
      | .LowerFailure => 1 / 500 < |(centre : ℝ) - truth|
      | .ValidWide =>
        (∃ e : ℚ, a ≤ e ∧ e ≤ b ∧ |e| ≤ 1 / 500) ∧
        (∃ e : ℚ, a ≤ e ∧ e ≤ b ∧ 1 / 500 < |e|) := by
  dsimp only
  have formula := compare_normal_word_spec laws primaryFineWord .X lo hi τ loValid hiValid tolValid
  dsimp only at formula
  rw [actual] at formula
  split at formula
  · cases formula
  · rcases formula with refused | ⟨l, h, _, _, low, high, returned⟩
    · cases refused
    · have same := core.result.Result.Ok.inj (Result.ok.inj returned)
      refine ⟨congrArg NormalVerdict.word same, congrArg NormalVerdict.evidence same, ?_, ?_⟩
      · rw [same]
        change [value l, value h] = _
        rw [low, high]
      have decision :
          out.judgment = judgment (wordValue primaryFineWord - value hi)
            (wordValue primaryFineWord - value lo) (value τ) := by
        rw [same]
        change judgment (value l) (value h) (value τ) = _
        rw [low, high]
      have comparison := compare_normal_word_real_spec laws primaryFineWord .X lo hi τ
        loValid hiValid tolValid actual lower upper
      have tolReal : (value τ : ℝ) = 1 / 500 := by rw [tol]; norm_num
      have ordered : value lo ≤ value hi := by exact_mod_cast lower.trans upper
      have nonneg : 0 ≤ value τ := by rw [tol]; norm_num
      cases status : out.judgment with
      | Success => simpa only [status, tolReal] using comparison
      | LowerFailure => simpa only [status, tolReal] using comparison
      | ValidWide =>
        have interval := judgment_spec (lo := wordValue primaryFineWord - value hi)
          (hi := wordValue primaryFineWord - value lo) (sub_le_sub_left ordered _) nonneg
        rw [← decision, status] at interval
        simpa only [tol] using interval

/-- The actual emitted comparison of the original primary fine word uses the matched two-slab
endpoint and its checked correction. The signed reference interval and the mild-path and
continuation checks are supplied for these exact archived polynomials and this same solution. -/
theorem compare_archived_fine_normal [RationalProviders] (laws : ProviderLaws)
    {G₀ D₀ r₀ η G₁ D₁ r₁ lower upper : ℝ} {u : ℝ → Coeff}
    (first next : Slab)
    (firstCoeffs : first.coeff = firstCoefficients) (nextCoeffs : next.coeff = secondCoefficients)
    (firstTime : first.duration = 1 / 32) (nextTime : next.duration = 1 / 32)
    (firstCaps : first.Caps (1 / 20) fixtureLengths PrimarySeeds.velocity (Supplier.carrier fixtureK 1))
    (nextCaps : next.Caps (1 / 20) fixtureLengths PrimarySeeds.velocity (Supplier.carrier fixtureK 1))
    (firstCheck : first.Check (1 / 20) 0 G₀ D₀ r₀) (nextCheck : next.Check (1 / 20) η G₁ D₁ r₁)
    (carry : r₀ ≤ η)
    (path : PathIn 0 fixtureLengths (first.duration + next.duration) u)
    (solenoidal : ∀ t ∈ Icc 0 (first.duration + next.duration), Solenoidal fixtureLengths (u t))
    (evolution : ∀ t ∈ Icc 0 (first.duration + next.duration),
      u t = Local.mild (1 / 20) fixtureLengths PrimarySeeds.velocity
        (Residual.forcing (1 / 20) fixtureLengths PrimarySeeds.velocity) u t)
    (dissipation : (∫⁻ t in Ioc 0 (first.duration + next.duration),
      Dissipation.dissipation 0 fixtureLengths (u t)) ≠ ∞)
    (terminalMoment : InH 0 fixtureLengths (u (1 / 16)))
    (mean : MeanZero (u (1 / 16) - endpoint))
    (supported : Supported fixtureLattice (u (1 / 16) - endpoint))
    (maximum : Maximum) (maximumSuccess : fixture_maximum = ok (.Ok maximum))
    (signed : TwoSlabNormal.referenceNormal (1 / 20) fixtureLengths primaryPatch endpointCarrier
      (PrescribedCosines.carrier PrescribedCosines.fixtureModes) endpoint
      PrescribedCosines.fixturePressure ∈ Icc lower upper)
    (lo hi : CertificateRational) (τ : TractionTolerance) (tol : value τ = 1 / 500)
    (loValid : ValidRational lo) (hiValid : ValidRational hi) (tolValid : ValidRational τ)
    (outwardLower : (value lo : ℝ) ≤ lower - ((863 / 1000 : ℝ) * r₁ + (12 / 25 : ℝ) * r₁ ^ 2))
    (outwardUpper : upper + ((863 / 1000 : ℝ) * r₁ + (12 / 25 : ℝ) * r₁ ^ 2) ≤ (value hi : ℝ))
    {out : NormalVerdict}
    (actual : compare_normal_word primaryFineWord .X (Array.make 2#usize [lo, hi]) τ = ok (.Ok out)) :
    let f := PrescribedCosines.fixturePressure
    let truth := (Physical.physicalTrue (1 / 20) fixtureLengths primaryPatch (u (1 / 16))
      (Pressure.pressure fixtureLengths (u (1 / 16)) (u (1 / 16)) + f) (axisIndex .X)).re
    let centre := wordValue primaryFineWord
    let a := centre - value hi
    let b := centre - value lo
    normRho 0 fixtureLengths (u (1 / 16) - endpoint) ≤ r₁ ∧
    (Pressure.pressure fixtureLengths (u (1 / 16)) (u (1 / 16)) + f) 0 = 0 ∧
    truth ∈ Icc (value lo : ℝ) (value hi : ℝ) ∧
    out.word = primaryFineWord ∧ out.evidence = .Conditional ∧
    out.signed_error.val.map value = [a, b] ∧
    match out.judgment with
    | .Success => |(centre : ℝ) - truth| ≤ 1 / 500
    | .LowerFailure => 1 / 500 < |(centre : ℝ) - truth|
    | .ValidWide =>
      (∃ e : ℚ, a ≤ e ∧ e ≤ b ∧ |e| ≤ 1 / 500) ∧
      (∃ e : ℚ, a ≤ e ∧ e ≤ b ∧ 1 / 500 < |e|) := by
  have initial : first.coeff 0 = PrimarySeeds.velocity := by rw [firstCoeffs, archived_initial]
  have seam : first.value first.duration = next.coeff 0 := by
    change PhysicalTimePolynomial.value first.coeff first.duration = next.coeff 0
    rw [firstCoeffs, firstTime, nextCoeffs, archived_value_seam]
  have sameEndpoint : next.value next.duration = endpoint := by
    change PhysicalTimePolynomial.value next.coeff next.duration = endpoint
    rw [nextCoeffs, nextTime, endpoint]
  have time : first.duration + next.duration = 1 / 16 := by rw [firstTime, nextTime]; norm_num
  have atEnd : (1 / 16 : ℝ) ∈ Icc 0 (first.duration + next.duration) := by
    rw [time]
    exact ⟨by norm_num, le_rfl⟩
  have jump : (∑ l ∈ first.carrier ∪ next.carrier, ‖first.value first.duration l - next.coeff 0 l‖)
      ≤ (0 : ℝ) := by simp [seam]
  have continued := two_slab_error first next (by norm_num) PrimarySeeds.velocity_onCarrier initial
    firstCaps nextCaps firstCheck nextCheck jump (by simpa only [add_zero] using carry)
    path solenoidal evolution dissipation
  have radius : normRho 0 fixtureLengths (u (1 / 16) - endpoint) ≤ r₁ := by
    simpa only [time, sameEndpoint] using continued.2.2.2.2
  have referenceFacts := PhysicalTimePolynomial.supplies_reference
    (U := next.coeff 0) rfl nextCaps.finite (1 / 20) fixtureLengths next.duration nextCaps.solenoidal
  have refSolenoidal : Solenoidal fixtureLengths endpoint := sameEndpoint ▸
    referenceFacts.solenoidal _ ⟨nextCaps.time.le, le_rfl⟩
  obtain ⟨gauge, _, error⟩ := terminal_normal_error_of_archived_endpoint maximum maximumSuccess
    (v := endpoint) rfl (path.inX atEnd) terminalMoment
    (Pressure.solenoidal_sub (solenoidal _ atEnd) refSolenoidal) mean supported radius
  have centre : normalTraction (1 / 20) fixtureLengths primaryPatch endpoint
      PrescribedCosines.fixturePressure ∈ Icc lower upper := by
    rw [TwoSlabNormal.referenceNormal_eq (f := PrescribedCosines.fixturePressure) endpoint_onCarrier
      (fun l outside => PrescribedCosines.coefficients_off_carrier PrescribedCosines.fixtureModes outside)]
    exact signed
  have enclosed := mem_interval_of_error centre error
  have lowTruth := outwardLower.trans enclosed.1
  have highTruth := enclosed.2.trans outwardUpper
  exact ⟨radius, gauge, ⟨lowTruth, highTruth⟩,
    fine_comparison laws lo hi τ tol loValid hiValid tolValid lowTruth highTruth actual⟩

end NavierStokes3ArchivedRowMaximumCapture.ArchivedCorrection

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedCorrection.compare_archived_fine_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedCorrection.compare_archived_fine_normal
