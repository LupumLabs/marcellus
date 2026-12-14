import Navier.Stokes3Analytic.Observation.TwoSlabNormal
import Navier.Stokes3NormalJudgmentCapture.Observation

/-! Conditional numerical judgment against the signed traction of one two-slab solution. -/

namespace Navier.Stokes3Analytic.Observation.TwoSlabVerdict

open Set MeasureTheory Bilinear Mild Local Pressure Trace TwoSlab TwoSlabNormal
open Reference FinitePath FinitePolynomialNormal UnweightedNormal
open Aeneas Aeneas.Std Result NavierStokes3NormalJudgmentCapture
open NavierStokes3NormalJudgmentCapture.cartesian.grid3
open NavierStokes3NormalJudgmentCapture.cartesian.stokes3.certificate.arithmetic
open NavierStokes3NormalJudgmentCapture.cartesian.stokes3.certificate.verdict
open NavierStokes3NormalJudgmentCapture.cartesian.stokes3.certificate.observation.row.reference_normal
open NavierStokes3NormalJudgmentCapture.Meaning
open scoped ENNReal

set_option autoImplicit false

/-- The native coordinate order selects the component of the same oriented physical patch. -/
def axisIndex : Axis3 → Fin 3
  | .X => 0
  | .Y => 1
  | .Z => 2

/-- `originalWords` is the supplied native candidate's original row at the indicated patch
and time. The scalar helper consumes exactly its matching normal word and the outward
rational widening of the two-slab enclosure. Candidate provenance and the arithmetic
providers are premises of this application. -/
theorem compare_two_slab_normal [RationalProviders] (laws : ProviderLaws)
    {nu G₀ D₀ r₀ η G₁ D₁ r₁ J M lower upper : ℝ} {L : Lengths}
    {U : Coeff} {F Fp : Finset Mode} {u : ℝ → Coeff} {f : Scalar}
    {originalPatch : Patch} {originalTime : ℝ} (originalWords : Fin 3 → U64)
    (P : Patch) (first next : Slab) (viscous : 0 < nu)
    (patch_match : originalPatch = P) (time_match : originalTime = first.duration + next.duration)
    (force_support : OnCarrier F U) (initial : first.coeff 0 = U)
    (first_caps : first.Caps nu L U F) (next_caps : next.Caps nu L U F)
    (first_check : first.Check nu 0 G₀ D₀ r₀) (next_check : next.Check nu η G₁ D₁ r₁)
    (jump : (∑ l ∈ first.carrier ∪ next.carrier, ‖first.value first.duration l - next.coeff 0 l‖) ≤ J)
    (carry : r₀ + J ≤ η)
    (path : PathIn 0 L (first.duration + next.duration) u)
    (solenoidal : ∀ t ∈ Icc 0 (first.duration + next.duration), Solenoidal L (u t))
    (evolution : ∀ t ∈ Icc 0 (first.duration + next.duration),
      u t = mild nu L U (Residual.forcing nu L U) u t)
    (dissipation : (∫⁻ t in Ioc 0 (first.duration + next.duration), Dissipation.dissipation 0 L (u t)) ≠ ∞)
    (terminal_moment : InH 0 L (u (first.duration + next.duration)))
    (mass : (∑ l ∈ next.carrier, ‖next.value next.duration l‖) ≤ M)
    (prescribed : ∀ l ∉ Fp, f l = 0) (gauge : f 0 = 0)
    (signed : referenceNormal nu L P next.carrier Fp (next.value next.duration) f ∈ Icc lower upper)
    (axis : Axis3) (axis_match : axisIndex axis = originalPatch.axis)
    (lo hi : CertificateRational) (τ : TractionTolerance)
    (hl : ValidRational lo) (hu : ValidRational hi) (ht : ValidRational τ)
    (outward_lo : (value lo : ℝ) ≤ lower - ((viscousConstant nu P + 2 * P.area * M) * r₁ + P.area * r₁ ^ 2))
    (outward_hi : upper + ((viscousConstant nu P + 2 * P.area * M) * r₁ + P.area * r₁ ^ 2) ≤ (value hi : ℝ))
    {out : NormalVerdict}
    (actual : compare_normal_word (originalWords (axisIndex axis)) axis
      (Aeneas.Std.Array.make 2#usize [lo, hi]) τ = ok (.Ok out)) :
    let truth := normalTraction nu L originalPatch (u originalTime) f
    let centre := (wordValue (originalWords originalPatch.axis) : ℝ)
    out.word = originalWords originalPatch.axis ∧
      (pressure L (u originalTime) (u originalTime) + f) 0 = 0 ∧
      truth ∈ Icc (value lo : ℝ) (value hi : ℝ) ∧
      match out.judgment with
      | .Success => |centre - truth| ≤ (value τ : ℝ)
      | .LowerFailure => (value τ : ℝ) < |centre - truth|
      | .ValidWide => True := by
  have enclosure := terminal_normal_enclosure P first next viscous force_support initial
    first_caps next_caps first_check next_check jump carry path solenoidal evolution dissipation
    terminal_moment mass prescribed gauge signed
  dsimp only at enclosure ⊢
  obtain ⟨mean, _, traction⟩ := enclosure
  have lo_truth : (value lo : ℝ) ≤ normalTraction nu L originalPatch (u originalTime) f := by
    rw [time_match, patch_match]
    exact outward_lo.trans traction.1
  have truth_hi : normalTraction nu L originalPatch (u originalTime) f ≤ (value hi : ℝ) := by
    rw [time_match, patch_match]
    exact traction.2.trans outward_hi
  rw [axis_match] at actual
  have word_returned : out.word = originalWords originalPatch.axis := by
    have checked := compare_normal_word_spec laws (originalWords originalPatch.axis) axis lo hi τ hl hu ht
    dsimp only at checked
    rw [actual] at checked
    split at checked
    · cases checked
    · rcases checked with refused | ⟨_, _, _, _, _, _, returned⟩
      · cases refused
      · cases core.result.Result.Ok.inj (Result.ok.inj returned)
        rfl
  exact ⟨word_returned, time_match ▸ mean, ⟨lo_truth, truth_hi⟩,
    compare_normal_word_real_spec laws _ axis lo hi τ hl hu ht actual lo_truth truth_hi⟩

end Navier.Stokes3Analytic.Observation.TwoSlabVerdict

/-- info: 'Navier.Stokes3Analytic.Observation.TwoSlabVerdict.compare_two_slab_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.TwoSlabVerdict.compare_two_slab_normal
