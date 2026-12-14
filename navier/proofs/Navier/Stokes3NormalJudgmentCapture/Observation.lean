import Navier.Stokes3NormalJudgmentCapture.Meaning
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Physical error decisions over the exact signed error interval. -/

namespace NavierStokes3NormalJudgmentCapture.Meaning

open Aeneas Aeneas.Std Result
open cartesian.grid3
open cartesian.stokes3.certificate.arithmetic
open cartesian.stokes3.certificate.verdict
open cartesian.stokes3.certificate.observation.row.reference_normal
open Navier.SourceProofs

/-- The three outcomes describe the entire attainable interval of scalar errors. -/
theorem judgment_spec {lo hi τ : ℚ} (ordered : lo ≤ hi) (nonneg : 0 ≤ τ) :
    match judgment lo hi τ with
    | .Success => ∀ e, lo ≤ e → e ≤ hi → |e| ≤ τ
    | .LowerFailure => ∀ e, lo ≤ e → e ≤ hi → τ < |e|
    | .ValidWide =>
      (∃ e, lo ≤ e ∧ e ≤ hi ∧ |e| ≤ τ) ∧
      (∃ e, lo ≤ e ∧ e ≤ hi ∧ τ < |e|) := by
  unfold judgment
  by_cases inside : -τ ≤ lo ∧ hi ≤ τ
  · rw [if_pos inside]
    intro e lower upper
    exact abs_le.mpr ⟨inside.1.trans lower, upper.trans inside.2⟩
  · rw [if_neg inside]
    by_cases apart : τ < lo ∨ hi < -τ
    · rw [if_pos apart]
      intro e lower upper
      rcases apart with above | below
      · exact (above.trans_le lower).trans_le (le_abs_self e)
      · exact (by linarith : τ < -e).trans_le (neg_le_abs e)
    · rw [if_neg apart]
      have loCap : lo ≤ τ := le_of_not_gt fun h => apart (.inl h)
      have hiCap : -τ ≤ hi := le_of_not_gt fun h => apart (.inr h)
      refine ⟨⟨max lo (-τ), le_max_left _ _, max_le ordered hiCap,
        abs_le.mpr ⟨le_max_right _ _, max_le loCap (by linarith)⟩⟩, ?_⟩
      by_cases lower : -τ ≤ lo
      · refine ⟨hi, ordered, le_rfl, ?_⟩
        have above : τ < hi := lt_of_not_ge fun upper => inside ⟨lower, upper⟩
        exact above.trans_le (le_abs_self hi)
      · refine ⟨lo, le_rfl, ordered, ?_⟩
        have below : τ < -lo := by linarith
        exact below.trans_le (neg_le_abs lo)

/-- A sharp observation can be a real number enclosed by rational endpoints. -/
theorem judgment_real_spec {centre lower upper τ : ℚ} {truth : ℝ}
    (lo : (lower : ℝ) ≤ truth) (hi : truth ≤ (upper : ℝ)) :
    match judgment (centre - upper) (centre - lower) τ with
    | .Success => |(centre : ℝ) - truth| ≤ (τ : ℝ)
    | .LowerFailure => (τ : ℝ) < |(centre : ℝ) - truth|
    | .ValidWide => True := by
  unfold judgment
  by_cases inside : -τ ≤ centre - upper ∧ centre - lower ≤ τ
  · rw [if_pos inside]
    have lowerError : -(τ : ℝ) ≤ (centre : ℝ) - (upper : ℝ) := by exact_mod_cast inside.1
    have upperError : (centre : ℝ) - (lower : ℝ) ≤ (τ : ℝ) := by exact_mod_cast inside.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [if_neg inside]
    by_cases apart : τ < centre - upper ∨ centre - lower < -τ
    · rw [if_pos apart]
      rcases apart with above | below
      · have strict : (τ : ℝ) < (centre : ℝ) - (upper : ℝ) := by exact_mod_cast above
        exact (by linarith : (τ : ℝ) < (centre : ℝ) - truth).trans_le (le_abs_self _)
      · have strict : (centre : ℝ) - (lower : ℝ) < -(τ : ℝ) := by exact_mod_cast below
        exact (by linarith : (τ : ℝ) < -((centre : ℝ) - truth)).trans_le (neg_le_abs _)
    · rw [if_neg apart]
      trivial

/-- The actual successful word comparison decides error against every real target in the
admitted interval, under the arithmetic provider contracts. -/
theorem compare_normal_word_real_spec [RationalProviders] (laws : ProviderLaws)
    (word : U64) (axis : Axis3) (lower upper : CertificateRational) (τ : TractionTolerance)
    (hl : ValidRational lower) (hu : ValidRational upper) (ht : ValidRational τ)
    {out : NormalVerdict} {truth : ℝ}
    (actual : compare_normal_word word axis (Array.make 2#usize [lower, upper]) τ = ok (.Ok out))
    (lo : (value lower : ℝ) ≤ truth) (hi : truth ≤ (value upper : ℝ)) :
    match out.judgment with
    | .Success => |(wordValue word : ℝ) - truth| ≤ (value τ : ℝ)
    | .LowerFailure => (value τ : ℝ) < |(wordValue word : ℝ) - truth|
    | .ValidWide => True := by
  have checked := compare_normal_word_spec laws word axis lower upper τ hl hu ht
  dsimp only at checked
  rw [actual] at checked
  by_cases nonfinite : Word.exponent word = 2047
  · rw [if_pos nonfinite] at checked
    cases checked
  · rw [if_neg nonfinite] at checked
    rcases checked with refused | ⟨l, h, _, _, errorLo, errorHi, returned⟩
    · cases refused
    · have same := core.result.Result.Ok.inj (Result.ok.inj returned)
      cases same
      simpa only [errorLo, errorHi] using
        (judgment_real_spec (centre := wordValue word) (τ := value τ) lo hi)

/-- info: 'NavierStokes3NormalJudgmentCapture.Meaning.judgment_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms judgment_spec

/-- info: 'NavierStokes3NormalJudgmentCapture.Meaning.judgment_real_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms judgment_real_spec

/-- info: 'NavierStokes3NormalJudgmentCapture.Meaning.compare_normal_word_real_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compare_normal_word_real_spec

end NavierStokes3NormalJudgmentCapture.Meaning
