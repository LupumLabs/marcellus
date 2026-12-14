import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedContinuation

/-! Classification of the emitted fine-word verdict at the rounded archive ceiling. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedFineHigh

open Aeneas Aeneas.Std Result
open NavierStokes3ArchivedRowMaximumCapture.ArchivedCorrection (primaryFineWord)
open NavierStokes3ArchivedRowMaximumCapture.ArchivedContinuation (fine_high_margin_of_rounded_upper)
open NavierStokes3NormalJudgmentCapture (RationalProviders)
open NavierStokes3NormalJudgmentCapture.Meaning
open NavierStokes3NormalJudgmentCapture.cartesian.stokes3.certificate.arithmetic
open NavierStokes3NormalJudgmentCapture.cartesian.stokes3.certificate.verdict
open NavierStokes3NormalJudgmentCapture.cartesian.stokes3.certificate.observation.row.reference_normal

set_option autoImplicit false

/-- The emitted verdict gives a strict positive failure if its actual upper endpoint fits
the rounded reference ceiling plus the checked terminal allowance. -/
theorem fine_failure [RationalProviders] (laws : ProviderLaws)
    (lo hi : CertificateRational) (τ : TractionTolerance)
    (loValid : ValidRational lo) (hiValid : ValidRational hi) (tolValid : ValidRational τ)
    (tol : value τ = 1 / 500) (ordered : value lo ≤ value hi)
    (ceiling : (value hi : ℝ) ≤ 20020325 / 10 ^ 9 +
      ((863 / 1000 : ℝ) * (145 / 10 ^ 6) + (12 / 25 : ℝ) * (145 / 10 ^ 6) ^ 2))
    {out : NormalVerdict}
    (actual : compare_normal_word primaryFineWord .X (Array.make 2#usize [lo, hi]) τ =
      ok (.Ok out)) :
    out.word = primaryFineWord ∧ out.evidence = .Conditional ∧
      out.judgment = .LowerFailure ∧
      out.signed_error.val.map value =
        [wordValue primaryFineWord - value hi, wordValue primaryFineWord - value lo] ∧
      (19668 / 10 ^ 9 : ℝ) < (wordValue primaryFineWord : ℝ) - (value hi : ℝ) - 1 / 500 := by
  have margin := fine_high_margin_of_rounded_upper (upper := (20020325 / 10 ^ 9 : ℝ)) le_rfl
  change (19668 / 10 ^ 9 : ℝ) < (wordValue primaryFineWord : ℝ) - 1 / 500 -
    (20020325 / 10 ^ 9 + ((863 / 1000 : ℝ) * (145 / 10 ^ 6) +
      (12 / 25 : ℝ) * (145 / 10 ^ 6) ^ 2)) at margin
  have excess : (19668 / 10 ^ 9 : ℝ) <
      (wordValue primaryFineWord : ℝ) - (value hi : ℝ) - 1 / 500 := by linarith
  have above : value τ < wordValue primaryFineWord - value hi := by
    have strict : (value τ : ℝ) < ((wordValue primaryFineWord - value hi : ℚ) : ℝ) := by
      rw [tol]
      push_cast
      linarith
    exact_mod_cast strict
  have outside : ¬ wordValue primaryFineWord - value lo ≤ value τ := by linarith
  have formula := compare_normal_word_spec laws primaryFineWord .X lo hi τ loValid hiValid tolValid
  dsimp only at formula
  rw [actual] at formula
  split at formula
  · cases formula
  · rcases formula with refused | ⟨l, h, _, _, low, high, returned⟩
    · cases refused
    · have same := core.result.Result.Ok.inj (Result.ok.inj returned)
      rw [same]
      refine ⟨rfl, rfl, ?_, ?_, excess⟩
      · change judgment (value l) (value h) (value τ) = _
        rw [low, high, judgment, if_neg (fun inside => outside inside.2), if_pos (Or.inl above)]
      · change [value l, value h] = _
        rw [low, high]

end NavierStokes3ArchivedRowMaximumCapture.ArchivedFineHigh

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedFineHigh.fine_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedFineHigh.fine_failure
