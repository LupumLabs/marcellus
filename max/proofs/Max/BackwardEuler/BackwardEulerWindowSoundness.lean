import Max.BackwardEuler.BackwardEulerWindowCapture
import Max.BackwardEuler.BackwardEulerWindowDeadline
import Max.BackwardEuler.BackwardEulerWindowGrouped
import Max.BackwardEuler.BackwardEulerWindowSpectrum

/-! # Exact-flow windows for the Rust-admitted backward Euler step -/

namespace Max.BackwardEulerWindowSoundness

open Aeneas Aeneas.Std Result
open MaxBackwardEulerWindowSource.euler_word.window
open Max.BackwardEulerWindowArithmetic
open Max.BackwardEulerWindowCapture
open Max.BackwardEulerWindowDeadline
open Max.BackwardEulerWindowGrouped
open Max.BackwardEulerWindowSpectrum
open Max.BackwardEulerWordCapture (decodeStep decodeWord submittedSteps)
open Max.LossRelative (implicitEuler exactFlow
  implicitEuler_mem_convexHull_exactFlow_of_deadlineResidual_nonneg
  implicitEuler_not_mem_convexHull_exactFlow_of_deadlineResidual_neg
  implicitEuler_mem_convexHull_exactFlow_of_power_moments)
open Max.GuardFaceEulerWordCapture (passed_guard)
open Set
open scoped NNReal

set_option autoImplicit false

local notation "Word" => MaxBackwardEulerWordSource.euler_word.Word
local notation "Admitted" => MaxBackwardEulerWordSource.euler_word.Admitted
local notation "verifyWord" => MaxBackwardEulerWordSource.euler_word.verify

/-- The selected generator and duration are the entry used by the word cap theorem. -/
theorem decodedWord_step (w : Word) (k : Fin w.steps.val.length) :
    (decodeWord w).get ⟨k.val, by simp [decodeWord, submittedSteps]⟩ =
      (stepMatrix w k, stepDuration w k) := by
  simp [decodeWord, submittedSteps, decodeStep, stepMatrix, stepDuration]

private theorem degrees_of_verify {a : MaxBackwardEulerWindowSource.euler_word.Admitted}
    {index : Usize} {deadline : Ratio} {frame : SpectralFrame} {cert : TwoRateCertificate}
    {out : TwoRateReplay} (run : verify_two_rate a index deadline frame cert = ok (.Ok out)) :
    0 < cert.lower_degree.val ∧ cert.lower_degree.val < cert.upper_degree.val := by
  unfold verify_two_rate at run
  obtain ⟨nonzero, next⟩ := passed_guard run
  obtain ⟨ordered, _⟩ := passed_guard next
  exact ⟨Nat.pos_of_ne_zero (fun h => nonzero (UScalar.eq_of_val_eq h)),
    by simpa only [UScalar.le_equiv, not_le] using ordered⟩

/-- A resolved two-rate verdict decides the exact-flow hull of the selected
step of the verified word at the submitted physical deadline. -/
theorem two_rate_of_verify_sound {w : Word} {a : Admitted} (wordRun : verifyWord w = ok (.Ok a))
    {index : Usize} {deadline : Ratio} {frame : SpectralFrame} {cert : TwoRateCertificate}
    {out : TwoRateReplay}
    (run : verify_two_rate (windowAdmitted a) index deadline frame cert = ok (.Ok out)) :
    ∃ k : Fin w.steps.val.length, k.val = index.val ∧ (stepMatrix w k).PosSemidef ∧
      match out.verdict with
      | .Admitted => implicitEuler (stepMatrix w k) (stepDuration w k) ∈
          convexHull ℝ (exactFlow (stepMatrix w k) '' Iic (deadlineTime deadline))
      | .Excluded => implicitEuler (stepMatrix w k) (stepDuration w k) ∉
          convexHull ℝ (exactFlow (stepMatrix w k) '' Iic (deadlineTime deadline))
      | .UnresolvedSign | .UnresolvedSpectrum => True := by
  obtain ⟨low, ordered⟩ := degrees_of_verify run
  obtain ⟨windowEq, _, scales, both, verdict, windowRun, coverRun, resRun, verdictEq⟩ :=
    two_rate_of_verify run
  rw [show out.window = _ from Result.ok.inj windowEq] at windowRun
  obtain ⟨k, indexEq, checked⟩ := checkedWindow_of_check wordRun windowRun
  refine ⟨k, indexEq, checked.psd, ?_⟩
  have spanPos : 0 < (fractionValue scales.span : ℝ) := by
    rw [checked.span_eq]
    exact mul_pos checked.deadline_pos checked.spacing_pos
  have timeScale : (fractionValue scales.span : ℝ) =
      (deadlineTime deadline : ℝ) / (stepDuration w k : ℝ) * (fractionValue scales.gamma : ℝ) := by
    have stepPos : 0 < (stepDuration w k : ℝ) := checked.duration_pos
    rw [checked.span_eq, checked.gamma_eq, ← mul_assoc, div_mul_cancel₀ _ stepPos.ne']
  obtain ⟨cover, present⟩ := checked.twoRateCover coverRun ordered
  have evidence := check_residual_spec checked.gamma_valid checked.span_valid spanPos timeScale
    low ordered resRun
  rw [checked.gamma_eq] at evidence
  rw [show out.verdict = _ from Result.ok.inj verdictEq]
  cases evidence with
  | admitted nonneg =>
    exact implicitEuler_mem_convexHull_exactFlow_of_deadlineResidual_nonneg checked.psd
      checked.duration_pos checked.deadline_pos checked.spacing_pos low ordered cover nonneg
  | excluded found neg =>
    exact implicitEuler_not_mem_convexHull_exactFlow_of_deadlineResidual_neg checked.psd
      checked.duration_pos checked.deadline_pos checked.spacing_pos low ordered (present.mp found) neg
  | unresolvedSpectrum _ _ => trivial
  | unresolvedSign => trivial

/-- The replayed grouped masses on the submitted nodes give the exact-flow
hull membership of the selected step at the submitted physical deadline. -/
theorem grouped_of_verify_sound {w : Word} {a : Admitted} (wordRun : verifyWord w = ok (.Ok a))
    {index : Usize} {deadline : Ratio} {frame : SpectralFrame} {cert : grouped.GroupedCertificate}
    {out : GroupedReplay}
    (run : verify_grouped (windowAdmitted a) index deadline frame cert = ok (.Ok out)) :
    ∃ (k : Fin w.steps.val.length) (scales : Scales), k.val = index.val ∧
      CheckedWindow w k deadline frame scales ∧ GroupedLaw scales.gamma scales.span out.certificate ∧
      implicitEuler (stepMatrix w k) (stepDuration w k) ∈
        convexHull ℝ (exactFlow (stepMatrix w k) '' Iic (deadlineTime deadline)) := by
  obtain ⟨windowEq, certEq, _, scales, windowRun, coverRun, groupedRun⟩ := grouped_of_verify run
  rw [show out.window = _ from Result.ok.inj windowEq] at windowRun
  obtain ⟨k, indexEq, checked⟩ := checkedWindow_of_check wordRun windowRun
  have law := check_grouped_spec checked.gamma_valid checked.span_valid groupedRun
  refine ⟨k, scales, indexEq, checked, ?_, ?_⟩
  · rw [show out.certificate = cert from Result.ok.inj certEq]
    exact law
  · let degrees := Finset.univ.image (degree cert)
    have cover : ∀ i, checked.psd.isHermitian.eigenvalues i = 0 ∨
        ∃ d ∈ degrees, checked.psd.isHermitian.eigenvalues i = (d : ℝ) * (ratioValue frame.spacing : ℝ) := by
      intro i
      rcases checked.groupedCover coverRun i with zero | ⟨j, rate⟩
      · exact Or.inl zero
      · have eq : degreeAt cert.degrees j.val = degree cert j := by
          simp [degreeAt, degree]
        exact Or.inr ⟨degree cert j, Finset.mem_image_of_mem _ (Finset.mem_univ _), eq ▸ rate⟩
    refine implicitEuler_mem_convexHull_exactFlow_of_power_moments checked.psd (stepDuration w k)
      (deadlineTime deadline) checked.spacing_pos cover (node cert) (nodeMass cert) ?_
      law.nodeMass_nonneg law.nodeMass_sum ?_
    · intro j
      rw [← checked.span_eq]
      exact law.support j
    · intro d hd
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hd
      rw [mul_comm (degree cert j : ℝ) (ratioValue frame.spacing : ℝ), ← mul_assoc, ← checked.gamma_eq]
      exact law.nodeMass_moment j

/-- info: 'Max.BackwardEulerWindowSoundness.two_rate_of_verify_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_rate_of_verify_sound

/-- info: 'Max.BackwardEulerWindowSoundness.grouped_of_verify_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms grouped_of_verify_sound

end Max.BackwardEulerWindowSoundness
