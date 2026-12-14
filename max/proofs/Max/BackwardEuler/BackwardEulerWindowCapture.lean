import Max.Generated.BackwardEulerWindowSource
import Max.BackwardEuler.BackwardEulerWordAdmission

/-! # Binding of successful native backward Euler window replay -/

namespace Max.BackwardEulerWindowCapture

open Aeneas Aeneas.Std Result
open MaxBackwardEulerWindowSource.euler_word
open MaxBackwardEulerWindowSource.euler_word.window
open Max.SwitchedQuadraticReadCapture (bind_ok_iff)
open Max.GuardFaceEulerWordCapture (passed_guard)

set_option autoImplicit false

/-- A native stage whose errors are propagated must have returned its success payload. -/
theorem passed_stage {α β ε : Type} {stage : Result (core.result.Result α ε)}
    {next : core.result.Result α ε → Result (core.result.Result β ε)} {out : β}
    (run : (stage >>= next) = ok (.Ok out))
    (propagates : ∀ error, next (.Err error) = ok (.Err error)) :
    ∃ value, stage = ok (.Ok value) ∧ next (.Ok value) = ok (.Ok out) := by
  obtain ⟨(value | error), ran, rest⟩ := bind_ok_iff.mp run
  · exact ⟨value, ran, rest⟩
  · rw [propagates] at rest
    cases rest

/-- The requested index selects an existing header in the admitted word. -/
theorem step_in_bounds {w : Window} {frame : SpectralFrame} {scales : Scales}
    (run : check_window w frame = ok (.Ok scales)) : w.step_index < w.admitted.word.steps.len := by
  simp only [check_window, Admitted.impl.word, bind_tc_ok] at run
  exact lt_of_not_ge (passed_guard run).1

/-- Each public two-rate accessor returns its submitted data or the verdict
produced by the residual check on that window and its spectral coverage. -/
theorem two_rate_of_verify {admitted : Admitted} {index : Usize} {deadline : Ratio}
    {frame : SpectralFrame} {cert : TwoRateCertificate} {out : TwoRateReplay}
    (run : verify_two_rate admitted index deadline frame cert = ok (.Ok out)) :
    TwoRateReplay.impl.window out = ok ⟨admitted, index, deadline, frame.spacing⟩ ∧
    TwoRateReplay.impl.certificate out = ok cert ∧
    ∃ scales both verdict,
      check_window out.window frame = ok (.Ok scales) ∧
      two_rate_cover frame.degrees cert.lower_degree cert.upper_degree = ok (.Ok both) ∧
      check_residual scales cert both = ok (some verdict) ∧
      TwoRateReplay.impl.verdict out = ok verdict := by
  unfold verify_two_rate at run
  obtain ⟨_, run⟩ := passed_guard run
  obtain ⟨_, run⟩ := passed_guard run
  obtain ⟨_, run⟩ := passed_guard run
  obtain ⟨scales, windowRun, run⟩ := passed_stage run (fun _ => rfl)
  obtain ⟨both, coverRun, run⟩ := passed_stage run (fun _ => rfl)
  obtain ⟨o, residualRun, run⟩ := bind_ok_iff.mp run
  cases o with
  | none => cases run
  | some verdict =>
    cases run
    exact ⟨rfl, rfl, scales, both, verdict, windowRun, coverRun, residualRun, rfl⟩

/-- Success returns exactly the submitted grouped certificate after replaying
its shape, spectral cover and grouped checks for the same window. -/
theorem grouped_of_verify {admitted : Admitted} {index : Usize} {deadline : Ratio}
    {frame : SpectralFrame} {cert : grouped.GroupedCertificate} {out : GroupedReplay}
    (run : verify_grouped admitted index deadline frame cert = ok (.Ok out)) :
    GroupedReplay.impl.window out = ok ⟨admitted, index, deadline, frame.spacing⟩ ∧
    GroupedReplay.impl.certificate out = ok cert ∧
    grouped.check_group_shape cert = ok (.Ok ()) ∧
    ∃ scales, check_window out.window frame = ok (.Ok scales) ∧
      grouped_cover frame.degrees cert.degrees = ok (.Ok ()) ∧
      grouped.check_grouped scales.gamma scales.span cert = ok (.Ok ()) := by
  unfold verify_grouped at run
  obtain ⟨⟨⟩, shapeRun, run⟩ := passed_stage run (fun _ => rfl)
  obtain ⟨scales, windowRun, run⟩ := passed_stage run (fun _ => rfl)
  obtain ⟨⟨⟩, coverRun, run⟩ := passed_stage run (fun _ => rfl)
  obtain ⟨⟨⟩, groupedRun, run⟩ := passed_stage run (fun _ => rfl)
  cases run
  exact ⟨rfl, rfl, shapeRun, scales, windowRun, coverRun, groupedRun⟩

/-- The returned atom support, local masses and corrected group weights are
the precise slices submitted to the native grouped entry point. -/
theorem grouped_law_of_verify {admitted : Admitted} {index : Usize} {deadline : Ratio}
    {frame : SpectralFrame} {cert : grouped.GroupedCertificate} {out : GroupedReplay}
    (run : verify_grouped admitted index deadline frame cert = ok (.Ok out)) :
    out.certificate.nodes = cert.nodes ∧
    out.certificate.local_weights = cert.local_weights ∧
    out.certificate.corrected_weights = cert.corrected_weights := by
  have same : out.certificate = cert := Result.ok.inj (grouped_of_verify run).2.1
  rw [same]
  exact ⟨rfl, rfl, rfl⟩

/-- Anchor replay retains the submitted certificate and uses the same window
and spectral cover as the successful native checks. -/
theorem anchors_of_verify {admitted : Admitted} {index : Usize} {deadline : Ratio}
    {frame : SpectralFrame} {cert : anchors.AnchorCertificate} {out : AnchorReplay}
    (run : verify_anchors admitted index deadline frame cert = ok (.Ok out)) :
    AnchorReplay.impl.window out = ok ⟨admitted, index, deadline, frame.spacing⟩ ∧
    AnchorReplay.impl.certificate out = ok cert ∧
    anchors.check_anchor_shape cert = ok (.Ok ()) ∧
    ∃ scales, check_window out.window frame = ok (.Ok scales) ∧
      grouped_cover frame.degrees cert.degrees = ok (.Ok ()) ∧
      anchors.check_anchors scales.gamma scales.span cert = ok (.Ok ()) := by
  unfold verify_anchors at run
  obtain ⟨⟨⟩, shapeRun, run⟩ := passed_stage run (fun _ => rfl)
  obtain ⟨scales, windowRun, run⟩ := passed_stage run (fun _ => rfl)
  obtain ⟨⟨⟩, coverRun, run⟩ := passed_stage run (fun _ => rfl)
  obtain ⟨⟨⟩, anchorRun, run⟩ := passed_stage run (fun _ => rfl)
  cases run
  exact ⟨rfl, rfl, shapeRun, scales, windowRun, coverRun, anchorRun⟩

/-- The same packed state in the window extraction. -/
def windowState (s : MaxBackwardEulerWordSource.euler_word.State) : State :=
  ⟨s.numerators, s.denominator⟩

private def windowHeader (h : MaxBackwardEulerWordSource.euler_word.StepHeader) : StepHeader :=
  ⟨h.generator_denominator, ⟨h.duration.numerator, h.duration.denominator⟩, h.next_denominator⟩

/-- Copy the single Rust word between the namespaces of the two extractions.
The packed buffers are shared and the header conversion preserves list order. -/
def windowWord (w : MaxBackwardEulerWordSource.euler_word.Word) : Word :=
  ⟨windowState w.initial, ⟨w.steps.val.map windowHeader, by simpa using w.steps.property⟩,
    w.generators, w.endpoints⟩

/-- The word verifier's admission in the type of the native window entry points. -/
def windowAdmitted (a : MaxBackwardEulerWordSource.euler_word.Admitted) : Admitted :=
  ⟨windowWord a.word, windowState a.terminal⟩

/-- A successful native word admission supplies the original submitted word
and its proved terminal state to window replay. -/
theorem admission_of_word_verify {w : MaxBackwardEulerWordSource.euler_word.Word}
    {a : MaxBackwardEulerWordSource.euler_word.Admitted}
    (run : MaxBackwardEulerWordSource.euler_word.verify w = ok (.Ok a)) :
    windowAdmitted a =
      ⟨windowWord w, windowState (BackwardEulerWordCapture.stateAt w w.steps.val.length)⟩ := by
  have checked := BackwardEulerWordCapture.checked_of_verify run
  unfold windowAdmitted
  rw [checked.word, checked.terminal]

/-- Asking for the first index past the end of any admitted word with a
well-formed pair of degrees yields the native step-index error. -/
theorem two_rate_first_past_end (admitted : Admitted) (deadline : Ratio) (frame : SpectralFrame) :
    verify_two_rate admitted admitted.word.steps.len deadline frame ⟨1#u64, 2#u64, 0#u32⟩ =
      ok (.Err .StepOutOfBounds) := by
  have outside : check_window ⟨admitted, admitted.word.steps.len, deadline, frame.spacing⟩ frame =
      ok (.Err .StepOutOfBounds) := by
    simp only [check_window, Admitted.impl.word, bind_tc_ok, ge_iff_le, le_refl, if_true]
  have ordered : ¬ (1#u64 : U64) ≥ 2#u64 := by decide
  have orderBound : ¬ (0#u32 : U32) > MAX_TAYLOR_ORDER := by with_unfolding_all decide
  simp only [verify_two_rate, show (1#u64 : U64) ≠ 0#u64 by decide, ordered, orderBound,
    if_false, outside, bind_tc_ok]

/-- info: 'Max.BackwardEulerWindowCapture.two_rate_of_verify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms two_rate_of_verify

/-- info: 'Max.BackwardEulerWindowCapture.grouped_of_verify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms grouped_of_verify

/-- info: 'Max.BackwardEulerWindowCapture.anchors_of_verify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms anchors_of_verify

/-- info: 'Max.BackwardEulerWindowCapture.admission_of_word_verify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms admission_of_word_verify

end Max.BackwardEulerWindowCapture
