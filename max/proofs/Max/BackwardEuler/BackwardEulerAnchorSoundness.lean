import Max.BackwardEuler.BackwardEulerAnchorCapture
import Max.BackwardEuler.BackwardEulerAnchorChecks
import Max.BackwardEuler.BackwardEulerMomentBoundedReplay
import Max.BackwardEuler.BackwardEulerWindowSpectrum

/-! # Soundness of the Rust-admitted compact Euler anchor law -/

namespace Max.BackwardEulerAnchorSoundness

open Aeneas Aeneas.Std Result
open MaxBackwardEulerWindowSource.euler_word.window
open MaxBackwardEulerWindowSource.euler_word.window.arithmetic
open Max.BackwardEulerAnchorCapture
open Max.BackwardEulerAnchorChecks
open Max.BackwardEulerMomentBoundedReplay (Horizon taylorSum_cast taylor_cutoff_iff)
open Max.BackwardEulerWindowArithmetic
open Max.BackwardEulerWindowCapture
open Max.BackwardEulerWindowSpectrum (CheckedWindow checkedWindow_of_check deadlineTime stepDuration stepMatrix)
open Max.LossRelative (implicitEuler exactFlow)
open Set

set_option autoImplicit false

/-- The compact exact law on the original packed table and its per-record support bound. -/
structure AnchorLaw (gamma span : Fraction) (cert : anchors.AnchorCertificate) : Prop where
  shape : AnchorShape cert
  support : AnchorSupport cert span
  taylor_support : ∀ j : Fin (nodeCount cert),
    (Horizon.taylor (fractionValue span)).cutoff cert.taylor_order.val ≤ node cert j
  radius_pos : 0 < ratioValue cert.radius
  exactLaw : (decoded cert).ExactLaw support.table (degree cert) (target gamma cert)

/-- Each native acceptance route establishes the exact anchor law. -/
theorem check_anchors_spec {gamma span : Fraction} {cert : anchors.AnchorCertificate}
    (gammaValid : fractionValid gamma) (spanValid : fractionValid span)
    (shapeRun : anchors.check_anchor_shape cert = ok (.Ok ()))
    (run : anchors.check_anchors gamma span cert = ok (.Ok ())) : AnchorLaw gamma span cert := by
  have stages := anchor_stages_of_check run
  have support := check_support_spec spanValid stages.support
  have cutoff (j : Fin (nodeCount cert)) :
      (Horizon.taylor (fractionValue span)).cutoff cert.taylor_order.val ≤ node cert j := by
    have h := check_support_taylor spanValid stages.support j
    change 1 ≤ (node cert j : ℝ) * Max.LossRelative.taylorLower _ _ at h
    rw [Max.LossRelative.taylorLower, ← taylorSum_cast] at h
    exact (taylor_cutoff_iff (fractionValue_nonneg span) _ _).2 (by exact_mod_cast h)
  have ⟨nonneg, stochastic, used⟩ := check_mixing_spec stages.mixing
  have ⟨first, inverse⟩ := check_inverse_spec stages.inverse
  have row (i : Fin (degreeCount cert)) (k : Fin (width cert)) :
      (decoded cert).trueAnchors support.table (degree cert) i.succ k =
        ∑ j : Fin (nodeCount cert), (decoded cert).mix j k * node cert j ^ degree cert i := by
    simp only [Max.BackwardEulerMomentAnchors.Certificate.trueAnchors, Matrix.mul_apply,
      Max.BackwardEulerMomentAnchors.powerMatrix, Fin.cases_succ]
    exact Finset.sum_congr rfl (fun j _ => mul_comm (node cert j ^ degree cert i) ((decoded cert).mix j k))
  refine ⟨check_anchor_shape_spec shapeRun, support, cutoff, stages.radius_pos, ?_⟩
  cases stages.checks with
  | exact fitRun massRun =>
    have fits := check_zero_error_spec fitRun
    refine (decoded cert).exact_law_of_fitted_equality support.table (degree cert) (target gamma cert)
      nonneg used inverse (check_fitted_masses_spec gammaValid massRun) ?_
    ext i k
    induction i using Fin.cases with
    | zero =>
      rw [first]
      simpa only [Max.BackwardEulerMomentAnchors.Certificate.trueAnchors, Matrix.mul_apply,
        Max.BackwardEulerMomentAnchors.powerMatrix, Fin.cases_zero, one_mul] using stochastic k
    | succ i => exact (row i k).trans (fits i k).symm
  | linear one radius valid value facetRun displacementRun =>
    have ⟨mass, facets⟩ := check_linear_facets_spec gammaValid one valid facetRun
    have displacement := check_linear_displacements_spec valid one displacementRun
    change fractionValue radius = (decoded cert).radius at value
    exact (decoded cert).exact_law_of_displacement support.table (degree cert) (target gamma cert)
      nonneg stochastic used first inverse mass (fun k => by simpa only [value] using facets k)
      (fun k => by simpa only [row, value] using displacement k)
  | squared checked =>
    obtain ⟨squared, valid, value, facetRun, displacementRun⟩ := checked
    have ⟨mass, facets⟩ := check_facets_spec gammaValid valid facetRun
    have displacement := check_displacements_spec valid displacementRun
    change fractionValue squared = (decoded cert).radius ^ 2 at value
    exact (decoded cert).exact_law_of_displacement support.table (degree cert) (target gamma cert)
      nonneg stochastic used first inverse mass (fun k => by simpa only [value] using facets k)
      (fun k => by simpa only [row, value] using displacement k)

/-- The checked support and exact law belong to the selected step of the
verified word, with the submitted spacing and physical deadline. -/
theorem anchors_of_verify_sound {w : MaxBackwardEulerWordSource.euler_word.Word}
    {a : MaxBackwardEulerWordSource.euler_word.Admitted}
    (wordRun : MaxBackwardEulerWordSource.euler_word.verify w = ok (.Ok a))
    {index : Usize} {deadline : Ratio} {frame : SpectralFrame} {cert : anchors.AnchorCertificate}
    {out : AnchorReplay}
    (run : verify_anchors (windowAdmitted a) index deadline frame cert = ok (.Ok out)) :
    ∃ (k : Fin w.steps.val.length) (scales : Scales), k.val = index.val ∧
      CheckedWindow w k deadline frame scales ∧ AnchorLaw scales.gamma scales.span out.certificate ∧
      implicitEuler (stepMatrix w k) (stepDuration w k) ∈
        convexHull ℝ (exactFlow (stepMatrix w k) '' Iic (deadlineTime deadline)) := by
  obtain ⟨windowEq, certEq, shapeRun, scales, windowRun, coverRun, anchorRun⟩ := anchors_of_verify run
  rw [show out.window = _ from Result.ok.inj windowEq] at windowRun
  obtain ⟨k, indexEq, checked⟩ := checkedWindow_of_check wordRun windowRun
  have law := check_anchors_spec checked.gamma_valid checked.span_valid shapeRun anchorRun
  refine ⟨k, scales, indexEq, checked, (Result.ok.inj certEq).symm ▸ law, ?_⟩
  have cover (i : Fin (Max.BackwardEulerWordCapture.dimension w)) :
      checked.psd.isHermitian.eigenvalues i = 0 ∨
        ∃ j : Fin (degreeCount cert), checked.psd.isHermitian.eigenvalues i =
          (degree cert j : ℝ) * (ratioValue frame.spacing : ℝ) := by
    rcases checked.groupedCover coverRun i with zero | ⟨j, eq⟩
    · exact Or.inl zero
    · have same : Max.BackwardEulerWindowSpectrum.degreeAt cert.degrees j.val = degree cert j := by
        unfold Max.BackwardEulerWindowSpectrum.degreeAt degree degreeAt
        cases cert.degrees.val[j.val]? <;> rfl
      exact Or.inr ⟨j, same ▸ eq⟩
  refine law.exactLaw.exactFlow_window checked.psd (stepDuration w k) (deadlineTime deadline)
    checked.spacing_pos cover (fun j => ?_) (fun i => ?_)
  · rw [← checked.span_eq]
    exact law.support.deadline j
  · unfold target
    push_cast
    rw [checked.gamma_eq, mul_assoc, mul_comm (ratioValue frame.spacing : ℝ)]

/-- info: 'Max.BackwardEulerAnchorSoundness.check_anchors_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_anchors_spec

/-- info: 'Max.BackwardEulerAnchorSoundness.anchors_of_verify_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms anchors_of_verify_sound

end Max.BackwardEulerAnchorSoundness
