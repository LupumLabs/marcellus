import Max.Frontiers.SixthMomentSeparatorRegressions
import Max.Contact.TraceTransferCertificates
import Max.Contact.TraceTransferSeparation

/-! The asymmetric tetrahedral fixture's eight exact evaluations replay through the general obstruction theorem. -/

namespace Max.TraceTransferSeparationRegressions

open Max.SixthMomentSeparatorRegressions (leftPatch rightPatch)
open Max.TraceTransferSeparation

set_option autoImplicit false

private noncomputable def leftSamples : Fin 4 → Sample ℝ :=
  ![⟨1 / 5, 1, -2, 7⟩, ⟨1, 1, 0, 35⟩, ⟨1 / 5, 1, 2, 21⟩, ⟨1 / 17, 1, 4, 1⟩]

private noncomputable def rightSamples : Fin 4 → Sample ℝ :=
  ![⟨-3 / 10, 1, -3, 1⟩, ⟨-1 / 2, 1, -1, 21⟩, ⟨1 / 2, 1, 1, 35⟩, ⟨3 / 10, 1, 3, 7⟩]

private theorem matched : MatchedMoments leftSamples rightSamples := by
  intro r
  fin_cases r <;> norm_num [pairing, leftSamples, rightSamples, Fin.sum_univ_succ]

private theorem negativePairing :
    pairing leftSamples leftPatch + pairing rightSamples rightPatch =
      -42467168468723421 / 3771495156250000 := by
  norm_num [pairing, leftSamples, rightSamples, leftPatch, rightPatch, Fin.sum_univ_succ]

theorem no_polynomial_transfer (p : MvPolynomial (Fin 2) ℝ) :
    ¬ ((∀ x s t, 0 ≤ leftPatch x s t + MvPolynomial.eval ![s, t] p) ∧
       (∀ y s t, 0 ≤ rightPatch y s t - MvPolynomial.eval ![s, t] p)) := by
  apply Max.TraceTransferSeparation.no_polynomial_transfer matched
  · rw [negativePairing]
    norm_num
  · intro a x s t
    simp only [leftPatch, smul_eq_mul]
    ring
  · intro a y s t
    simp only [rightPatch, smul_eq_mul]
    ring

open Max.TraceTransferCertificates in
/-- The same patches pass rational replay with the checked zero extension. -/
theorem accepted_rational_transfer :
    ∃ q : RationalTransfer,
      q.Accepted (fun x z => leftPatch x z.1 z.2) (fun y z => rightPatch y z.1 z.2) := by
  let q : RationalTransfer := ⟨MvPolynomial.X 0 ^ 8, 1, MvPolynomial.isHomogeneous_X_pow _ _⟩
  refine ⟨q, (q.accepted_iff).mpr ⟨?_, ?_⟩⟩
  · intro x z
    simpa [q, RationalTransfer.value_eq_div, RationalTransfer.denominator,
      RationalTransfer.evalNumerator, traceNormSq] using
      (Max.SixthMomentSeparatorRegressions.rational_transfer x 0 z.1 z.2).1
  · intro y z
    simpa [q, RationalTransfer.value_eq_div, RationalTransfer.denominator,
      RationalTransfer.evalNumerator, traceNormSq] using
      (Max.SixthMomentSeparatorRegressions.rational_transfer 0 y z.1 z.2).2

end Max.TraceTransferSeparationRegressions

/-- info: 'Max.TraceTransferSeparationRegressions.no_polynomial_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.TraceTransferSeparationRegressions.no_polynomial_transfer
