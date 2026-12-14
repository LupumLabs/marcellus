import Max.Arithmetic.LedgerStepCaptureSound
import Max.Arithmetic.LedgerStepReplay

/-!
# Pair certificates from the captured replay

If the extracted kernel `ledger_step::kernel::check` accepts tables whose denominators and weight
numerator are nonzero, the decoded form `2c D - a h hᵀ - G/a` is positive semidefinite, and the
pair has the static certificate with the decoded coefficient whenever the decoded tables are the
Gram tables and reads of a spanning family. That relation is a hypothesis.
-/

namespace Max.LedgerStepCapture

open Matrix MaxLedgerStepSource RemeshingProjectionCycle RemeshingProjectionLedger
open Aeneas.Std (Result)
open scoped InnerProductSpace

set_option autoImplicit false

theorem posSemidef_of_source {K : Type*} [Field K] [LinearOrder K] [StarRing K] [TrivialStar K]
    [StarOrderedRing K] {t : ledger_step.kernel.Tables} (positive : Positive t)
    (accepted : ledger_step.kernel.check t = Result.ok (.Ok ())) :
    ((decode t).form (K := K)).PosSemidef :=
  Max.LedgerStepReplay.posSemidef_of_check (check_of_source positive accepted)

theorem pairCertificate_of_source {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {source target common : Projection H} {e : H} {t : ledger_step.kernel.Tables}
    (positive : Positive t) (accepted : ledger_step.kernel.check t = Result.ok (.Ok ()))
    (ψ : Fin (decode t).dimension → H)
    (spans : ∀ y, source y = y → common y = 0 →
      ∃ u : Fin (decode t).dimension → ℝ, ∑ i, u i • ψ i = y)
    (gram : ∀ i j, ⟪ψ i, ψ j⟫_ℝ = (decode t).gram.square (decode t).dimension i j)
    (residual : ∀ i j, ⟪ψ i - target (ψ i), ψ j - target (ψ j)⟫_ℝ =
      (decode t).residual.square (decode t).dimension i j)
    (read : ∀ i, ⟪e, ψ i - target (ψ i)⟫_ℝ = (decode t).read.vector (decode t).dimension i) :
    PairCertificate source target common e (decode t).coefficient :=
  Max.LedgerStepReplay.pairCertificate_of_check (check_of_source positive accepted) ψ spans gram
    residual read

end Max.LedgerStepCapture

/-- info: 'Max.LedgerStepCapture.check_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepCapture.check_spec

/-- info: 'Max.LedgerStepCapture.check_of_source' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepCapture.check_of_source

/-- info: 'Max.LedgerStepCapture.posSemidef_of_source' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepCapture.posSemidef_of_source

/-- info: 'Max.LedgerStepCapture.pairCertificate_of_source' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepCapture.pairCertificate_of_source
