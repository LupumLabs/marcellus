import Max.Arithmetic.LedgerStepCaptureCertificate
import Max.Arithmetic.LedgerStepCaptureVerify

/-!
# Pair certificates from the captured public entry

If the extracted `max::ledger_step::verify` accepts a public step, the decoded form
`2c D - a h hᵀ - G/a` is positive semidefinite, and the pair has the static certificate with the
decoded coefficient whenever the decoded tables are the Gram tables and reads of a spanning
family. That relation is a hypothesis; no positivity hypothesis remains.
-/

namespace Max.LedgerStepCapture

open Matrix MaxLedgerStepSource RemeshingProjectionCycle RemeshingProjectionLedger
open Aeneas.Std (Result)
open scoped InnerProductSpace

set_option autoImplicit false

theorem posSemidef_of_verify {K : Type*} [Field K] [LinearOrder K] [StarRing K] [TrivialStar K]
    [StarOrderedRing K] {s : ledger_step.Step} {a : ledger_step.Admitted}
    (accepted : ledger_step.verify s = Result.ok (.Ok a)) :
    ((decodeStep s).form (K := K)).PosSemidef :=
  Max.LedgerStepReplay.posSemidef_of_check (check_of_verify accepted)

theorem pairCertificate_of_verify {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {source target common : Projection H} {e : H} {s : ledger_step.Step}
    {a : ledger_step.Admitted} (accepted : ledger_step.verify s = Result.ok (.Ok a))
    (ψ : Fin (decodeStep s).dimension → H)
    (spans : ∀ y, source y = y → common y = 0 →
      ∃ u : Fin (decodeStep s).dimension → ℝ, ∑ i, u i • ψ i = y)
    (gram : ∀ i j, ⟪ψ i, ψ j⟫_ℝ = (decodeStep s).gram.square (decodeStep s).dimension i j)
    (residual : ∀ i j, ⟪ψ i - target (ψ i), ψ j - target (ψ j)⟫_ℝ =
      (decodeStep s).residual.square (decodeStep s).dimension i j)
    (read : ∀ i,
      ⟪e, ψ i - target (ψ i)⟫_ℝ = (decodeStep s).read.vector (decodeStep s).dimension i) :
    PairCertificate source target common e (decodeStep s).coefficient :=
  Max.LedgerStepReplay.pairCertificate_of_check (check_of_verify accepted) ψ spans gram
    residual read

end Max.LedgerStepCapture

/-- info: 'Max.LedgerStepCapture.verify_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepCapture.verify_spec

/-- info: 'Max.LedgerStepCapture.verify_accessors' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepCapture.verify_accessors

/-- info: 'Max.LedgerStepCapture.check_of_verify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepCapture.check_of_verify

/-- info: 'Max.LedgerStepCapture.posSemidef_of_verify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepCapture.posSemidef_of_verify

/-- info: 'Max.LedgerStepCapture.pairCertificate_of_verify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.LedgerStepCapture.pairCertificate_of_verify
