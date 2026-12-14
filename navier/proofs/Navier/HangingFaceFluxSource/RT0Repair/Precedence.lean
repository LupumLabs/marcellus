import Navier.HangingFaceFluxSource.RT0Repair.Kernel
import Navier.HangingFaceFluxSource.Precedence

/-!
# Refusal precedence of the RT₀ repair verifier by constructor order

`VerifyFails request r` is the check of the reason `r` on its own, without the checks before it.
`verify_refusal_first_by_rank` states that the captured `leaf.verify_rt0_repair` refuses with `r`
exactly when that check fails and the check of every reason declared before `r` in
`leaf.Rt0RepairRefusal` passes (`Precedence.FirstByRank` with `ctorIdx`). It follows from
`verify_refusal_iff` by `refusalMatches_iff_first_by_rank`.
-/

open Aeneas Aeneas.Std Result

namespace Navier.HangingFaceFluxSource.RT0Repair

open NavierRt0RepairSource
open Navier.HangingFaceFluxSource.Precedence (FirstByRank)

/-- The check of each verifier reason on its own: admission, the absolute cap of an absolute
budget, and the comparison of a relative or witnessed budget. -/
def VerifyFails (request : leaf.Rt0RepairRequest) : leaf.Rt0RepairRefusal → Prop
  | .InadmissibleCandidate => ¬ AdmitsWords request.data request.candidate
  | .OverAbsoluteBudget =>
      match request.budget with
      | .Absolute cap => (cap.val : ℤ) < mismatchNumerator request.target request.candidate
      | .Relative _ _ => False
      | .Witnessed _ _ => False
  | .InsufficientRelativeEvidence =>
      match request.budget with
      | .Absolute _ => False
      | .Relative factor amplitude =>
          (factor.val : ℤ) ^ 2 *
              max 0 (dualNumerator request.target request.candidate amplitude.val)
            < mismatchNumerator request.target request.candidate * 256 ^ 2
      | .Witnessed factor witness =>
          (factor.val : ℤ) ^ 2 * max 0 (scoreNumerator request.target request.candidate witness)
            < mismatchNumerator request.target request.candidate * (15 * 256 ^ 2)

/-- The sequential refusal conditions of `RefusalMatches` are the first failure by constructor
order of the checks of `VerifyFails`. -/
theorem refusalMatches_iff_first_by_rank (request : leaf.Rt0RepairRequest)
    (r : leaf.Rt0RepairRefusal) :
    RefusalMatches request r ↔
      FirstByRank leaf.Rt0RepairRefusal.ctorIdx (VerifyFails request) r := by
  unfold FirstByRank
  constructor
  · intro h
    cases r with
    | InadmissibleCandidate => exact ⟨h, fun s hs => absurd hs (by cases s <;> decide)⟩
    | OverAbsoluteBudget =>
      refine ⟨h.2, fun s hs => ?_⟩
      cases s with
      | InadmissibleCandidate => exact not_not.2 h.1
      | OverAbsoluteBudget => exact absurd hs (by decide)
      | InsufficientRelativeEvidence => exact absurd hs (by decide)
    | InsufficientRelativeEvidence =>
      refine ⟨h.2, fun s hs => ?_⟩
      cases s with
      | InadmissibleCandidate => exact not_not.2 h.1
      | OverAbsoluteBudget =>
        have relative := h.2
        simp only [VerifyFails] at relative ⊢
        split at relative <;> simp_all
      | InsufficientRelativeEvidence => exact absurd hs (by decide)
  · rintro ⟨fails, passes⟩
    cases r with
    | InadmissibleCandidate => exact fails
    | OverAbsoluteBudget =>
      exact ⟨not_not.1 (passes .InadmissibleCandidate (by decide)), fails⟩
    | InsufficientRelativeEvidence =>
      exact ⟨not_not.1 (passes .InadmissibleCandidate (by decide)), fails⟩

/-- The captured verifier refuses with `r` exactly when the check of `r` fails and the check of
every reason declared before `r` passes. -/
theorem verify_refusal_first_by_rank (request : leaf.Rt0RepairRequest)
    (r : leaf.Rt0RepairRefusal) :
    leaf.verify_rt0_repair request = .ok (.Err r) ↔
      FirstByRank leaf.Rt0RepairRefusal.ctorIdx (VerifyFails request) r :=
  (verify_refusal_iff request r).trans (refusalMatches_iff_first_by_rank request r)

end Navier.HangingFaceFluxSource.RT0Repair
