import Navier.Endpoint.JointGuard.Isolation
import Navier.Endpoint.JointGuard.NonlinearReplay.Stopping

/-! One-sided numerical overstatement is enough to transport the enlarged antecedent. -/

namespace Navier.Endpoint.JointGuard

open Set
open scoped NNReal

variable {History Label : Type*} {reference : History} {n : ℕ} {lower upper : ℝ}
  {family : ReferenceFamily History reference} {guard : History → ℝ → Label → ℝ}
  {k : Label} {cover : ClosedCover n lower upper}

namespace NonlinearReplay

private theorem bracketUpperError_nonneg (blocks : ℕ+) : 0 ≤ bracketUpperError blocks := by
  unfold bracketUpperError affineAllowance physicalBridgeBudget
  rw [bracket_forcing_budget]
  unfold fluxRounding
  positivity

/-- Use the proved bracket budgets on a covering interpretation of the numerical rows.
The result feeds the existing attained bracket and first-reach theorems. -/
theorem isolation_of_bracket_rows (blocks : ℕ+) (targets : MeetsBracketTargets blocks)
    (Row : Fin n → Type*) (storedK : (c : Fin n) → Row c → ℝ)
    (storedGap : (c : Fin n) → Row c → Label → ℝ) (etaK : Fin n → ℝ≥0)
    (interpreted : ∀ c, ∀ h ∈ family.members, ∀ t ∈ Icc (cover.left c) (cover.right c),
      ∃ row : Row c, storedK c row - guard h t k ≤ etaK c ∧
        ∀ i, i ≠ k → storedGap c row i - (guard h t k - guard h t i) ≤ bracketUpperError blocks)
    (gapLower : ∀ c (row : Row c) i, i ≠ k → bracketLowerGap blocks ≤ storedGap c row i) :
    ConditionalIsolation family guard k cover (fun _ _ => bracketReserve blocks) := by
  let etaGap : Fin n → Label → ℝ≥0 :=
    fun _ _ => ⟨bracketUpperError blocks, bracketUpperError_nonneg blocks⟩
  refine ConditionalIsolation.of_signedRows Row storedK storedGap etaK etaGap
    (fun _ _ _ => (by norm_num : (0 : ℝ) < 1 / 1000).trans_le targets.2.2) ?_ ?_
  · intro c h member t inCell
    obtain ⟨row, leading, gaps⟩ := interpreted c h member t inCell
    refine ⟨row, leading, ?_⟩
    intro i different
    change storedGap c row i - bracketUpperError blocks ≤ guard h t k - guard h t i
    linarith only [gaps i different]
  · intro c row _ i different
    change bracketReserve blocks + bracketUpperError blocks ≤ storedGap c row i
    unfold bracketReserve
    linarith only [gapLower c row i different]

end NonlinearReplay

end Navier.Endpoint.JointGuard
