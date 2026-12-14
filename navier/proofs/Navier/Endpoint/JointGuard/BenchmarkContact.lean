import Navier.Endpoint.JointGuard.Isolation
import Navier.Endpoint.JointGuard.Overlap
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact first contact for the two fixed physical integrals in the manufactured family. -/

namespace Navier.Endpoint.JointGuard.DirectionalBenchmark

open Set

noncomputable section

def physicalGuardPair (a b time : ℝ) : Fin 2 → ℝ :=
  ![physicalGuardOne a b time, physicalGuardTwo a b time]

/-- The attained first time varies with the shared parameter. The companion is strictly
negative there and throughout the earlier prefix. -/
theorem manufactured_first_contact (a b : ℝ) (aBound : |a| ≤ 1 / 20) (bBound : |b| ≤ 1 / 100) :
    ∃ t ∈ Icc (2 / 5 : ℝ) (3 / 5), t = 1 / 2 - 2 * a ∧
      FirstContact (physicalGuardPair a b) 0 t ∧
      FirstReach.IsFirstReach (fun s => physicalGuardPair a b s 0) 0 t ∧
      physicalGuardPair a b t 0 = 0 ∧ contactLabels (physicalGuardPair a b) t = {0} := by
  let t : ℝ := 1 / 2 - 2 * a
  have inside : t ∈ Icc (2 / 5 : ℝ) (3 / 5) := by
    have bounds := abs_le.mp aBound
    exact ⟨by dsimp [t]; linarith only [bounds.2], by dsimp [t]; linarith only [bounds.1]⟩
  have zero : physicalGuardOne a b t = 0 := by
    rw [physical_guard_one]
    dsimp [t]
    ring
  have before (s : ℝ) (earlier : s < t) : physicalGuardOne a b s < 0 := by
    rw [physical_guard_one]
    dsimp [t] at earlier
    linarith only [earlier]
  have gap (s : ℝ) : (79 / 8000 : ℝ) ≤ physicalGuardOne a b s - physicalGuardTwo a b s :=
    (physical_gap_bounds a b s bBound).1
  have first : FirstContact (physicalGuardPair a b) 0 t := by
    refine ⟨by linarith only [inside.1], ⟨0, zero.ge⟩, ?_⟩
    intro s hs i
    fin_cases i
    · exact before s hs.2
    · change physicalGuardTwo a b s < 0
      linarith only [before s hs.2, gap s]
  refine ⟨t, inside, rfl, first, first.isolate zero.le ?_⟩
  intro i different
  fin_cases i
  · exact (different rfl).elim
  · change physicalGuardTwo a b t < 0
    linarith only [gap t, zero]

end

end Navier.Endpoint.JointGuard.DirectionalBenchmark
