import Mhd.Bridges.HallReversal.CellNorm
import Mhd.Bridges.HallReversal.Compact
import Mhd.Bridges.HallReversal.Triangle
import Mhd.Hall.Reversal.Walk

/-! Register each captured choice with its exact geometry, preparation,
and error budget. The two analytic obligations are the checked integrals. -/

namespace Mhd.HallReversal.Check

open Mhd.Generated.HallReversal
open Aeneas Aeneas.Std Result
open Profile CellLift Graded

def profile : GradedCell → Case
  | .Sharp64 => ⟨64, false, by decide⟩
  | .Ramp64 => ⟨64, true, by decide⟩
  | .Sharp32 => ⟨32, false, by decide⟩
  | .Ramp32 => ⟨32, true, by decide⟩

def orbit (c : Case) : IncidentOrbit := if c.ramp then .Critical else .Abrupt

def columns : GradedCell → ColumnSquares
  | .Sharp64 => ⟨100000#u32, 2#u32, 54#u32⟩
  | .Ramp64 => ⟨100000#u32, 2#u32, 166#u32⟩
  | .Sharp32 => ⟨100000#u32, 5#u32, 216#u32⟩
  | .Ramp32 => ⟨100000#u32, 6#u32, 646#u32⟩

def target (g : GradedCell) (b : QuarterBound) : Prop :=
  match g with
  | .Sharp64 => b.upper.val * 100 < 12 * 1000000000000000000
  | .Ramp64 => 54 * 1000000000000000000 < b.lower.val * 100
  | .Sharp32 => b.upper.val * 100 < 22 * 1000000000000000000
  | .Ramp32 => 48 * 1000000000000000000 < b.lower.val * 100

theorem graded_quarter_spec (g : GradedCell) :
    ∃ b, graded_quarter g = ok b ∧
      quarter_turn (orbit (profile g)) (columns g) = ok (.Ok b) ∧ target g b := by
  have h : ∃ b, quarter_turn (orbit (profile g)) (columns g) = ok (.Ok b) ∧ target g b := by
    cases g
    · obtain ⟨b, run, _, _, _, ht⟩ := compact_abrupt_64.2
      exact ⟨b, run, ht⟩
    · obtain ⟨b, run, _, _, _, ht⟩ := compact_critical_64.2
      exact ⟨b, run, ht⟩
    · obtain ⟨b, run, _, _, _, ht⟩ := compact_abrupt_32.2
      exact ⟨b, run, ht⟩
    · obtain ⟨b, run, _, _, _, ht⟩ := compact_critical_32.2
      exact ⟨b, run, ht⟩
  obtain ⟨b, run, ht⟩ := h
  refine ⟨b, ?_, run, ht⟩
  have hs : (columns g).scale ≠ 0#u32 := by cases g <;> decide
  rw [quarter_turn, if_neg hs] at run
  rw [show graded_quarter g = enclose (orbit (profile g)) (columns g) by cases g <;> rfl]
  cases he : enclose (orbit (profile g)) (columns g) <;> rw [he] at run <;>
    simp at run
  subst_vars
  rfl

noncomputable def columnMass (c : Case) (z : PairState) : ℝ :=
  ∫ s in (0 : ℝ)..1, ‖lift (θ c) (ε c) (reciprocal (ν c) (K c))
    (load triangle (ω c) (damping (orbit c) (ω c)) z) s - embed triangle z s‖ ^ 2

theorem column_of_check {c : Case} {second : Bool} {budget : ℕ} {ts : List Trial}
    (ok : check c second budget ts = true) :
    100000 * columnMass c (if second then !₂[0, 1] else !₂[1, 0]) ≤ (budget : ℝ) := by
  let z : PairState := if second then !₂[0, 1] else !₂[1, 0]
  have he : embed triangle z = reference second := by
    funext s
    cases second <;> simp [z, embed, triangle, reference]
  have hf : load triangle (ω c) (damping (orbit c) (ω c)) z = forcing c second := by
    funext s
    cases second <;> cases hr : c.ramp <;>
      simp [z, load, embed, triangle, companionGenerator, forcing, orbit, hr, damping] <;> ring
  change 100000 * columnMass c z ≤ _
  rw [columnMass, hf, he]
  exact check_sound ok

end Mhd.HallReversal.Check
