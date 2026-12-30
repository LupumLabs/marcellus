import Navier.RK3Capture.ScalarRates
import Navier.RK3Capture.WallArea
import Navier.RK3Capture.WallRates
import Navier.StaggeredCapture.HeldGradient

/-! Account for every active wall evaluation on the same scalar samples as the step. -/

namespace Navier.RK3Capture

open Aeneas Aeneas.Std NavierRK3Capture rk3 Navier.StaggeredCapture
open Navier.ExactSumCapture (realValue)
open Finset Weighted

set_option autoImplicit false
noncomputable section

variable {A C : Type} {k : Sample}

namespace Inflow

abbrev Rows := Stage → List (Slice U64)

namespace End

variable (rows : Rows) (g : U64) (plane : Finset C) (c : Stage → C → U64)

/-- Zero diffusivity bypasses even a held row whose sum would overflow. -/
def Scanned : End k → Prop
  | .held wall gradient => ∀ pos : 0 < k.value, ∀ s,
      HeldRow.Measured wall.bits g (rows s) plane (c s) (gradient pos s).bits
  | _ => True

def scanCost (n : ℕ) (s : Stage) : End k → ℝ
  | .held wall _ =>
    if 0 < k.value then
      if hn : 0 < n then k.value * (n * (HeldRow.gradient wall.bits g (rows s) hn).radius)
      else 0
    else 0
  | _ => 0

theorem scan_error {e : End k} (scanned : e.Scanned rows g plane c) (s : Stage) :
    |e.gradientError s (realValue g) plane (realValue ∘ c s)| ≤ e.scanCost rows g plane.card s := by
  cases e with
  | held wall gradient =>
    by_cases pos : 0 < k.value
    · have h := scanned pos s
      rw [gradientError, dif_pos pos, scanCost, if_pos pos, dif_pos h.positive, abs_mul, abs_of_pos pos]
      exact mul_le_mul_of_nonneg_left (h.error (gradient pos s).finite) pos.le
    · simp [gradientError, scanCost, pos]
  | _ => simp [gradientError, scanCost]

end End

/-- Each side supplies rows only when the held scan is active.
Both ends share the same height and face count. -/
structure Plane where
  spacing : Sample
  positive : 0 < spacing.value
  lower : Rows
  upper : Rows

variable [Fintype C] {m : Mesh A C} {w : Walls m}

namespace Plane

variable (d : Plane) (w : Walls m) (v : Sample) (x : Binary64.Field C) (a : A) (g : U64)

def Scanned : Axis k → Prop
  | none => True
  | some pair =>
    WallArea.Geometry v d.spacing (seam w a).card g pair.area ∧
    pair.lower.Scanned d.lower g (seam w a) x.sample ∧
    pair.upper.Scanned d.upper g (seam w a) (fun s i => x.sample s (m.prev a i))

def charge (s : Stage) : Axis k → ℝ
  | none => 0
  | some pair =>
    let n := (seam w a).card
    WallArea.allowance v d.spacing n d.positive.ne' *
        |pair.lower.intensity s + pair.upper.intensity s| +
      |v.value * realValue g| *
        (pair.lower.scanCost d.lower g n s + pair.upper.scanCost d.upper g n s)

variable {d w v x a g}

theorem error {b : Axis k} (same : realValue g = m.g a) (run : d.Scanned w v x a g b) (s : Stage) :
    |areaError w v.value s a b + gradientError w v.value x.step s a b| ≤ d.charge w v a g s b := by
  cases b with
  | none => simp [areaError, gradientError, charge]
  | some pair =>
    obtain ⟨area, lo, hi⟩ := run
    rw [areaError, gradientError, charge, ← same]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    apply add_le_add (mul_le_mul_of_nonneg_right area.error (abs_nonneg _))
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (abs_add_le _ _).trans (add_le_add (End.scan_error _ _ _ _ lo s)
      (End.scan_error _ _ _ _ hi s))

end Plane
end Inflow

namespace Transport

variable [Fintype C] [Fintype A] {m : Mesh A C} {w : Walls m}
  (p : Transport w k) (v : Sample) (x : Binary64.Field C) (d : A → Inflow.Plane)

def Scanned : Prop :=
  ∀ a, (d a).Scanned w v x a (p.g a) (p.boundary a)

def wallCost (s : Stage) := ∑ a, (d a).charge w v a (p.g a) s (p.boundary a)

theorem Scanned.error (run : p.Scanned v x d) (s : Stage) :
    |Inflow.evaluation w v.value x.step p.boundary s| ≤ p.wallCost v d s :=
  (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun a _ => Inflow.Plane.error (p.spacing a) (run a) s)

end Transport

/-- info: 'Navier.RK3Capture.Inflow.End.scan_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Inflow.End.scan_error

/-- info: 'Navier.RK3Capture.Inflow.Plane.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Inflow.Plane.error

/-- info: 'Navier.RK3Capture.Transport.Scanned.error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Transport.Scanned.error

end
end Navier.RK3Capture
