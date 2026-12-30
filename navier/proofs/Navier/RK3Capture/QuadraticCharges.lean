import Navier.RK3Capture.Kinetic
import Navier.RK3Capture.UpdateDrift

/-! Propagate write errors into kinetic energy, retaining cancellation in each coefficient. -/

namespace Navier.RK3Capture

open NavierRK3Capture rk3

set_option autoImplicit false
noncomputable section

namespace Step

variable {C : Type} (v : Step C) (dt : ℝ)

/-- A write changes the final energy and the velocities used to
charge subsequent work. Combine the coefficients before taking
absolute values. -/
def sensitivity (i : C) : Stage → ℝ
  | .First => v.after i - dt * (v.rate .Second i + v.rate .Third i)
  | .Second => v.after i - dt * v.rate .Third i
  | .Third => v.after i

theorem regroup (i : C) :
    v.quadraticDrift dt i =
      writes (fun s => v.sensitivity dt i s * v.updateError dt i s) -
        v.updateDrift dt i ^ 2 / 2 := by
  simp only [quadraticDrift, updateDrift, sampleDrift, integrate, writes, sensitivity]
  ring

def workCost (charge : Stage → C → ℝ) (i : C) :=
  writes fun s => |v.sensitivity dt i s| * charge s i

def squareCost (charge : Stage → C → ℝ) (i : C) := driftCost charge i ^ 2 / 2

variable {v dt} {charge : Stage → C → ℝ} (h : v.Bounded dt charge)
include h

theorem Bounded.work (i : C) :
    |writes (fun s => v.sensitivity dt i s * v.updateError dt i s)| ≤
      v.workCost dt charge i := by
  apply writes_bound
  intro s
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h s i) (abs_nonneg _)

/-- Only the lower endpoint needs a quadratic allowance when
expressing the coefficients in terms of the measured final value. -/
theorem Bounded.interval (i : C) :
    -(v.workCost dt charge i + squareCost charge i) ≤ v.quadraticDrift dt i ∧
      v.quadraticDrift dt i ≤ v.workCost dt charge i := by
  have lo := (abs_le.mp (h.work i)).1
  have hi := (abs_le.mp (h.work i)).2
  have sq : v.updateDrift dt i ^ 2 / 2 ≤ squareCost charge i := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.drift i) 2
  rw [regroup]
  constructor
  · rw [neg_add, ← sub_eq_add_neg]
    exact sub_le_sub lo sq
  · exact (sub_le_self _ (by positivity)).trans hi

theorem Bounded.quadratic (i : C) :
    |v.quadraticDrift dt i| ≤ v.workCost dt charge i + squareCost charge i := by
  obtain ⟨lo, hi⟩ := h.interval i
  exact abs_le.mpr ⟨lo, hi.trans (le_add_of_nonneg_right (by unfold squareCost; positivity))⟩

end Step

/-- info: 'Navier.RK3Capture.Step.regroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Step.regroup

/-- info: 'Navier.RK3Capture.Step.Bounded.interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Step.Bounded.interval

/-- info: 'Navier.RK3Capture.Step.Bounded.quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Step.Bounded.quadratic

end
end Navier.RK3Capture
