import Navier.ProbeCapture.Tensor
import Mathlib.Tactic.FieldSimp

/-! Positive normalized distances. At a zero distance Rust selects the
boundary condition directly. These identities concern the wall values
before rounding and are independent of the corner search. -/

namespace Navier.ProbeCapture.Wall

set_option autoImplicit false
noncomputable section

theorem edge {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a b : ℝ) :
    Convex [y / (y + x), x / (y + x)] ∧
      (a * y + b * x) / (y + x) = (a / x + b / y) / (1 / x + 1 / y) := by
  constructor
  · refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl) <;> positivity
    · simp only [List.sum_cons, List.sum_nil, add_zero]
      rw [← add_div, div_self (by positivity)]
  · field_simp

theorem corner {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (a b c : ℝ) :
    let d := y*z + z*x + x*y
    Convex [y*z / d, z*x / d, x*y / d] ∧
      (a*y*z + b*z*x + c*x*y) / d =
        (a / x + b / y + c / z) / (1 / x + 1 / y + 1 / z) := by
  dsimp only
  constructor
  · refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl | rfl) <;> positivity
    · simp only [List.sum_cons, List.sum_nil, add_zero]
      rw [← add_assoc, ← add_div, ← add_div, div_self (by positivity)]
  · field_simp

end
/-- info: 'Navier.ProbeCapture.Wall.edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms edge

/-- info: 'Navier.ProbeCapture.Wall.corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms corner

end Navier.ProbeCapture.Wall
