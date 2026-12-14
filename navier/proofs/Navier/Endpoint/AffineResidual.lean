import Navier.Endpoint.Bounds
import Navier.Semantics.AffineTransport
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The stored-rate flow admits the conservative affine residual bound. -/

namespace Navier.Endpoint

open Navier.Semantics

noncomputable section

theorem Ring.generator_metzler (ring : Ring) : Minerva.Petri.Metzler ring.generator := by
  intro i j different
  rw [Ring.generator_apply]
  simp only [Pi.single_eq_of_ne different, mul_zero, sub_zero]
  have right : 0 ≤ (decode ring.right.val : ℝ) := by exact_mod_cast decode_nonneg ring.right.val
  have left : 0 ≤ (decode ring.left.val : ℝ) := by exact_mod_cast decode_nonneg ring.left.val
  apply add_nonneg (mul_nonneg right ?_) (mul_nonneg left ?_)
  all_goals simp only [Pi.single_apply]; split_ifs <;> norm_num

theorem Ring.affine_error (ring : Ring) (source slope : State ring) {time : ℝ} (duration : 0 ≤ time) :
    distance (AffineTransport.path source slope time) (ring.endpoint time source) ≤
      time * distance (ring.generator source) slope +
        time ^ 2 / 2 * distance (ring.generator slope) 0 := by
  have bound := AffineTransport.trajectory_error ring.generator ring.generator_metzler ring.generator_mass
    source slope (reference := fun t => ring.endpoint t source) (h := time) (initialError := 0)
    (fun i => (continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_pi.mp (ring.endpoint_ode t source) i).continuousAt).continuousOn)
    (fun t _ i => (hasDerivAt_pi.mp (ring.endpoint_ode t source) i).hasDerivWithinAt)
    (by simp [ring.endpoint_zero, AmountComparison.amount]) time ⟨duration, le_rfl⟩
  have intercept : AmountComparison.amount (slope - ring.generator source) =
      distance (ring.generator source) slope := by
    simp only [AmountComparison.amount, distance, Pi.sub_apply, abs_sub_comm]
  have curvature : AmountComparison.amount (ring.generator slope) = distance (ring.generator slope) 0 := by
    simp only [AmountComparison.amount, distance, Pi.zero_apply, sub_zero]
  rw [AffineTransport.budget, zero_add, intercept, curvature] at bound
  exact bound

theorem Ring.affine_endpoint_error (ring : Ring) (source slope actual : State ring) {time : ℝ}
    (duration : 0 ≤ time) :
    distance actual (ring.endpoint time source) ≤
      distance actual (AffineTransport.path source slope time) +
        time * distance (ring.generator source) slope +
        time ^ 2 / 2 * distance (ring.generator slope) 0 := by
  have triangle := distance_triangle actual (AffineTransport.path source slope time) (ring.endpoint time source)
  have bound := ring.affine_error source slope duration
  linarith

end
end Navier.Endpoint

/-- info: 'Navier.Endpoint.Ring.generator_metzler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.generator_metzler
/-- info: 'Navier.Endpoint.Ring.affine_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.affine_error
/-- info: 'Navier.Endpoint.Ring.affine_endpoint_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Endpoint.Ring.affine_endpoint_error
