import Navier.CyclicTail.ScaledFloor
import Navier.CyclicTail.SquareCertificate
import Navier.CyclicTail.Capture.Budget

/-! Transfer a symmetric drift bound to arbitrary viscosity and signed amplitude.
An operator-norm bound on an additional term is charged on the same grid. -/

namespace Navier.CyclicTail.Lattice

open scoped InnerProductSpace
open Aeneas Aeneas.Std NavierCyclicTailCapture hom_poly.cyclic hom_poly.kernel

set_option autoImplicit false

theorem perturbed_floor (ν a : ℝ) (E : Lattice →L[ℝ] Lattice) (x : Lattice) :
    (ν - 3 / 50 * |a| - ‖E‖) * ‖x‖ ^ 2 ≤ ⟪perturbed ν a E x, x⟫_ℝ := by
  rw [show (3 / 50 : ℝ) = 9 / 25 / 6 by norm_num]
  exact perturbed_floor_of_radius symmetric_bound ν a E x

/-- The caller supplies physical enclosures. Successful arithmetic gives a
two-sided inverse even for nonsymmetric perturbations. -/
theorem inverse_of_budget (b : CyclicTailBudget) (t : U64)
    (run : check_perturbed_floor b t = Result.ok HomStatus.Ok)
    {grid ν a : ℝ} (hg : 0 < grid) (E : Lattice →L[ℝ] Lattice)
    (hν : grid * b.viscosity_floor.val ≤ ν)
    (ha : |a| ≤ grid * b.amplitude_cap.val)
    (he : ‖E‖ ≤ grid * b.remainder_cap.val) :
    ∃ H : Lattice ≃L[ℝ] Lattice, H.toContinuousLinearMap = perturbed ν a E ∧
      ‖H.symm.toContinuousLinearMap‖ ≤ (grid * t.val)⁻¹ := by
  obtain ⟨ht, hb⟩ := (check_perturbed_floor_iff b t).mp run
  have hr : 50 * ((t.val : ℝ) + b.remainder_cap.val) + 3 * b.amplitude_cap.val ≤
      50 * b.viscosity_floor.val := by exact_mod_cast hb
  have enough : grid * t.val ≤ ν - 3 / 50 * |a| - ‖E‖ := by
    linarith only [hν, ha, he, mul_le_mul_of_nonneg_left hr hg.le]
  exact AccretiveSchurReturn.inverse_of_floor _ (by positivity) fun x =>
    (mul_le_mul_of_nonneg_right enough (sq_nonneg _)).trans (perturbed_floor ν a E x)

end Navier.CyclicTail.Lattice

/-- info: 'Navier.CyclicTail.Lattice.inverse_of_budget' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.inverse_of_budget
