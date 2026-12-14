import Navier.CyclicTail.UniformFloor
import Navier.CyclicTail.Perturbation

/-! Transfer the cube-five radius to the captured common-grid budget. -/

namespace Navier.CyclicTail.Lattice

open Aeneas Aeneas.Std NavierCyclicTailCapture hom_poly.cyclic hom_poly.kernel

set_option autoImplicit false

theorem inverse_of_direct_budget (b : CyclicTailBudget) (t : U64)
    (run : check_direct_floor b t = Result.ok HomStatus.Ok)
    {grid ν a : ℝ} (hg : 0 < grid) (E : Lattice →L[ℝ] Lattice)
    (hν : grid * b.viscosity_floor.val ≤ ν)
    (ha : |a| ≤ grid * b.amplitude_cap.val)
    (he : ‖E‖ ≤ grid * b.remainder_cap.val) :
    ∃ H : Lattice ≃L[ℝ] Lattice, H.toContinuousLinearMap = perturbed ν a E ∧
      ‖H.symm.toContinuousLinearMap‖ ≤ (grid * t.val)⁻¹ := by
  obtain ⟨ht, hb⟩ := (check_direct_floor_iff b t).mp run
  have hr : 2000000 * ((t.val : ℝ) + b.remainder_cap.val) + 103849 * b.amplitude_cap.val ≤
      2000000 * b.viscosity_floor.val := by exact_mod_cast hb
  have enough : grid * t.val ≤ ν - 103849 / 2000000 * |a| - ‖E‖ := by
    linarith only [hν, ha, he, mul_le_mul_of_nonneg_left hr hg.le]
  exact AccretiveSchurReturn.inverse_of_floor _ (by positivity) fun x =>
    (mul_le_mul_of_nonneg_right enough (sq_nonneg _)).trans (five_perturbed_floor ν a E x)

end Navier.CyclicTail.Lattice

/-- info: 'Navier.CyclicTail.Lattice.inverse_of_direct_budget' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.inverse_of_direct_budget
