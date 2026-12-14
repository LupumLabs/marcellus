import Navier.CyclicTail.FiveExterior
import Navier.CyclicTail.Parity

/-! The exterior bound uses no retained solve or sector factors. -/

namespace Navier.CyclicTail.Lattice.StrongTest

open scoped InnerProductSpace

set_option autoImplicit false

variable {a : ℝ}

theorem exterior_floor (ha : 0 ≤ a) (q : Lattice) (hq : exterior 5 q = q) :
    (1 - a * (16 / 750)) * ‖q‖ ^ 2 ≤ ⟪atAmplitude a q, q⟫_ℝ := by
  have hc : exterior 5 (checker q) = checker q := by
    refine Eq.trans (b := checker (exterior 5 q)) ?_ (congrArg checker hq)
    refine lp.ext (funext fun k => ?_)
    rw [exterior_apply, checker_apply, checker_apply, exterior_apply]
    split <;> simp
  have d := Direct.five_exterior _ hc
  rw [symDrift_energy, energy_flip, checker.norm_map] at d
  change _ ≤ ⟪q + (a / 6) • drift q, q⟫_ℝ
  rw [inner_add_left, real_inner_self_eq_norm_sq, real_inner_smul_left]
  linarith only [mul_le_mul_of_nonneg_left d ha]

end Navier.CyclicTail.Lattice.StrongTest

/-- info: 'Navier.CyclicTail.Lattice.StrongTest.exterior_floor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.StrongTest.exterior_floor
