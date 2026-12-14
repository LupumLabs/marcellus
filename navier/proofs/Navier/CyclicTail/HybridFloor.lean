import Navier.CyclicTail.FiniteSection
import Navier.CyclicTail.SquareCertificate

/-! Perturbed full and finite solves under a common norm budget. -/

namespace Navier.CyclicTail.Lattice

open scoped InnerProductSpace
open ContinuousLinearMap

set_option autoImplicit false

noncomputable section

theorem hybrid_floor (E : Lattice →L[ℝ] Lattice) {η : ℝ} (hE : ‖E‖ ≤ η) (x : Lattice) :
    (16 / 25 - η) * ‖x‖ ^ 2 ≤ ⟪(operator + E) x, x⟫_ℝ := by
  have he := (abs_real_inner_le_norm (E x) x).trans
    (mul_le_mul_of_nonneg_right ((E.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hE (norm_nonneg _))) (norm_nonneg _))
  rw [add_apply, inner_add_left]
  linarith only [square_floor x, (abs_le.mp he).1]

theorem hybrid_inverse (E : Lattice →L[ℝ] Lattice) {η : ℝ} (hE : ‖E‖ ≤ η) (hη : η < 16 / 25) :
    ∃ H : Lattice ≃L[ℝ] Lattice, H.toContinuousLinearMap = operator + E ∧
      ‖H.symm.toContinuousLinearMap‖ ≤ (16 / 25 - η)⁻¹ :=
  AccretiveSchurReturn.inverse_of_floor _ (sub_pos.mpr hη) (hybrid_floor E hE)

theorem hybrid_galerkin_exists (E : Lattice →L[ℝ] Lattice) {η : ℝ}
    (hE : ‖E‖ ≤ η) (hη : η < 16 / 25) (N : ℕ) (f : Lattice) :
    ∃ w, exterior N w = 0 ∧
      exterior N ((operator + E) w - f) = (operator + E) w - f :=
  galerkin_exists_of_floor _ (sub_pos.mpr hη) (by linarith only [hE, norm_nonneg E])
    (hybrid_floor E hE) N f

end

end Navier.CyclicTail.Lattice

/-- info: 'Navier.CyclicTail.Lattice.hybrid_inverse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.hybrid_inverse

/-- info: 'Navier.CyclicTail.Lattice.hybrid_galerkin_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.hybrid_galerkin_exists
