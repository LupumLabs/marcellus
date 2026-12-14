import Navier.Analysis.InversePath
import Navier.CyclicTail.StrongTest

/-! Continue the tested Fourier inverse from amplitude zero to twenty. -/

namespace Navier.CyclicTail

open scoped InnerProductSpace
open ContinuousLinearMap

set_option autoImplicit false

export Navier.Analysis (inverse_on_path)

namespace Lattice.StrongTest

variable {S : Lattice →L[ℝ] Lattice}

/-- For arbitrary forcing on the full real lattice, including both endpoints. -/
theorem Record.inverse (record : Record S) {a : ℝ} (ha : a ∈ Set.Icc 0 20) :
    ∃ H : Lattice ≃L[ℝ] Lattice, H.toContinuousLinearMap = atAmplitude a ∧
      ‖H.symm.toContinuousLinearMap‖ ≤ 10 := by
  have hc : Continuous atAmplitude := by unfold atAmplitude; fun_prop
  have hid : IsUnit (atAmplitude 0) := by
    simp only [atAmplitude, zero_div, zero_smul, add_zero]
    exact isUnit_one
  simpa only [one_div, inv_inv] using inverse_on_path isPreconnected_Icc hc.continuousOn
    (by norm_num : (0 : ℝ) < 1 / 10) (fun _ => record.uniform)
    (Set.left_mem_Icc.mpr (by norm_num)) ha hid

/-- The room beyond the energy threshold is genuine on this lattice. -/
theorem negative_energy_twenty :
    ⟪atAmplitude 20 Rayleigh.witness, Rayleigh.witness⟫_ℝ < 0 := by
  simp only [atAmplitude, drift, add_apply, id_apply, smul_apply, sub_apply,
    inner_add_left, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq,
    Rayleigh.mass, Rayleigh.pairing]
  norm_num

end Lattice.StrongTest
end Navier.CyclicTail

/-- info: 'Navier.CyclicTail.Lattice.StrongTest.Record.inverse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.StrongTest.Record.inverse
