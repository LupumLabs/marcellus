import Navier.CyclicTail.Amplitude
import Navier.CyclicTail.Capture.Budget
import Navier.CyclicTail.RobustInverse

/-! Transfer the signed minimum modulus to the captured common-grid test. -/

namespace Navier.CyclicTail.Lattice.StrongTest

open ContinuousLinearMap
open Aeneas Aeneas.Std NavierCyclicTailCapture hom_poly.cyclic hom_poly.kernel

set_option autoImplicit false

variable {S : Lattice →L[ℝ] Lattice} {ν a γ : ℝ}

/-- Continue only the remainder. The normalized amplitude already has an inverse. -/
theorem Record.perturbed_inverse (h : Record S) (E : Lattice →L[ℝ] Lattice)
    (hg : 0 < γ) (flat : γ + ‖E‖ ≤ 245199 / 1000000 * ν)
    (slope : γ + ‖E‖ + 754801 / 20000000 * |a| ≤ ν) :
    ∃ H : Lattice ≃L[ℝ] Lattice, H.toContinuousLinearMap = perturbed ν a E ∧
      ‖H.symm.toContinuousLinearMap‖ ≤ γ⁻¹ := by
  have hν : 0 < ν := by linarith only [hg, flat, norm_nonneg E]
  have ha : |a / ν| < 20000000 / 754801 := by
    rw [abs_div, abs_of_pos hν, div_lt_iff₀ hν]
    linarith only [hg, slope, norm_nonneg E]
  have eq : perturbed ν a E = ν • atAmplitude (a / ν) + E := by
    simp only [atAmplitude, smul_add, smul_smul, perturbed]
    rw [show ν * (a / ν / 6) = a / 6 by field_simp]
  rw [eq]
  refine (robust_inverse_iff _ hg (norm_nonneg E)).mpr ⟨?_, ?_⟩ E le_rfl
  · obtain ⟨U, hu, _⟩ := h.enclosed_inverse le_rfl ha
    rw [← hu, isUnit_iff_bijective]
    exact (LinearEquiv.smulOfNeZero ℝ Lattice ν hν.ne').bijective.comp U.bijective
  · intro x
    have cost : (γ + ‖E‖) / ν ≤ min (245199 / 1000000)
        (1 - 754801 / 20000000 * |a / ν|) := by
      refine le_min ((div_le_iff₀ hν).mpr flat) ?_
      rw [abs_div, abs_of_pos hν, div_le_iff₀ hν, sub_mul, mul_assoc, div_mul_cancel₀ _ hν.ne']
      linarith only [slope]
    rw [smul_apply, norm_smul, Real.norm_of_nonneg hν.le, mul_comm ν, ← div_le_iff₀ hν,
      ← div_mul_eq_mul_div]
    exact (mul_le_mul_of_nonneg_right cost (norm_nonneg x)).trans (h.enclosed le_rfl x)

theorem Record.inverse_of_strong_budget (h : Record S) (b : CyclicTailBudget) (t : U64)
    (run : check_strong_budget b t = Result.ok HomStatus.Ok)
    {grid : ℝ} (hg : 0 < grid) (E : Lattice →L[ℝ] Lattice)
    (hν : grid * b.viscosity_floor.val ≤ ν)
    (ha : |a| ≤ grid * b.amplitude_cap.val)
    (he : ‖E‖ ≤ grid * b.remainder_cap.val) :
    ∃ H : Lattice ≃L[ℝ] Lattice, H.toContinuousLinearMap = perturbed ν a E ∧
      ‖H.symm.toContinuousLinearMap‖ ≤ (grid * t.val)⁻¹ := by
  obtain ⟨ht, slope, flat⟩ := (check_strong_budget_iff b t).mp run
  have hf : 1000000 * ((t.val : ℝ) + b.remainder_cap.val) ≤
      245199 * b.viscosity_floor.val := by exact_mod_cast flat
  have hs : 20000000 * ((t.val : ℝ) + b.remainder_cap.val) + 754801 * b.amplitude_cap.val ≤
      20000000 * b.viscosity_floor.val := by exact_mod_cast slope
  apply h.perturbed_inverse E (by positivity)
  · linarith only [hν, he, mul_le_mul_of_nonneg_left hf hg.le]
  · linarith only [hν, ha, he, mul_le_mul_of_nonneg_left hs hg.le]

end Navier.CyclicTail.Lattice.StrongTest

/-- info: 'Navier.CyclicTail.Lattice.StrongTest.Record.inverse_of_strong_budget' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.StrongTest.Record.inverse_of_strong_budget
