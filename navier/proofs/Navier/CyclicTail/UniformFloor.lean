import Navier.CyclicTail.FiveCertificate
import Navier.CyclicTail.ScaledFloor

/-! Extremal energy costs on the whole physical enclosure. -/

namespace Navier.CyclicTail.Lattice

open scoped InnerProductSpace

set_option autoImplicit false

/-- Uniform over the three physical enclosures supplied to the arithmetic gate. -/
def UniformFloor (ν₀ A η γ : ℝ) : Prop :=
  ∀ (ν a : ℝ) (E : Lattice →L[ℝ] Lattice), ν₀ ≤ ν → |a| ≤ A → ‖E‖ ≤ η →
    ∀ x, γ * ‖x‖ ^ 2 ≤ ⟪perturbed ν a E x, x⟫_ℝ

/-- The adverse perturbation is minus the norm cap times the identity.
No maximizing vector or symmetry assumption on the perturbation is needed. -/
theorem uniform_floor_iff {ν₀ A η γ : ℝ} (hA : 0 ≤ A) (hη : 0 ≤ η) :
    UniformFloor ν₀ A η γ ↔ γ ≤ ν₀ - (1 - optimalFloor) / 6 * A - η := by
  constructor
  · intro h
    let E := (-η) • ContinuousLinearMap.id ℝ Lattice
    have he : ‖E‖ ≤ η := by
      unfold E
      rw [norm_smul, norm_neg, Real.norm_of_nonneg hη]
      exact mul_le_of_le_one_right hη ContinuousLinearMap.norm_id_le
    have worst (x : Lattice) :
        γ * ‖x‖ ^ 2 ≤ ν₀ * ‖x‖ ^ 2 +
          A / 6 * (⟪operator x, x⟫_ℝ - ‖x‖ ^ 2) + -η * ‖x‖ ^ 2 := by
      have hx := h ν₀ A E le_rfl (abs_of_nonneg hA).le he x
      change _ ≤ ⟪ν₀ • x + (A / 6) • (operator x - x) + (-η) • x, x⟫_ℝ at hx
      rwa [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq] at hx
    rcases hA.eq_or_lt with hzero | hpos
    · have hw := worst Rayleigh.witness
      rw [Rayleigh.mass] at hw
      subst A
      linarith only [hw]
    · have hadm : Admissible ((6 * (γ - ν₀ + η) + A) / A) := by
        intro x
        rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
        linarith only [worst x]
      have bound := optimalFloor_greatest.2 hadm
      rw [div_le_iff₀ hpos] at bound
      linarith only [bound]
  · intro h ν a E hν ha he x
    have radius := (floor_iff_radius (1 - optimalFloor)).mp (by
      rw [sub_sub_cancel]
      exact optimalFloor_greatest.1)
    have pos : 0 ≤ (1 - optimalFloor) / 6 := by
      linarith only [optimalFloor_interval.2]
    have enough : γ ≤ ν - (1 - optimalFloor) / 6 * |a| - ‖E‖ := by
      linarith only [h, hν, he, mul_le_mul_of_nonneg_left ha pos]
    exact (mul_le_mul_of_nonneg_right enough (sq_nonneg _)).trans
      (perturbed_floor_of_radius radius ν a E x)

theorem five_perturbed_floor (ν a : ℝ) (E : Lattice →L[ℝ] Lattice) (x : Lattice) :
    (ν - 103849 / 2000000 * |a| - ‖E‖) * ‖x‖ ^ 2 ≤ ⟪perturbed ν a E x, x⟫_ℝ := by
  have bound : UniformFloor ν |a| ‖E‖ (ν - 103849 / 2000000 * |a| - ‖E‖) := by
    apply (uniform_floor_iff (abs_nonneg a) (norm_nonneg E)).mpr
    linarith only [mul_le_mul_of_nonneg_right optimalFloor_interval.1 (abs_nonneg a)]
  exact bound ν a E le_rfl le_rfl le_rfl x

end Navier.CyclicTail.Lattice

/-- info: 'Navier.CyclicTail.Lattice.uniform_floor_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.Lattice.uniform_floor_iff
