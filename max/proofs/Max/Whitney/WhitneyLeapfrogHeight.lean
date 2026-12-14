import Max.BackwardEuler.LeapfrogDefect
import Max.Whitney.WhitneyLeapfrog

/-! # Exact denominator growth below CFL on the reference Whitney tetrahedron -/

namespace Max.WhitneyLeapfrogHeight

set_option autoImplicit false

open StaggeredLeapfrog (Staggered electric_bound faradayOrbit staggered_of_steps stiffness)
open WhitneyLeapfrog.Reference (curlMap curlMass curlMass_isSymm curlMass_nonneg edgeMass
  edgeMass_isSymm eigen massMatrix_eq slack)

private def mode : Fin 6 → ℚ := ![2, -1, -1, 1, 1, 0]

private def amplitude : ℕ → ℚ
  | 0 => 1
  | 1 => 3 / 4
  | n + 2 => 7 / 4 * amplitude (n + 1) - amplitude n

private def electric (n : ℕ) : Fin 6 → ℚ := amplitude n • mode

private def magnetic : ℕ → Fin 3 → ℚ := faradayOrbit curlMap (1 / 16) electric 0

private theorem electric_zero : electric 0 = mode := by
  simp [electric, amplitude]

private theorem staggered : Staggered edgeMass curlMass curlMap (1 / 16) electric magnetic 0 := by
  have oscillates : LeapfrogEnergy.Oscillates ((1 / 16 : ℚ) * (1 / 16) * 64) amplitude := by
    intro n
    change 7 / 4 * amplitude (n + 1) - amplitude n - amplitude (n + 1) -
      (amplitude (n + 1) - amplitude n) + (1 / 16 : ℚ) * (1 / 16) * 64 * amplitude (n + 1) = 0
    ring
  refine staggered_of_steps (LeapfrogEnergy.oscillator_steps eigen oscillates) (fun _ => rfl) ?_
  intro w
  have eigenvalue : curlMass (curlMap mode) (curlMap w) = 64 * edgeMass mode w := eigen w
  change edgeMass ((3 / 4 : ℚ) • mode - (1 : ℚ) • mode) w =
    (1 / 16 : ℚ) * curlMass (0 - (1 / 16 : ℚ) • curlMap ((1 : ℚ) • mode)) (curlMap w)
  simp only [one_smul, zero_sub, map_sub, map_smul, map_neg, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul, eigenvalue]
  ring

private theorem smaller_step_slack (x : Fin 6 → ℚ) :
    1 * edgeMass x x ≤ 4 * edgeMass x x - 1 / 16 * (1 / 16) * stiffness curlMass curlMap x x := by
  have nonnegative : 0 ≤ stiffness curlMass curlMap x x := curlMass_nonneg (curlMap x)
  have reduction := mul_le_mul_of_nonneg_right
    (by norm_num : (1 / 16 : ℚ) * (1 / 16) ≤ 1 / 5 * (1 / 5)) nonnegative
  exact (slack x).trans (sub_le_sub_left reduction _)

private theorem initial_energy : StaggeredLeapfrog.energy edgeMass curlMass electric magnetic 0 = 1 / 3 := by
  rw [StaggeredLeapfrog.energy, electric_zero]
  change edgeMass mode mode + curlMass (magnetic 1) 0 = _
  rw [map_zero, add_zero, edgeMass, massMatrix_eq]
  decide +kernel

/-- At step size `1/16` the electric mass stays bounded, while the coefficient of the
oriented edge `02` has exact denominator `4^n` at step `n`. -/
theorem bounded_denominator_growth :
    ∃ (e : ℕ → Fin 6 → ℚ) (h : ℕ → Fin 3 → ℚ),
      e 0 = ![2, -1, -1, 1, 1, 0] ∧ h 0 = 0 ∧
        Staggered edgeMass curlMass curlMap (1 / 16) e h 0 ∧
          ∀ n, (e n 1).den = 4 ^ n ∧ edgeMass (e n) (e n) ≤ 4 / 3 := by
  refine ⟨electric, magnetic, electric_zero, rfl, staggered, fun n => ⟨?_, ?_⟩⟩
  · have coefficient : electric n 1 = -amplitude n := by
      simp [electric, mode, Pi.smul_apply, smul_eq_mul]
    rw [coefficient, Rat.den_neg_eq_den]
    exact LeapfrogDefect.stable_mode_denominator amplitude rfl rfl (fun _ => rfl) n
  · have bound := electric_bound edgeMass_isSymm curlMass_isSymm staggered curlMass_nonneg
      smaller_step_slack n
    rwa [initial_energy, one_mul, ← mul_div_assoc, mul_one] at bound

end Max.WhitneyLeapfrogHeight

/--
info: 'Max.WhitneyLeapfrogHeight.bounded_denominator_growth' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyLeapfrogHeight.bounded_denominator_growth
