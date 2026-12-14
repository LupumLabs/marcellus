import Navier.Stokes3Analytic.EnergyBasis
import Navier.Stokes3Analytic.Reference.Supplier

/-! Physical frequency and analytic weight caps for the degree-two reference
on the original three-seed torus. -/

namespace Navier.Stokes3Analytic.Reference.DegreeTwoFixtureWeights

open Lattice Supplier FinitePath

/-- The physical radii of the original seed columns are at most seven. -/
theorem seed_radius_le (j : Fin 3) :
    ‖kappa fixtureLengths (frequency fixtureK (unit j))‖ ≤ 7 := by
  apply EnergyBasis.le_of_normSq_le EnergyBasis.fixture_scaled (F := 1036) (by norm_num)
  · norm_num
    have pi_sq := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
    nlinarith
  · rw [frequency_unit]
    fin_cases j <;>
      norm_num [EnergyBasis.normSq, EnergyBasis.dotZ, EnergyBasis.wave, EnergyBasis.fixtureScale,
        fixtureK, Fin.sum_univ_three] <;> decide

/-- The seed estimate extends by the triangle inequality to every signed raw index. -/
theorem frequency_radius_le (m : Mode) :
    ‖kappa fixtureLengths (frequency fixtureK m)‖ ≤ 7 * (indexNorm m : ℝ) := by
  have wave_sum : kappa fixtureLengths (frequency fixtureK m) =
      ∑ j : Fin 3, (m j : ℝ) • kappa fixtureLengths (frequency fixtureK (unit j)) := by
    ext a
    simp_rw [frequency_unit]
    simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EnergyBasis.fixture_kappa, EnergyBasis.wave, frequency, Matrix.mulVec, dotProduct,
      Int.cast_mul, Int.cast_add]
    ring
  calc
    _ ≤ ∑ j : Fin 3, ‖(m j : ℝ) • kappa fixtureLengths (frequency fixtureK (unit j))‖ := by
      rw [wave_sum]
      exact norm_sum_le _ _
    _ ≤ ∑ j : Fin 3, |(m j : ℝ)| * 7 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (seed_radius_le j) (abs_nonneg _)
    _ = _ := by
      simp only [Fin.sum_univ_three, indexNorm, Int.cast_add, Int.cast_abs]
      ring

private theorem weight_le_of_radius {l : Mode} (bound : ‖kappa fixtureLengths l‖ ≤ 42) :
    weight (1 / 2000) fixtureLengths l ≤ 21 / 20 := by
  let x := (1 / 2000 : ℝ) * ‖kappa fixtureLengths l‖
  have limits : 0 ≤ x ∧ x ≤ 42 / 2000 := by
    dsimp [x]
    exact ⟨by positivity, by linarith⟩
  calc
    _ = Real.exp x := rfl
    _ ≤ Continuation.taylorUpper 1 x :=
      Continuation.exp_le_taylorUpper limits.1 (limits.2.trans (by norm_num)) Nat.one_pos
    _ = 1 + 2 * x := by norm_num [Continuation.taylorUpper, Finset.sum_range_succ, mul_comm x]
    _ ≤ _ := by linarith [limits.2]

/-- The analytic weight cap applies to every signed order-six mode. -/
theorem order_six_weight_le {l : Mode} (inside : l ∈ carrier fixtureK 6) :
    weight (1 / 2000) fixtureLengths l ≤ 21 / 20 := by
  obtain ⟨m, rfl, size⟩ := carrier_raw inside
  have small : (indexNorm m : ℝ) ≤ 6 := by exact_mod_cast size
  exact weight_le_of_radius ((frequency_radius_le m).trans (by linarith))

-- Elaborating the specialized union can unfold both copies of the finite carrier.
set_option maxRecDepth 1024 in
set_option maxHeartbeats 800000 in
/-- The full degree-two residual carrier has the same weight cap, including the zero mode. -/
theorem residual_weight_le {l : Mode}
    (inside : l ∈ carrier fixtureK 3 ∪ Residual.sumCarrier (carrier fixtureK 3) (carrier fixtureK 3)) :
    weight (1 / 2000) fixtureLengths l ≤ 21 / 20 := by
  obtain ⟨m, rfl, size⟩ := residual_carrier_raw inside
  have small : (indexNorm m : ℝ) ≤ 6 := by exact_mod_cast size
  exact weight_le_of_radius ((frequency_radius_le m).trans (by linarith))

/-- The stationary force of the six signed seed modes has analytic norm at most three.
The sum is over the order-three reference carrier used by the existence adapter. -/
theorem stationary_force_le {z : Coeff} (finite : OnCarrier (carrier fixtureK 1) z)
    (mass : normRho 0 fixtureLengths z ≤ 818 / 1000) :
    (∑ l ∈ carrier fixtureK 3, weight (1 / 2000) fixtureLengths l *
      ‖Residual.diagonal (1 / 20) fixtureLengths z l‖) ≤ 3 := by
  have subset : carrier fixtureK 1 ⊆ carrier fixtureK 3 := by
    intro l hl
    obtain ⟨m, rfl, size⟩ := carrier_raw hl
    have nonzero : frequency fixtureK m ≠ 0 :=
      fun zero => zero_not_carrier (by rw [fixtureK_det]; norm_num) (zero ▸ hl)
    exact frequency_mem_carrier_of_bound fixtureK m nonzero (size.trans (by norm_num))
  have total : (∑ l ∈ carrier fixtureK 3, ‖z l‖) ≤ 818 / 1000 := by
    simpa only [normRho_eq_sum (finite.mono subset) 0 fixtureLengths, Trace.weight_zero, one_mul] using mass
  calc
    _ ≤ ∑ l ∈ carrier fixtureK 3, ((21 / 20 : ℝ) * (49 / 20)) * ‖z l‖ := by
      refine Finset.sum_le_sum fun l _ => ?_
      by_cases seed : l ∈ carrier fixtureK 1
      · obtain ⟨m, rfl, size⟩ := carrier_raw seed
        have small : (indexNorm m : ℝ) ≤ 1 := by exact_mod_cast size
        have q := (frequency_radius_le m).trans (show 7 * (indexNorm m : ℝ) ≤ 7 by linarith)
        have q_sq := pow_le_pow_left₀ (norm_nonneg _) q 2
        have viscosity : (1 / 20 : ℝ) * ‖kappa fixtureLengths (frequency fixtureK m)‖ ^ 2 ≤ 49 / 20 := by
          linarith
        simp only [Residual.diagonal, norm_smul, Complex.norm_real, Real.norm_of_nonneg
          (show 0 ≤ (1 / 20 : ℝ) * ‖kappa fixtureLengths (frequency fixtureK m)‖ ^ 2 by positivity)]
        rw [← mul_assoc]
        have w := weight_le_of_radius (l := frequency fixtureK m) (q.trans (by norm_num))
        exact mul_le_mul_of_nonneg_right (mul_le_mul w viscosity (by positivity) (by norm_num))
          (norm_nonneg _)
      · simp [Residual.diagonal, finite l seed]
    _ = ((21 / 20 : ℝ) * (49 / 20)) * ∑ l ∈ carrier fixtureK 3, ‖z l‖ := by rw [Finset.mul_sum]
    _ ≤ _ := by linarith

end Navier.Stokes3Analytic.Reference.DegreeTwoFixtureWeights

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoFixtureWeights.seed_radius_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoFixtureWeights.seed_radius_le

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoFixtureWeights.order_six_weight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoFixtureWeights.order_six_weight_le

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoFixtureWeights.residual_weight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoFixtureWeights.residual_weight_le

/-- info: 'Navier.Stokes3Analytic.Reference.DegreeTwoFixtureWeights.stationary_force_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Reference.DegreeTwoFixtureWeights.stationary_force_le
