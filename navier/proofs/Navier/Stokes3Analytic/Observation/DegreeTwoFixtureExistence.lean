import Navier.Stokes3Analytic.Observation.FinitePolynomialExistence
import Navier.Stokes3Analytic.Reference.DegreeTwoFixtureWeights
import Navier.Stokes3Analytic.Reference.DegreeTwoTaylor

/-! Existence through the observation time from the finite degree-two coefficient
bounds on the original seed lattice. -/

namespace Navier.Stokes3Analytic.Observation.DegreeTwoFixtureExistence

open Set MeasureTheory Mild Regularity Dissipation
open Reference FinitePath Lattice Supplier FinitePolynomialExistence
open scoped ENNReal

theorem normRho_zero_eq_sum {R : Finset Mode} {z : Coeff} (finite : OnCarrier R z) :
    normRho 0 fixtureLengths z = ∑ l ∈ R, ‖z l‖ := by
  rw [normRho_eq_sum finite 0 fixtureLengths]
  simp only [Trace.weight_zero, one_mul]

-- The concrete carrier union can be reduced by the elaborator while matching theorem premises.
set_option maxRecDepth 1024 in
set_option maxHeartbeats 800000 in
/-- The finite sums of the true Taylor coefficients and the three surviving residual powers
give an actual mild solution through age `1/16`, with the regularity for normal traction.
The force is the viscous diagonal of the same initial field `U`. -/
theorem exists_through_degree_two {U : Coeff} {A D : Fin 4 → ℝ} {δ : ℕ → ℝ}
    (seed : OnCarrier (carrier fixtureK 1) U) (real : IsReal U)
    (solenoidal : Solenoidal fixtureLengths U)
    (mass : ∀ j, (∑ l ∈ carrier fixtureK 3,
      ‖DegreeTwoTaylor.coefficients (1 / 20) fixtureLengths U j l‖) ≤ A j)
    (moment : ∀ j, (∑ l ∈ carrier fixtureK 3, ‖kappa fixtureLengths l‖ *
      ‖DegreeTwoTaylor.coefficients (1 / 20) fixtureLengths U j l‖) ≤ D j)
    (defects : ∀ j : Fin 7, (∑ l ∈ carrier fixtureK 6,
      ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 U
        (DegreeTwoTaylor.coefficients (1 / 20) fixtureLengths U) j l‖) ≤ δ j)
    (mass_horizon : FinitePolynomialNormal.horizonCap A (1 / 16) ≤ 818 / 1000)
    (moment_horizon : FinitePolynomialNormal.horizonCap D (1 / 16) ≤ 3822 / 1000)
    (defect_limits : ∀ q ∈ Finset.range 7, δ q ≤ degreeTwoDefectCap q) :
    ∃ u, Gluing.Solves (1 / 20) (1 / 2000) fixtureLengths 2 U
        (Residual.forcing (1 / 20) fixtureLengths U) (1 / 16) u ∧
      PathIn 0 fixtureLengths (1 / 16) u ∧ InH 0 fixtureLengths (u (1 / 16)) ∧
      (∫⁻ t in Ioc 0 (1 / 16), dissipation 0 fixtureLengths (u t)) ≠ ∞ ∧
      ∀ w, PathIn 0 fixtureLengths (1 / 16) w →
        (∀ t ∈ Icc 0 (1 / 16), Solenoidal fixtureLengths (w t)) →
        (∀ t ∈ Icc 0 (1 / 16), w t =
          Local.mild (1 / 20) fixtureLengths U (Residual.forcing (1 / 20) fixtureLengths U) w t) →
        ∀ t ∈ Icc 0 (1 / 16 : ℝ), w t = u t := by
  let c := DegreeTwoTaylor.coefficients (1 / 20) fixtureLengths U
  let S := carrier fixtureK 3
  have determinant : fixtureK.det ≠ 0 := by rw [fixtureK_det]; norm_num
  have finite : ∀ j, OnCarrier S (c j) :=
    DegreeTwoTaylor.coefficients_catalogue determinant seed (1 / 20) fixtureLengths
  have mean : MeanZero U := seed 0 (zero_not_carrier determinant)
  have full_defect_le (j : Fin 7) : (∑ l ∈ S ∪ Residual.sumCarrier S S,
      ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 U c j l‖) ≤ δ j := by
    have supported := DegreeTwoTaylor.residual_catalogue determinant seed (1 / 20) fixtureLengths j
    calc
      _ = normRho 0 fixtureLengths (Residual.residualCoefficients (1 / 20) fixtureLengths 2 U c j) :=
        (PhysicalTimePolynomial.defect_coefficient_norm_eq_sum (S := S) (U := U) (c := c)
          rfl finite (1 / 20) fixtureLengths j).symm
      _ ≤ δ j := (normRho_zero_eq_sum supported).trans_le (defects j)
  have nonnegative (j : Fin 4) : 0 ≤ A j :=
    (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (mass j)
  have first_cap : A 0 ≤ FinitePolynomialNormal.horizonCap A (1 / 16) := by
    simpa only [FinitePolynomialNormal.horizonCap, Fin.val_zero, pow_zero, mul_one] using
      (Finset.single_le_sum (f := fun j : Fin 4 => A j * (1 / 16 : ℝ) ^ (j : ℕ))
        (fun j _ => mul_nonneg (nonnegative j) (by positivity)) (Finset.mem_univ 0))
  have initial_mass : normRho 0 fixtureLengths U ≤ 818 / 1000 := by
    have supported : OnCarrier S U := finite 0
    exact ((normRho_zero_eq_sum supported).trans_le (mass 0)).trans (first_cap.trans mass_horizon)
  obtain ⟨kernel, selfMap, contraction, residual, ceiling, barrier⟩ :=
    FinitePolynomialExistence.degree_two_restart_checks
      ⟨(nonnegative 0).trans first_cap, mass_horizon⟩ moment_horizon defect_limits
  exact FinitePolynomialExistence.exists_through
    (nu := 1 / 20) (ρ := 1 / 2000) (h := 1 / 512) (n := 32) (T := 1 / 16) (M := 2) (G := 3)
    (K0 := 1) (Jd := 1 / 5) (W := 21 / 20) (b := 1 / 100) (ε := 1 / 50)
    (L := fixtureLengths) (S := S) (c := c) (A := A) (D := D) (δ := δ)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num)
    finite real mean (DegreeTwoTaylor.coefficients_solenoidal solenoidal _)
    mass moment full_defect_le (by norm_num)
    (fun l => @DegreeTwoFixtureWeights.residual_weight_le l)
    (DegreeTwoFixtureWeights.stationary_force_le seed initial_mass)
    kernel selfMap contraction residual ceiling barrier.le

end Navier.Stokes3Analytic.Observation.DegreeTwoFixtureExistence

/-- info: 'Navier.Stokes3Analytic.Observation.DegreeTwoFixtureExistence.exists_through_degree_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.DegreeTwoFixtureExistence.exists_through_degree_two
