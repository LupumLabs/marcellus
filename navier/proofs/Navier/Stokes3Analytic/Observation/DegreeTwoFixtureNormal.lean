import Navier.Stokes3Analytic.Observation.DegreeTwoFixtureExistence

/-! The primary sharp normal traction on the original periodic problem. -/

namespace Navier.Stokes3Analytic.Observation.DegreeTwoFixtureNormal

open Set Mild Trace Pressure
open Reference Lattice Supplier FinitePath
open FinitePolynomialNormal PolynomialBarrier UnweightedNormal FinitePolynomialExistence

/-- The positive X rectangle for the degree-two comparison, in unwrapped physical coordinates. -/
noncomputable def primaryPatch : Patch where
  axis := 0
  positive := true
  plane := 7 / 10
  start := ![27 / 10, 22 / 5]
  span := ![4 / 5, 6 / 5]
  span_nonneg := by intro j; fin_cases j <;> norm_num

private theorem envelope_bound {V D : ℝ} {δ : ℕ → ℝ}
    (velocity : 0 ≤ V) (mass : V ≤ 818 / 1000) (moment : D ≤ 3822 / 1000)
    (nonnegative : ∀ q ∈ Finset.range 7, 0 ≤ δ q)
    (upper : ∀ q ∈ Finset.range 7, δ q ≤ degreeTwoDefectCap q) :
    let α := Continuation.rate (1 / 20) D V (1 / 1000)
    (∀ q ∈ Finset.range 7, 0 < 1 - α * (1 / 16) / ((q : ℝ) + 2)) ∧
      envelope α (Finset.range 7) δ (1 / 16) ≤ 434 / 10 ^ 6 := by
  intro α
  let α₀ := (36 / 5 : ℝ)
  let t := (1 / 16 : ℝ)
  have rate_le : α ≤ α₀ := by
    have square : (V + 1 / 1000) ^ 2 ≤ ((818 / 1000 : ℝ) + 1 / 1000) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc
      _ ≤ Continuation.rate (1 / 20) (3822 / 1000) (818 / 1000) (1 / 1000) :=
        add_le_add moment (div_le_div_of_nonneg_right square (by norm_num))
      _ ≤ _ := by norm_num [Continuation.rate, α₀]
  have ordered (q : ℕ) : 1 - α₀ * t / ((q : ℝ) + 2) ≤ 1 - α * t / ((q : ℝ) + 2) := by
    exact sub_le_sub_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right rate_le (by norm_num [t])) (by positivity)) 1
  have positive (q : ℕ) : 0 < 1 - α₀ * t / ((q : ℝ) + 2) := by
    apply sub_pos.mpr
    rw [div_lt_iff₀ (by positivity)]
    have nonneg : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    norm_num [α₀, t]
    linarith
  refine ⟨fun q _ => (positive q).trans_le (ordered q), ?_⟩
  calc
    _ ≤ envelope α₀ (Finset.range 7) degreeTwoDefectCap t := by
      unfold envelope
      refine Finset.sum_le_sum fun q hq => ?_
      change δ q * t ^ (q + 1) / (((q : ℝ) + 1) * (1 - α * t / ((q : ℝ) + 2))) ≤
        degreeTwoDefectCap q * t ^ (q + 1) / (((q : ℝ) + 1) * (1 - α₀ * t / ((q : ℝ) + 2)))
      have denominator := mul_pos (show 0 < (q : ℝ) + 1 by positivity) (positive q)
      exact (div_le_div_of_nonneg_left (mul_nonneg (nonnegative q hq) (by norm_num [t]))
        denominator (mul_le_mul_of_nonneg_left (ordered q) (by positivity))).trans
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (upper q hq) (by norm_num [t])) denominator.le)
    _ ≤ _ := by
      change (∑ q ∈ Finset.range 7,
        degreeTwoDefectCap q * t ^ (q + 1) / (((q : ℝ) + 1) * (1 - α₀ * t / ((q : ℝ) + 2)))) ≤ _
      norm_num [Finset.sum_range_succ, degreeTwoDefectCap, α₀, t]

private theorem traction_budget {V r : ℝ} (mass : V ≤ 818 / 1000)
    (radius : 0 ≤ r) (bound : r ≤ 434 / 10 ^ 6) :
    (viscousConstant (1 / 20) primaryPatch + 2 * primaryPatch.area * V) * r +
      primaryPatch.area * r ^ 2 ≤ 808 / 10 ^ 6 := by
  have edge : viscousConstant (1 / 20) primaryPatch ≤ 289 / 1000 := by
    change 4 * (1 / 20 : ℝ) * √((4 / 5 : ℝ) ^ 2 + (6 / 5 : ℝ) ^ 2) ≤ 289 / 1000
    have root : √((4 / 5 : ℝ) ^ 2 + (6 / 5 : ℝ) ^ 2) ≤ 289 / 200 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith
  have area : primaryPatch.area = 24 / 25 := by norm_num [Patch.area, primaryPatch]
  have factor : (0 : ℝ) ≤ 2 * (24 / 25) := by norm_num
  rw [area]
  calc
    _ ≤ ((289 / 1000 : ℝ) + 2 * (24 / 25) * (818 / 1000)) * r + (24 / 25) * r ^ 2 :=
      add_le_add_left (mul_le_mul_of_nonneg_right
        (add_le_add edge (mul_le_mul_of_nonneg_left mass factor)) radius) _
    _ ≤ ((289 / 1000 : ℝ) + 2 * (24 / 25) * (818 / 1000)) * (434 / 10 ^ 6) +
        (24 / 25) * (434 / 10 ^ 6) ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left bound (by norm_num))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ radius bound 2) (by norm_num))
    _ ≤ _ := by norm_num

-- The concrete carrier union can be reduced while matching the finite residual hypotheses.
set_option maxRecDepth 1024 in
set_option maxHeartbeats 800000 in
/-- The finite numeric bounds give a unique matched mild solution through age `1/16` and an
enclosure for its signed normal traction. The reference is the exact Taylor polynomial from
`U`, and its stationary projected force also starts from `U`. Both observations use the same
physical rectangle and same prescribed potential `f`; its zero coefficient fixes the gauge. -/
theorem exists_through_normal_enclosure {U : Coeff} {A D : Fin 4 → ℝ} {δ : ℕ → ℝ}
    {f : Scalar} {lower upper : ℝ}
    (seed : OnCarrier (carrier fixtureK 1) U) (real : IsReal U)
    (solenoidal : Solenoidal fixtureLengths U)
    (mass : ∀ j, (∑ l ∈ carrier fixtureK 3,
      ‖DegreeTwoTaylor.coefficients (1 / 20) fixtureLengths U j l‖) ≤ A j)
    (moment : ∀ j, (∑ l ∈ carrier fixtureK 3, ‖kappa fixtureLengths l‖ *
      ‖DegreeTwoTaylor.coefficients (1 / 20) fixtureLengths U j l‖) ≤ D j)
    (defects : ∀ j : Fin 7, (∑ l ∈ carrier fixtureK 6,
      ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 U
        (DegreeTwoTaylor.coefficients (1 / 20) fixtureLengths U) j l‖) ≤ δ j)
    (mass_horizon : horizonCap A (1 / 16) ≤ 818 / 1000)
    (moment_horizon : horizonCap D (1 / 16) ≤ 3822 / 1000)
    (defect_limits : ∀ q ∈ Finset.range 7, δ q ≤ degreeTwoDefectCap q)
    (prescribed : InS 0 fixtureLengths f) (gauge : f 0 = 0)
    (signed : normalTraction (1 / 20) fixtureLengths primaryPatch
      (PhysicalTimePolynomial.value (DegreeTwoTaylor.coefficients (1 / 20) fixtureLengths U) (1 / 16))
      f ∈ Icc lower upper) :
    ∃ u, Gluing.Solves (1 / 20) (1 / 2000) fixtureLengths 2 U
        (Residual.forcing (1 / 20) fixtureLengths U) (1 / 16) u ∧
      (pressure fixtureLengths (u (1 / 16)) (u (1 / 16)) + f) 0 = 0 ∧
      normalTraction (1 / 20) fixtureLengths primaryPatch (u (1 / 16)) f ∈
        Icc (lower - 808 / 10 ^ 6) (upper + 808 / 10 ^ 6) ∧
      ∀ w, PathIn 0 fixtureLengths (1 / 16) w →
        (∀ t ∈ Icc 0 (1 / 16), Solenoidal fixtureLengths (w t)) →
        (∀ t ∈ Icc 0 (1 / 16), w t =
          Local.mild (1 / 20) fixtureLengths U (Residual.forcing (1 / 20) fixtureLengths U) w t) →
        ∀ t ∈ Icc 0 (1 / 16 : ℝ), w t = u t := by
  obtain ⟨u, solution, path, first, dissipates, unique⟩ :=
    DegreeTwoFixtureExistence.exists_through_degree_two seed real solenoidal mass moment defects
      mass_horizon moment_horizon defect_limits
  let c := DegreeTwoTaylor.coefficients (1 / 20) fixtureLengths U
  let S := carrier fixtureK 3
  let V := horizonCap A (1 / 16)
  let D₀ := horizonCap D (1 / 16)
  let r := envelope (Continuation.rate (1 / 20) D₀ V (1 / 1000)) (Finset.range 7) δ (1 / 16)
  have determinant : fixtureK.det ≠ 0 := by rw [fixtureK_det]; norm_num
  have finite : ∀ j, OnCarrier S (c j) :=
    DegreeTwoTaylor.coefficients_catalogue determinant seed (1 / 20) fixtureLengths
  have full_defect_le (j : Fin 7) : (∑ l ∈ S ∪ Residual.sumCarrier S S,
      ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 (c 0) c j l‖) ≤ δ j := by
    have supported := DegreeTwoTaylor.residual_catalogue determinant seed (1 / 20) fixtureLengths j
    calc
      _ = normRho 0 fixtureLengths (Residual.residualCoefficients (1 / 20) fixtureLengths 2 U c j) :=
        (PhysicalTimePolynomial.defect_coefficient_norm_eq_sum (S := S) (U := U) (c := c)
          rfl finite (1 / 20) fixtureLengths j).symm
      _ ≤ δ j := (DegreeTwoFixtureExistence.normRho_zero_eq_sum supported).trans_le (defects j)
  have A0 (j : Fin 4) : 0 ≤ A j :=
    (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (mass j)
  have V0 : 0 ≤ V := Finset.sum_nonneg fun j _ => mul_nonneg (A0 j) (by positivity)
  have δ0 (q : ℕ) (hq : q ∈ Finset.range 7) : 0 ≤ δ q :=
    (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (defects ⟨q, Finset.mem_range.mp hq⟩)
  have scalar_checks := envelope_bound V0 mass_horizon moment_horizon δ0 defect_limits
  have strict : r < 1 / 1000 := scalar_checks.2.trans_lt (by norm_num)
  obtain ⟨trajectory, error⟩ := normal_traction_le (nu := 1 / 20) (T := 1 / 16) (b := 1 / 1000)
    (L := fixtureLengths) (S := S) (c := c) (A := A) (G := D) (δ := δ) (u := u) (f := f)
    primaryPatch (by norm_num) (by norm_num) finite (DegreeTwoTaylor.coefficients_solenoidal solenoidal _)
    mass moment full_defect_le path (fun t ht => (solution.2 t ht).2.2.1)
    (fun t ht => (solution.2 t ht).2.2.2.2) dissipates first prescribed scalar_checks.1 strict
  have r0 : 0 ≤ r := (normRho_nonneg _ _ _).trans (trajectory (1 / 16) (by constructor <;> norm_num)).1
  have physical := error.trans (traction_budget mass_horizon r0 scalar_checks.2)
  exact ⟨u, solution, by simp only [Pi.add_apply, pressure_zero, gauge, add_zero],
    mem_interval_of_error signed physical, unique⟩

end Navier.Stokes3Analytic.Observation.DegreeTwoFixtureNormal

/-- info: 'Navier.Stokes3Analytic.Observation.DegreeTwoFixtureNormal.exists_through_normal_enclosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.DegreeTwoFixtureNormal.exists_through_normal_enclosure
