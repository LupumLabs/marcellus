import Navier.Semantics.TractionCapScalar

/-! Polynomial witnesses for a stationary complete-cap comparison.

Every finite arithmetic premise is separate from the scalar differential law
and the observation's energy estimate. No witness asserts a moving-domain work
identity, a Korn inequality, existence, or validity of the exact geometry tube.
-/

namespace Navier.Semantics.TractionCap

open Set

set_option autoImplicit false

noncomputable section

/-- Stationary cap coefficient in the differential law for squared radius. -/
def capRate (rho mu K G : ℝ) : ℝ :=
  (K ^ 2 * G ^ 4 / (rho * mu)) ^ (1 / 3 : ℝ)

theorem capRate_nonneg {rho mu K G : ℝ} (hrho : 0 < rho) (hmu : 0 < mu) :
    0 ≤ capRate rho mu K G := by
  unfold capRate
  positivity

theorem capRate_cube {rho mu K G : ℝ} (hrho : 0 < rho) (hmu : 0 < mu) :
    (capRate rho mu K G) ^ 3 * rho * mu = K ^ 2 * G ^ 4 := by
  have hbase : 0 ≤ K ^ 2 * G ^ 4 / (rho * mu) := by positivity
  have cube : (capRate rho mu K G) ^ 3 = K ^ 2 * G ^ 4 / (rho * mu) := by
    unfold capRate
    rw [← Real.rpow_mul_natCast hbase]
    norm_num
  rw [cube]
  field_simp

/-- A cube comparison suffices to check the real forcing coefficient. -/
theorem capRate_le {rho mu K G c : ℝ} (hrho : 0 < rho) (hmu : 0 < mu)
    (hc : 0 ≤ c) (upper : K ^ 2 * G ^ 4 ≤ c ^ 3 * rho * mu) :
    capRate rho mu K G ≤ c := by
  apply (pow_le_pow_iff_left₀ (capRate_nonneg hrho hmu) hc (by decide : (3 : ℕ) ≠ 0)).mp
  have scaled : (capRate rho mu K G) ^ 3 * (rho * mu) ≤ c ^ 3 * (rho * mu) := by
    simpa only [← mul_assoc, capRate_cube hrho hmu] using upper
  exact (mul_le_mul_iff_of_pos_right (mul_pos hrho hmu)).mp scaled

/-- The report's sufficient scalar Korn margin can be checked polynomially.
This compares constants; the flat-slab and graph Korn inequalities remain
separate analytic obligations. -/
theorem korn_bound_of_polynomial_margin {Hmin Hmax delta K : ℝ}
    (hmin : 0 < Hmin) (hmax : 0 ≤ Hmax) (hdelta : 3 * delta < 1)
    (hK : 0 ≤ K)
    (margin : 4 * Hmax ≤ K ^ 2 * (1 - 3 * delta) ^ 2 * Hmin) :
    2 * Real.sqrt (Hmax / Hmin) / (1 - 3 * delta) ≤ K := by
  have denominator : 0 < 1 - 3 * delta := by linarith
  have ratio_nonneg : 0 ≤ Hmax / Hmin := div_nonneg hmax hmin.le
  have ratio_bound : 4 * (Hmax / Hmin) ≤ K ^ 2 * (1 - 3 * delta) ^ 2 := by
    have divided := (div_le_iff₀ hmin).mpr margin
    simpa only [mul_div_assoc] using divided
  have root_square := Real.sq_sqrt ratio_nonneg
  have square_bound : (2 * Real.sqrt (Hmax / Hmin)) ^ 2 ≤
      (K * (1 - 3 * delta)) ^ 2 := by
    nlinarith only [root_square, ratio_bound]
  have numerator_bound := (sq_le_sq₀ (by positivity : 0 ≤ 2 * Real.sqrt (Hmax / Hmin))
    (mul_nonneg hK denominator.le)).mp square_bound
  exact (div_le_iff₀ denominator).mpr numerator_bound

/-- Real interpretation of the finite checker's four polynomial inequalities. -/
structure PolynomialWitness
    (rho mu g K G T y0 q c yUpper CobsSquared heightUpper : ℝ) : Prop where
  density_pos : 0 < rho
  viscosity_pos : 0 < mu
  gravity_pos : 0 < g
  korn_nonneg : 0 ≤ K
  defect_cap_nonneg : 0 ≤ G
  horizon_nonneg : 0 ≤ T
  initial_radius_nonneg : 0 ≤ y0
  initial_power_nonneg : 0 ≤ q
  cap_forcing_nonneg : 0 ≤ c
  radius_upper_nonneg : 0 ≤ yUpper
  observation_norm_squared_nonneg : 0 ≤ CobsSquared
  height_upper_nonneg : 0 ≤ heightUpper
  initial_power : y0 ^ 4 ≤ q ^ 3
  cap_forcing : K ^ 2 * G ^ 4 ≤ c ^ 3 * rho * mu
  radius : (q + T * c) ^ 3 ≤ yUpper ^ 4
  height : CobsSquared * yUpper ^ 2 ≤ heightUpper ^ 2 * rho * g

/-- The checked radius dominates any nonnegative squared radius satisfying the
stationary differential forcing law. Endpoint differentiability is unnecessary. -/
theorem PolynomialWitness.square_radius_bound
    {rho mu g K G T y0 q c yUpper CobsSquared heightUpper : ℝ}
    (w : PolynomialWitness rho mu g K G T y0 q c yUpper CobsSquared heightUpper)
    {e e' : ℝ → ℝ}
    (continuous : ContinuousOn e (Icc 0 T))
    (nonnegative : ∀ t ∈ Icc 0 T, 0 ≤ e t)
    (derivative : ∀ t ∈ Ioo 0 T, HasDerivAt e (e' t) t)
    (forcing : ∀ t ∈ Ioo 0 T,
      e' t ≤ (3 / 2 : ℝ) * capRate rho mu K G * (e t) ^ (1 / 3 : ℝ))
    (initial : e 0 ≤ y0 ^ 2) :
    e T ≤ yUpper ^ 2 := by
  have initial_nonneg := nonnegative 0 (left_mem_Icc.mpr w.horizon_nonneg)
  have initial_square : (e 0) ^ 2 ≤ q ^ 3 := by
    have upper := pow_le_pow_left₀ initial_nonneg initial 2
    calc
      (e 0) ^ 2 ≤ (y0 ^ 2) ^ 2 := upper
      _ = y0 ^ 4 := by ring
      _ ≤ q ^ 3 := w.initial_power
  have rate_upper := capRate_le w.density_pos w.viscosity_pos
    w.cap_forcing_nonneg w.cap_forcing
  have bound := stationary_square_bound w.horizon_nonneg w.cap_forcing_nonneg
    w.initial_power_nonneg continuous nonnegative derivative
    (fun t ht => (forcing t ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left rate_upper (by norm_num))
      (Real.rpow_nonneg (nonnegative t (Ioo_subset_Icc_self ht)) _))) initial_square
  simp only [sub_zero] at bound
  have squared : (e T) ^ 2 ≤ (yUpper ^ 2) ^ 2 := by
    simpa only [← pow_mul] using bound.trans w.radius
  exact (pow_le_pow_iff_left₀
    (nonnegative T (right_mem_Icc.mpr w.horizon_nonneg))
    (sq_nonneg yUpper) (by decide : (2 : ℕ) ≠ 0)).mp squared

/-- An independently supplied squared observation estimate maps the checked
state radius to a physical height interval. -/
theorem PolynomialWitness.height_bound
    {rho mu g K G T y0 q c yUpper CobsSquared heightUpper : ℝ}
    (w : PolynomialWitness rho mu g K G T y0 q c yUpper CobsSquared heightUpper)
    {e e' : ℝ → ℝ} {observation : ℝ}
    (continuous : ContinuousOn e (Icc 0 T))
    (nonnegative : ∀ t ∈ Icc 0 T, 0 ≤ e t)
    (derivative : ∀ t ∈ Ioo 0 T, HasDerivAt e (e' t) t)
    (forcing : ∀ t ∈ Ioo 0 T,
      e' t ≤ (3 / 2 : ℝ) * capRate rho mu K G * (e t) ^ (1 / 3 : ℝ))
    (initial : e 0 ≤ y0 ^ 2)
    (observation_energy : observation ^ 2 * rho * g ≤ CobsSquared * e T) :
    |observation| ≤ heightUpper := by
  have radius := w.square_radius_bound continuous nonnegative derivative forcing initial
  have cap := mul_le_mul_of_nonneg_left radius w.observation_norm_squared_nonneg
  have scaled : observation ^ 2 * (rho * g) ≤ heightUpper ^ 2 * (rho * g) := by
    calc
      observation ^ 2 * (rho * g) ≤ CobsSquared * e T := by
        simpa only [mul_assoc] using observation_energy
      _ ≤ CobsSquared * yUpper ^ 2 := cap
      _ ≤ heightUpper ^ 2 * (rho * g) := by simpa only [mul_assoc] using w.height
  have squared := (mul_le_mul_iff_of_pos_right (mul_pos w.density_pos w.gravity_pos)).mp scaled
  exact (sq_le_sq₀ (abs_nonneg observation) w.height_upper_nonneg).mp (by simpa only [sq_abs] using squared)

end

end Navier.Semantics.TractionCap

/-- info: 'Navier.Semantics.TractionCap.capRate_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCap.capRate_nonneg

/-- info: 'Navier.Semantics.TractionCap.capRate_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCap.capRate_cube

/-- info: 'Navier.Semantics.TractionCap.capRate_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCap.capRate_le

/-- info: 'Navier.Semantics.TractionCap.korn_bound_of_polynomial_margin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCap.korn_bound_of_polynomial_margin

/-- info: 'Navier.Semantics.TractionCap.PolynomialWitness.square_radius_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCap.PolynomialWitness.square_radius_bound

/-- info: 'Navier.Semantics.TractionCap.PolynomialWitness.height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.TractionCap.PolynomialWitness.height_bound
