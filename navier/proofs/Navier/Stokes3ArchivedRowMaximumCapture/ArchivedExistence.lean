import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedCapsRows
import Navier.Stokes3ArchivedRowMaximumCapture.ArchivedContinuation
import Navier.Stokes3Analytic.Observation.DegreeTwoFixtureExistence

/-! Nonlinear mild existence and the terminal-radius handoff on the original torus. -/

namespace NavierStokes3ArchivedRowMaximumCapture.ArchivedExistence

open Set MeasureTheory
open Navier.Stokes3Analytic Navier.Stokes3Analytic.Observation Navier.Stokes3Analytic.Reference
open Lattice Supplier FinitePath Mild TwoSlab Continuation Regularity
open ArchivedCorrection ArchivedContinuation
open scoped ENNReal

set_option autoImplicit false

private theorem determinant : fixtureK.det ≠ 0 := by rw [fixtureK_det]; norm_num

private theorem seed_subset : carrier fixtureK 1 ⊆ carrier fixtureK 3 := by
  intro l present
  obtain ⟨m, rfl, size⟩ := carrier_raw present
  have nonzero : frequency fixtureK m ≠ 0 :=
    fun zero => zero_not_carrier determinant (zero ▸ present)
  exact frequency_mem_carrier_of_bound fixtureK m nonzero (size.trans (by decide))

private noncomputable def seedEquiv : Fin 3 ≃ Supplier.Index 1 :=
  Equiv.ofBijective (unitIndex le_rfl) ⟨unitIndex_injective le_rfl, by
    change ∀ m : Supplier.Index 1, ∃ j : Fin 3, unitIndex le_rfl j = m
    with_unfolding_all decide⟩

private noncomputable def seedAmplitude (j : Fin 3) : Fin 3 → ℂ :=
  sineAmplitude PrimarySeeds.turns (unit j) (fun i => ((PrimarySeeds.amplitudes j i / 2 : ℚ) : ℝ))

private theorem seed_amplitude_le (j : Fin 3) :
    ‖(WithLp.toLp 2 (seedAmplitude j) : FinitePath.Vector)‖ ≤
      (![41 / 100, 53 / 200, 1 / 8] : Fin 3 → ℝ) j / 2 := by
  rw [seedAmplitude, sineAmplitude_norm, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  fin_cases j <;> rw [Real.sqrt_le_left (by norm_num [Matrix.cons_val_two])]
  all_goals norm_num [PrimarySeeds.amplitudes, Fin.sum_univ_three, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ]

/-- The complete signed seed mass uses the three original amplitudes and no phase bound. -/
theorem primary_mass_le : normRho 0 fixtureLengths PrimarySeeds.velocity ≤ 4 / 5 := by
  let a : Supplier.Index 1 → Fin 3 → ℂ := fun m => seedAmplitude (seedEquiv.symm m)
  have at_seed (j : Fin 3) : a (seedEquiv j) = seedAmplitude j := by simp [a]
  have represented : PrimarySeeds.velocity = packet fixtureK 1 a := by
    funext l
    ext i
    rw [PrimarySeeds.velocity, initialField_apply]
    change (∑ j : Fin 3, pairScalar fixtureK (unit j) (seedAmplitude j) l i) =
      ∑ m : Supplier.Index 1, pairScalar fixtureK m.val (a m) l i
    apply Fintype.sum_equiv seedEquiv
    intro j
    rw [at_seed]
    rfl
  rw [represented, packet_normRho determinant]
  simp only [Trace.weight_zero, one_mul]
  have sum_eq : (∑ m : Supplier.Index 1, ‖(WithLp.toLp 2 (a m) : FinitePath.Vector)‖) =
      ∑ j : Fin 3, ‖(WithLp.toLp 2 (seedAmplitude j) : FinitePath.Vector)‖ :=
    (Fintype.sum_equiv seedEquiv _ _ (fun j => by rw [at_seed])).symm
  rw [sum_eq]
  have bound := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun j _ => seed_amplitude_le j)
  norm_num [Fin.sum_univ_three, Matrix.cons_val_two] at bound ⊢
  linarith

private noncomputable def stationary : Fin 4 → Coeff := ![PrimarySeeds.velocity, 0, 0, 0]

private noncomputable def massCap : Fin 4 → ℝ := ![4 / 5, 0, 0, 0]

private noncomputable def momentCap : Fin 4 → ℝ := ![29 / 8, 0, 0, 0]

private noncomputable def defectCap (q : ℕ) : ℝ := if q = 0 then 29 / 10 else 0

private theorem stationary_finite (j : Fin 4) : OnCarrier (carrier fixtureK 3) (stationary j) := by
  fin_cases j
  · exact PrimarySeeds.velocity_onCarrier.mono seed_subset
  all_goals exact onCarrier_zero _

private theorem stationary_solenoidal (j : Fin 4) : Solenoidal fixtureLengths (stationary j) := by
  fin_cases j
  · exact PrimarySeeds.velocity_solenoidal
  all_goals
    intro l
    change Bilinear.dot fixtureLengths l 0 = 0
    simp [Bilinear.dot]

private theorem stationary_mass (j : Fin 4) :
    (∑ l ∈ carrier fixtureK 3, ‖stationary j l‖) ≤ massCap j := by
  fin_cases j
  · change (∑ l ∈ carrier fixtureK 3, ‖stationary 0 l‖) ≤ 4 / 5
    rw [← DegreeTwoFixtureExistence.normRho_zero_eq_sum (stationary_finite 0)]
    exact primary_mass_le
  all_goals norm_num [stationary, massCap, Matrix.cons_val_two, Matrix.cons_val_three]

private theorem stationary_moment (j : Fin 4) :
    (∑ l ∈ carrier fixtureK 3, ‖kappa fixtureLengths l‖ * ‖stationary j l‖) ≤ momentCap j := by
  fin_cases j
  · change (∑ l ∈ carrier fixtureK 3, ‖kappa fixtureLengths l‖ * ‖stationary 0 l‖) ≤ 29 / 8
    have sum_eq := H_eq_sum (stationary_finite 0) 0 fixtureLengths
    simp only [Trace.weight_zero, one_mul] at sum_eq
    exact sum_eq.ge.trans primary_core_moment_le
  all_goals norm_num [stationary, momentCap, Matrix.cons_val_two, Matrix.cons_val_three]

private theorem stationary_defect_eq (j : Fin 7) :
    Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity stationary j =
      if j.val = 0 then Bilinear.B fixtureLengths PrimarySeeds.velocity PrimarySeeds.velocity else 0 := by
  have diagonal_zero : Residual.diagonal (1 / 20) fixtureLengths (0 : Coeff) = 0 := by
    funext l
    simp [Residual.diagonal]
  fin_cases j <;> norm_num [stationary, Residual.residualCoefficients, Residual.linearCoefficients,
    Residual.convectionCoefficients, diagonal_zero,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ, Matrix.vecTail, Matrix.vecHead]
  all_goals
    funext l
    simp only [Pi.add_apply, Local.B_zero_left, Local.B_zero_right, add_zero, Pi.zero_apply]

set_option maxRecDepth 1024 in
set_option maxHeartbeats 800000 in
private theorem stationary_defects (j : Fin 7) :
    (∑ l ∈ carrier fixtureK 3 ∪ Residual.sumCarrier (carrier fixtureK 3) (carrier fixtureK 3),
      ‖Residual.residualCoefficients (1 / 20) fixtureLengths 2 PrimarySeeds.velocity stationary j l‖) ≤
        defectCap j := by
  rw [← PhysicalTimePolynomial.defect_coefficient_norm_eq_sum (U := PrimarySeeds.velocity)
    rfl stationary_finite (1 / 20) fixtureLengths j, stationary_defect_eq]
  by_cases origin : j.val = 0
  · rw [if_pos origin, defectCap, if_pos origin]
    have finite := PrimarySeeds.velocity_onCarrier
    exact (Bilinear.bilinear_estimate (by norm_num) (inX finite 0 fixtureLengths)
      (inH finite 0 fixtureLengths)).2.2.trans ((mul_le_mul primary_mass_le primary_core_moment_le
        (tsum_nonneg (moment_term_nonneg 0 fixtureLengths _)) (by norm_num)).trans (by norm_num))
  · simp [origin, defectCap, Local.normRho_zero]

private theorem restart_kernel : J (1 / 20) (1 / 512) ≤ 1 / 5 :=
  (Local.J_mono (nu := 1 / 20) (by norm_num) (show (1 / 512 : ℝ) ≤ 1 / 500 by norm_num)).trans
    (J_fixture ▸ J_fixture_lt_one_fifth.le)

private theorem stationary_ceiling :
    (21 / 20 : ℝ) * FinitePolynomialNormal.horizonCap massCap (1 / 16) + 8 / 25 ≤ 7 / 6 := by
  norm_num [FinitePolynomialNormal.horizonCap, massCap, Fin.sum_univ_four, Matrix.cons_val_two,
    Matrix.cons_val_three]

private theorem stationary_barrier :
    gronwallBound 0 (Continuation.rate (1 / 20)
      (21 / 20 * FinitePolynomialNormal.horizonCap momentCap (1 / 16))
      (21 / 20 * FinitePolynomialNormal.horizonCap massCap (1 / 16)) (8 / 25)) (31 / 10) (1 / 16) ≤ 8 / 25 := by
  have rate_le : Continuation.rate (1 / 20)
      (21 / 20 * FinitePolynomialNormal.horizonCap momentCap (1 / 16))
      (21 / 20 * FinitePolynomialNormal.horizonCap massCap (1 / 16)) (8 / 25) ≤ 11 := by
    norm_num [Continuation.rate, FinitePolynomialNormal.horizonCap, massCap, momentCap,
      Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]
  have exponential : Real.exp ((11 : ℝ) * (1 / 16)) ≤ 2 :=
    (exp_le_taylorUpper (n := 5) (by norm_num) (by norm_num) (by decide)).trans
      (by norm_num [taylorUpper, Finset.sum_range_succ, Nat.factorial])
  exact ((gronwallBound_mono_rate le_rfl (by norm_num) (by norm_num) rate_le).trans
    (gronwallBound_le_sum (J := 1 / 11) le_rfl (by norm_num) (by norm_num) exponential
      (fun _ => by norm_num) (fun impossible => by norm_num at impossible))).trans (by norm_num)

/-- One solution with the regularity and invariant subspace used by the archived continuation. -/
structure Solution (u : ℝ → Coeff) : Prop where
  solves : Gluing.Solves (1 / 20) (1 / 2000) fixtureLengths 2 PrimarySeeds.velocity
    (Residual.forcing (1 / 20) fixtureLengths PrimarySeeds.velocity) (1 / 16) u
  path : PathIn 0 fixtureLengths (1 / 16) u
  terminalMoment : InH 0 fixtureLengths (u (1 / 16))
  dissipation : (∫⁻ t in Ioc 0 (1 / 16), Dissipation.dissipation 0 fixtureLengths (u t)) ≠ ∞
  support : ∀ t ∈ Icc 0 (1 / 16), Supported fixtureLattice (u t)
  unique : ∀ w, PathIn 0 fixtureLengths (1 / 16) w →
    (∀ t ∈ Icc 0 (1 / 16), Solenoidal fixtureLengths (w t)) →
    (∀ t ∈ Icc 0 (1 / 16), w t = Local.mild (1 / 20) fixtureLengths PrimarySeeds.velocity
      (Residual.forcing (1 / 20) fixtureLengths PrimarySeeds.velocity) w t) →
    ∀ t ∈ Icc 0 (1 / 16 : ℝ), w t = u t

private theorem solution_support {u : ℝ → Coeff}
    (solves : Gluing.Solves (1 / 20) (1 / 2000) fixtureLengths 2 PrimarySeeds.velocity
      (Residual.forcing (1 / 20) fixtureLengths PrimarySeeds.velocity) (1 / 16) u) :
    ∀ t ∈ Icc 0 (1 / 16), Supported fixtureLattice (u t) := by
  refine solves_supported (by norm_num) (by norm_num) solves ?_ (fun _ _ => ?_)
  · exact fun l outside => PrimarySeeds.velocity_onCarrier l
      (fun present => outside (carrier_lattice _ _ present))
  · exact fun l outside => (Residual.diagonal_onCarrier PrimarySeeds.velocity_onCarrier
      (1 / 20) fixtureLengths) l (fun present => outside (carrier_lattice _ _ present))

set_option maxRecDepth 1024 in
set_option maxHeartbeats 800000 in
/-- The original stationary seed and its viscous force supply a rough restart reference.
The fixed points glued through `1/16` solve the full nonlinear equation. -/
theorem exists_solution : ∃ u, Solution u := by
  have mean : MeanZero PrimarySeeds.velocity :=
    PrimarySeeds.velocity_onCarrier 0 (zero_not_carrier determinant)
  have force := DegreeTwoFixtureWeights.stationary_force_le PrimarySeeds.velocity_onCarrier
    (primary_mass_le.trans (by norm_num))
  have residual : (21 / 20 : ℝ) * PolynomialBarrier.residual (Finset.range 7) defectCap (1 / 16) ≤ 31 / 10 := by
    norm_num [PolynomialBarrier.residual, defectCap, Finset.sum_range_succ]
  obtain ⟨u, solves, path, terminalMoment, dissipation, unique⟩ := FinitePolynomialExistence.exists_through
    (nu := 1 / 20) (ρ := 1 / 2000) (h := 1 / 512) (n := 32) (T := 1 / 16) (M := 2) (G := 3)
    (K0 := 7 / 6) (Jd := 1 / 5) (W := 21 / 20) (b := 8 / 25) (ε := 31 / 10)
    (c := stationary) (A := massCap) (D := momentCap) (δ := defectCap)
    (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num)
    stationary_finite PrimarySeeds.velocity_real mean stationary_solenoidal
    stationary_mass stationary_moment stationary_defects (by norm_num)
    (fun l => @DegreeTwoFixtureWeights.residual_weight_le l) force
    restart_kernel (by norm_num) (by norm_num) residual stationary_ceiling stationary_barrier
  exact ⟨u, solves, path, terminalMoment, dissipation, solution_support solves, unique⟩

/-- The actual solution and the archived terminal state both retain the lattice and zero mode. -/
theorem terminal_difference {u : ℝ → Coeff} (solution : Solution u) :
    Solenoidal fixtureLengths (u (1 / 16) - endpoint) ∧
    MeanZero (u (1 / 16) - endpoint) ∧ Supported fixtureLattice (u (1 / 16) - endpoint) := by
  have at_end : (1 / 16 : ℝ) ∈ Icc 0 (1 / 16) := ⟨by norm_num, le_rfl⟩
  have facts := solution.solves.2 _ at_end
  have reference := PhysicalTimePolynomial.supplies_reference (U := second.coeff 0) rfl
    ArchivedCaps.second_finite (1 / 20) fixtureLengths (1 / 32) ArchivedCaps.second_solenoidal
  have endpoint_sol : Solenoidal fixtureLengths endpoint :=
    reference.solenoidal _ ⟨by norm_num, le_rfl⟩
  have finite : OnCarrier (carrier fixtureK 3) endpoint := by
    change OnCarrier _ (PhysicalTimePolynomial.value second.coeff (1 / 32))
    rw [PhysicalTimePolynomial.value_eq]
    exact Residual.polynomial_onCarrier ArchivedCaps.second_finite _
  have endpoint_mean : MeanZero endpoint := finite 0 (zero_not_carrier determinant)
  refine ⟨Pressure.solenoidal_sub facts.2.2.1 endpoint_sol, Local.MeanZero.sub facts.2.1 endpoint_mean, ?_⟩
  intro l outside
  rw [Pi.sub_apply, solution.support _ at_end l outside,
    finite l (fun present => outside (carrier_lattice _ _ present)), sub_zero]

/-- The standard zero-mean dynamic pressure and the original prescribed pressure share the gauge. -/
theorem pressure_gauge (u : ℝ → Coeff) (t : ℝ) :
    (Pressure.pressure fixtureLengths (u t) (u t) + PrescribedCosines.fixturePressure) 0 = 0 := by
  simp [Pressure.pressure_zero, PrescribedCosines.fixturePressure_zero]

/-- The two archived checks apply to the same nonlinear solution on `[0, 1/16]`. -/
theorem exists_with_terminal_radius
    (firstCaps : first.Caps (1 / 20) fixtureLengths PrimarySeeds.velocity (carrier fixtureK 1))
    (secondCaps : second.Caps (1 / 20) fixtureLengths PrimarySeeds.velocity (carrier fixtureK 1)) :
    ∃ u, Solution u ∧ normRho 0 fixtureLengths (u (1 / 16) - endpoint) ≤ 145 / 10 ^ 6 := by
  obtain ⟨u, solution⟩ := exists_solution
  exact ⟨u, solution, terminal_radius firstCaps secondCaps solution.path
    (fun t ht => (solution.solves.2 t ht).2.2.1) (fun t ht => (solution.solves.2 t ht).2.2.2.2)
    solution.dissipation⟩

end NavierStokes3ArchivedRowMaximumCapture.ArchivedExistence

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedExistence.primary_mass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedExistence.primary_mass_le

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedExistence.exists_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedExistence.exists_solution

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedExistence.terminal_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedExistence.terminal_difference

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedExistence.pressure_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedExistence.pressure_gauge

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.ArchivedExistence.exists_with_terminal_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.ArchivedExistence.exists_with_terminal_radius
