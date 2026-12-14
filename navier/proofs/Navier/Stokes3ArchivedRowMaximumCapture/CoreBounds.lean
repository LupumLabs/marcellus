import Navier.Stokes3ArchivedRowMaximumCapture.Terminal
import Navier.Stokes3Analytic.Reference.PhaseTransfer

/-! Exact original core operands for the terminal row theorem. -/

open Aeneas Std Result
open Navier.Stokes3Analytic Navier.Stokes3Analytic.Observation
open Navier.Stokes3Analytic.Reference

namespace NavierStokes3ArchivedRowMaximumCapture

open cartesian.stokes3.certificate.observation.row
open DegreeTwoFixtureNormal (primaryPatch)
open EnergyBasis Lattice Supplier

set_option autoImplicit false

/-- The physical frequencies of the three original seed records. -/
def seedMode (j : Fin 3) : Mode := frequency fixtureK (unit j)

private theorem determinant : fixtureK.det ≠ 0 := by rw [fixtureK_det]; decide

private theorem seed_nonzero (j : Fin 3) : seedMode j ≠ 0 :=
  index_frequency_nonzero determinant (unitIndex (N := 1) le_rfl j)

private theorem seed_distinct (j k : Fin 3) (different : j ≠ k) :
    seedMode j ≠ seedMode k ∧ seedMode j ≠ -seedMode k :=
  ⟨fun same => different (unit_injective (frequency_injective determinant same)),
    index_frequency_ne_neg determinant (unitIndex (N := 1) le_rfl j) (unitIndex le_rfl k)⟩

private theorem zero_phase_rows :
    initialField fixtureK 0 PrimarySeeds.amplitudes =
      sineRows seedMode PrimarySeeds.amplitudes := by
  funext m
  ext i
  rw [initialField_apply, sineRows_coord]
  refine Finset.sum_congr rfl fun j _ => ?_
  have phaseOne : Residual.phase (fun k => (((0 : Fin 3 → ℚ) k : ℚ) : ℝ)) (unit j) = 1 := by
    simp [Residual.phase, Residual.phaseAngle]
  have conjTwo : starRingEnd ℂ (2 : ℂ) = 2 := by
    change starRingEnd ℂ ((2 : ℝ) : ℂ) = ((2 : ℝ) : ℂ)
    exact Complex.conj_ofReal 2
  simp only [seedMode, pairScalar, sineAmplitude, phaseOne, mul_one]
  split_ifs with original reflected
  · exact (index_frequency_ne_neg determinant (unitIndex (N := 1) le_rfl j)
      (unitIndex le_rfl j) (original.symm.trans reflected)).elim
  all_goals (push_cast; simp [conjTwo] <;> ring)

/-- The exact original velocity uses its physical additive character at every signed mode.
The negative seed uses the character at the negative raw index. -/
theorem primary_velocity_hasPhase :
    PhaseTransfer.HasPhase fixtureK (fun j => (PrimarySeeds.turns j : ℝ))
      (sineRows seedMode PrimarySeeds.amplitudes) PrimarySeeds.velocity := by
  rw [← zero_phase_rows, PrimarySeeds.velocity]
  exact PhaseTransfer.initial_hasPhase determinant PrimarySeeds.turns PrimarySeeds.amplitudes

private theorem velocity_norm_eq (m : Mode) :
    ‖PrimarySeeds.velocity m‖ = ‖sineRows seedMode PrimarySeeds.amplitudes m‖ := by
  by_cases lattice : m ∈ fixtureLattice
  · obtain ⟨n, rfl⟩ := mem_latticeOf.mp lattice
    change ‖PrimarySeeds.velocity (frequency fixtureK n)‖ =
      ‖sineRows seedMode PrimarySeeds.amplitudes (frequency fixtureK n)‖
    rw [primary_velocity_hasPhase n, norm_smul, Residual.norm_phase, one_mul]
  · have outside : m ∉ carrier fixtureK 1 := fun member => lattice (carrier_lattice _ _ member)
    rw [PrimarySeeds.velocity_onCarrier m outside, ← zero_phase_rows,
      initialField_onCarrier (N := 1) le_rfl fixtureK 0 PrimarySeeds.amplitudes m outside]

private theorem seed_wave_square (j : Fin 3) :
    normSq (wave fixtureScale (seedMode j)) = (![361, 469, 1036] : Fin 3 → ℤ) j := by
  rw [seedMode, frequency_unit]
  fin_cases j <;> with_unfolding_all decide

private theorem seed_amplitude_square (j : Fin 3) :
    dotQ (PrimarySeeds.amplitudes j) (PrimarySeeds.amplitudes j) =
      (![13 / 80, 11 / 160, 19 / 1250] : Fin 3 → ℚ) j := by
  fin_cases j <;> with_unfolding_all decide

private theorem scale_upper : Real.pi / (15 : ℝ) ≤ 314160 / 1500000 := by
  have pi := SharpNormal.pi_words_bracket.2
  norm_num [SharpNormal.piUpper, SharpNormal.piScale] at pi
  linarith

private theorem sqrt_cap {x upper : ℝ} (positive : 0 ≤ upper) (square : x ≤ upper ^ 2) :
    √x ≤ upper := (Real.sqrt_le_left positive).2 square

/-- The original signed Fourier core has first unweighted moment at most 29/8. -/
theorem primary_core_moment_le : H 0 fixtureLengths PrimarySeeds.velocity ≤ 29 / 8 := by
  have moment_eq : H 0 fixtureLengths PrimarySeeds.velocity =
      H 0 fixtureLengths (sineRows seedMode PrimarySeeds.amplitudes) := by
    unfold H
    exact tsum_congr fun m => by rw [velocity_norm_eq]
  rw [moment_eq, H_sineRows fixture_scaled PrimarySeeds.amplitudes seed_nonzero seed_distinct]
  have roots :
      (∑ j, √(normSq (wave fixtureScale (seedMode j)) : ℝ) *
        √(dotQ (PrimarySeeds.amplitudes j) (PrimarySeeds.amplitudes j) : ℝ)) =
      √(361 * (13 / 80 : ℝ)) + √(469 * (11 / 160 : ℝ)) + √(1036 * (19 / 1250 : ℝ)) := by
    rw [Fin.sum_univ_three, seed_wave_square, seed_wave_square, seed_wave_square,
      seed_amplitude_square, seed_amplitude_square, seed_amplitude_square]
    change √((361 : ℤ) : ℝ) * √(((13 / 80 : ℚ) : ℝ)) +
      √((469 : ℤ) : ℝ) * √(((11 / 160 : ℚ) : ℝ)) +
      √((1036 : ℤ) : ℝ) * √(((19 / 1250 : ℚ) : ℝ)) = _
    push_cast
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 361),
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 469),
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1036)]
  rw [roots]
  have first : √(361 * (13 / 80 : ℝ)) ≤ 76592 / 10000 := sqrt_cap (by norm_num) (by norm_num)
  have second : √(469 * (11 / 160 : ℝ)) ≤ 56784 / 10000 := sqrt_cap (by norm_num) (by norm_num)
  have third : √(1036 * (19 / 1250 : ℝ)) ≤ 39683 / 10000 := sqrt_cap (by norm_num) (by norm_num)
  change Real.pi / (15 : ℝ) * _ ≤ _
  calc
    _ ≤ (314160 / 1500000 : ℝ) * (76592 / 10000 + 56784 / 10000 + 39683 / 10000) :=
      mul_le_mul scale_upper (add_le_add (add_le_add first second) third) (by positivity) (by norm_num)
    _ ≤ _ := by norm_num

private theorem seed_wave_le (j : Fin 3) : ‖kappa fixtureLengths (seedMode j)‖ ≤ 27 / 4 := by
  have bound : normSq (wave fixtureScale (seedMode j)) ≤ 1036 := by
    rw [seed_wave_square]
    fin_cases j <;> decide
  rw [norm_kappa_eq fixture_scaled]
  have br : (normSq (wave fixtureScale (seedMode j)) : ℝ) ≤ 1036 := by exact_mod_cast bound
  have root : √(normSq (wave fixtureScale (seedMode j)) : ℝ) ≤ 161 / 5 :=
    (Real.sqrt_le_sqrt br).trans (sqrt_cap (by norm_num) (by norm_num))
  change Real.pi / (15 : ℝ) * _ ≤ _
  calc
    _ ≤ (314160 / 1500000 : ℝ) * (161 / 5) :=
      mul_le_mul scale_upper root (Real.sqrt_nonneg _) (by norm_num)
    _ ≤ _ := by norm_num

private theorem order_one_unit (n : Supplier.Index 1) : ∃ j : Fin 3, n.val = unit j := by
  obtain ⟨positive, total⟩ := mem_rawModes.mp n.property
  change |n.val 0| + |n.val 1| + |n.val 2| ≤ 1 at total
  have a0 := abs_nonneg (n.val 0)
  have a1 := abs_nonneg (n.val 1)
  have a2 := abs_nonneg (n.val 2)
  rcases positive with h | ⟨h0, h⟩ | ⟨h0, h1, h⟩
  · rw [abs_of_pos h] at total
    have hn : n.val 0 = 1 := by omega
    have hn1 : n.val 1 = 0 := abs_eq_zero.mp (by omega)
    have hn2 : n.val 2 = 0 := abs_eq_zero.mp (by omega)
    refine ⟨0, ?_⟩
    funext i
    fin_cases i <;> simp [unit, hn, hn1, hn2]
  · rw [h0, abs_zero, abs_of_pos h] at total
    have hn : n.val 1 = 1 := by omega
    have hn2 : n.val 2 = 0 := abs_eq_zero.mp (by omega)
    refine ⟨1, ?_⟩
    funext i
    fin_cases i <;> simp [unit, h0, hn, hn2]
  · rw [h0, h1, abs_zero, abs_of_pos h] at total
    have hn : n.val 2 = 1 := by omega
    refine ⟨2, ?_⟩
    funext i
    fin_cases i <;> simp [unit, h0, h1, hn]

/-- The entire signed support of the original core has physical wave norm at most 27/4. -/
theorem primary_core_wave_le : ∀ m ∈ carrier fixtureK 1, ‖kappa fixtureLengths m‖ ≤ 27 / 4 := by
  classical
  intro m member
  rcases Finset.mem_union.mp member with positive | negative
  · obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp positive
    obtain ⟨j, eq⟩ := order_one_unit n
    rw [eq]
    exact seed_wave_le j
  · obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp negative
    obtain ⟨j, eq⟩ := order_one_unit n
    rw [eq, Energy.norm_kappa_neg]
    exact seed_wave_le j

/-- The accepted fixture maximum and exact original core caps give the terminal normal
traction bound. The correction and continuation radius still concern the same reference. -/
theorem fixture_terminal_normal_error_checked_core (out : mixed_core.Maximum)
    (success : mixed_core.fixture_maximum = ok (.Ok out))
    {u v : Coeff} {r : ℝ}
    (fu : InX 0 fixtureLengths u) (fv : InX 0 fixtureLengths v)
    (hu : InH 0 fixtureLengths u) (hv : InH 0 fixtureLengths v)
    (solenoidal : Solenoidal fixtureLengths (u - v))
    (mean : MeanZero (u - v)) (supported : Supported fixtureLattice (u - v))
    (correctionMass : normRho 0 fixtureLengths (v - PrimarySeeds.velocity) ≤ 1 / 40)
    (radius : normRho 0 fixtureLengths (u - v) ≤ r) :
    let f := PrescribedCosines.fixturePressure
    (Pressure.pressure fixtureLengths u u + f) 0 = 0 ∧
    (Pressure.pressure fixtureLengths v v + f) 0 = 0 ∧
    |FinitePolynomialNormal.normalTraction (1 / 20) fixtureLengths primaryPatch u f -
      FinitePolynomialNormal.normalTraction (1 / 20) fixtureLengths primaryPatch v f| ≤
        (863 / 1000 : ℝ) * r + (12 / 25 : ℝ) * r ^ 2 :=
  fixture_terminal_normal_error_le out success fu fv hu hv solenoidal mean supported
    correctionMass primary_core_moment_le primary_core_wave_le radius

end NavierStokes3ArchivedRowMaximumCapture

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.primary_velocity_hasPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.primary_velocity_hasPhase

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.primary_core_moment_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.primary_core_moment_le

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.primary_core_wave_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.primary_core_wave_le

/-- info: 'NavierStokes3ArchivedRowMaximumCapture.fixture_terminal_normal_error_checked_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes3ArchivedRowMaximumCapture.fixture_terminal_normal_error_checked_core
