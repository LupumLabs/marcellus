import Max.Remeshing.RemeshingWhitneyAnnulusUniqueness

/-!
# Observation memory on the split Whitney annulus

On the homogeneous fine Gauss directions, the kernel of physical projection is
the two-coordinate pulse oscillator. The original assembled midpoint equations
preserve this oscillator and intertwine with the independently assembled coarse
equations. The literal loop and its first future read identify both hidden
coordinates, with charge given by the original fine masses.
-/

namespace Max.RemeshingWhitneyAnnulusMemory

open Matrix RemeshingWhitneyAnnulusPeriod RemeshingWhitneyAnnulusTimeEdge
open RemeshingWhitneyControls (Mat pullback squaredEnergy squaredEnergy_pullback)

set_option autoImplicit false
set_option maxRecDepth 4096

def hiddenState (z : Fin 2 → ℚ) : State 18 9 := ⟨z 0 • fineWave, z 1 • childPulse⟩

def physicalProjection (u : State 18 9) : State 16 8 :=
  ⟨coarsen *ᵥ u.electric, sumFlux *ᵥ u.magnetic⟩

def fineGauss (u : State 18 9) : Fin 9 → ℚ := (fineGradientᵀ * fineMass) *ᵥ u.electric

def loopRead (u : State 18 9) : ℚ := (finePeriod *ᵥ u.electric) 0

/-- Cayley step of the generator with entries `K₀₁ = 1` and `K₁₀ = -360/53`. -/
def hiddenStep (h : ℚ) : Mat 2 2 :=
  (1 / (1 + 90 / 53 * h ^ 2) : ℚ) •
    !![1 - 90 / 53 * h ^ 2, h; -(360 / 53) * h, 1 - 90 / 53 * h ^ 2]

theorem hidden_step_one : hiddenStep 1 = (1 / 143 : ℚ) • !![-37, 53; -360, -37] := by
  decide +kernel

private theorem child_pulse_energy : squaredEnergy fineMagnetic childPulse = 2 := by
  decide +kernel

private theorem fine_wave_energy : squaredEnergy fineMass fineWave = 720 / 53 := by
  rw [squaredEnergy, pulse_load, dotProduct_mulVec, vecMul_transpose, pulse_curl, smul_dotProduct]
  change (360 / 53 : ℚ) * squaredEnergy fineMagnetic childPulse = _
  rw [child_pulse_energy]
  norm_num

private theorem pulse_load_ne_zero : fineCurlᵀ *ᵥ (fineMagnetic *ᵥ childPulse) ≠ 0 := by
  intro zero
  have energy := fine_wave_energy
  rw [squaredEnergy, pulse_load, zero, dotProduct_zero] at energy
  norm_num at energy

private theorem child_pulse_ne_zero : childPulse ≠ 0 := by decide +kernel

private theorem hidden_coordinate_equations {h : ℚ} {z next : Fin 2 → ℚ} :
    VacuumMidpoint h (hiddenState z) (hiddenState next) ↔
      next 0 - z 0 = h * (1 / 2 * (z 1 + next 1)) ∧
      next 1 - z 1 = -h * (1 / 2 * (z 0 + next 0)) * (360 / 53) := by
  simp only [VacuumMidpoint, hiddenState, RemeshingWhitneyAnnulusTimeEdge.midpoint, ← sub_smul,
    ← add_smul, mulVec_smul, pulse_load, pulse_curl, smul_smul, mul_assoc,
    smul_left_inj pulse_load_ne_zero, smul_left_inj child_pulse_ne_zero]

private theorem hidden_step_denominator (h : ℚ) : 1 + 90 / 53 * h ^ 2 ≠ 0 := by
  positivity

/-- The two-coordinate update solves the assembled Ampère and Faraday equations. -/
theorem hidden_midpoint (h : ℚ) (z : Fin 2 → ℚ) :
    VacuumMidpoint h (hiddenState z) (hiddenState (hiddenStep h *ᵥ z)) := by
  rw [hidden_coordinate_equations]
  constructor <;>
    simp [hiddenStep, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    field_simp [hidden_step_denominator h] <;> ring

theorem hidden_midpoint_one (z : Fin 2 → ℚ) :
    VacuumMidpoint 1 (hiddenState z)
      (hiddenState (((1 / 143 : ℚ) • !![-37, 53; -360, -37]) *ᵥ z)) := by
  rw [← hidden_step_one]
  exact hidden_midpoint 1 z

/-- Among hidden endpoints the assembled midpoint equations determine both coordinates. -/
theorem hidden_midpoint_iff {h : ℚ} {z next : Fin 2 → ℚ} :
    VacuumMidpoint h (hiddenState z) (hiddenState next) ↔ next = hiddenStep h *ᵥ z := by
  refine ⟨?_, fun eq => eq ▸ hidden_midpoint h z⟩
  intro step
  let expected := hiddenStep h *ᵥ z
  have actualEq := hidden_coordinate_equations.mp step
  have expectedEq := hidden_coordinate_equations.mp (hidden_midpoint h z)
  change _ ∧ expected 1 - z 1 = _ at expectedEq
  have first : (1 + 90 / 53 * h ^ 2) * (next 0 - expected 0) = 0 := by
    linear_combination actualEq.1 - expectedEq.1 + h / 2 * actualEq.2 - h / 2 * expectedEq.2
  have electric : next 0 = expected 0 :=
    sub_eq_zero.mp ((mul_eq_zero.mp first).resolve_left (hidden_step_denominator h))
  have magnetic : next 1 = expected 1 := by
    have eq := actualEq.2
    rw [electric, ← expectedEq.2] at eq
    exact sub_left_inj.mp eq
  funext i
  fin_cases i
  · exact electric
  · exact magnetic

private theorem fine_gradient_closed : fineCurl * fineGradient = 0 := by decide +kernel

private theorem transpose_test_load {k : ℕ} (test : Mat 18 k) (closed : fineCurl * test = 0) :
    (testᵀ * fineMass) *ᵥ fineWave = 0 := by
  rw [← mulVec_mulVec, pulse_load, mulVec_mulVec, ← transpose_mul, closed, transpose_zero,
    zero_mulVec]

theorem hidden_gauss (z : Fin 2 → ℚ) : fineGauss (hiddenState z) = 0 := by
  simp only [fineGauss, hiddenState, mulVec_smul,
    transpose_test_load fineGradient fine_gradient_closed, smul_zero]

private theorem wave_coarsens_zero : coarsen *ᵥ fineWave = 0 := by decide +kernel

private theorem pulse_sums_zero : sumFlux *ᵥ childPulse = 0 := by decide +kernel

theorem hidden_projection (z : Fin 2 → ℚ) : physicalProjection (hiddenState z) = ⟨0, 0⟩ := by
  simp only [physicalProjection, hiddenState, mulVec_smul, wave_coarsens_zero, pulse_sums_zero,
    smul_zero]

theorem hidden_amplitude (z : Fin 2 → ℚ) : fineAmplitude *ᵥ (hiddenState z).electric = 0 := by
  have pairing := transpose_test_load fineHarmonic harmonic_representatives.2.2.2.2.1
  rw [fine_amplitude_mass_row, smul_mulVec] at pairing
  have waveAmplitude : fineAmplitude *ᵥ fineWave = 0 :=
    (smul_eq_zero.mp pairing).resolve_left (by norm_num [fineHarmonicEnergy])
  simp only [hiddenState, mulVec_smul, waveAmplitude, smul_zero]

def hiddenMetric : Mat 2 2 := diagonal ![720 / 53, 2]

private theorem energy_smul {n : ℕ} (mass : Mat n n) (c : ℚ) (v : Fin n → ℚ) :
    squaredEnergy mass (c • v) = c ^ 2 * squaredEnergy mass v := by
  simp only [squaredEnergy, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- The diagonal form is the restriction of the original assembled energy. -/
theorem hidden_original_energy (z : Fin 2 → ℚ) :
    fineSquaredEnergy (hiddenState z) = squaredEnergy hiddenMetric z := by
  simp only [fineSquaredEnergy, hiddenState, energy_smul, fine_wave_energy, child_pulse_energy]
  simp [squaredEnergy, hiddenMetric, mulVec_diagonal, dotProduct, Fin.sum_univ_two]
  ring

theorem hidden_metric_positive : hiddenMetric.PosDef := by
  apply Matrix.PosDef.diagonal
  decide +kernel

def hiddenLoopRow : Mat 1 2 := !![-9 / 53, 0]

theorem hidden_loop_read (z : Fin 2 → ℚ) : loopRead (hiddenState z) = (hiddenLoopRow *ᵥ z) 0 := by
  have wavePeriod : finePeriod *ᵥ fineWave = ![-9 / 53] := by decide +kernel
  rw [loopRead, hiddenState, mulVec_smul, wavePeriod]
  simp [hiddenLoopRow, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

/-- The current literal loop and the hidden flux recover both reusable coordinates. -/
theorem hidden_loop_and_flux_coordinates (z : Fin 2 → ℚ) :
    (![-(53 / 9) * loopRead (hiddenState z), z 1] : Fin 2 → ℚ) = z := by
  rw [hidden_loop_read]
  funext i
  fin_cases i
  · simp [hiddenLoopRow, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · rfl

def hiddenLoopObservations : Mat 2 2 := of fun i j =>
  if i = 0 then hiddenLoopRow 0 j else (hiddenLoopRow * hiddenStep 1) 0 j

theorem hidden_loop_observations_read (z : Fin 2 → ℚ) :
    hiddenLoopObservations *ᵥ z =
      ![loopRead (hiddenState z), loopRead (hiddenState (hiddenStep 1 *ᵥ z))] := by
  funext i
  fin_cases i
  · simp [hidden_loop_read, hiddenLoopObservations, Matrix.mulVec]
  · change (hiddenLoopObservations *ᵥ z) 1 = loopRead (hiddenState (hiddenStep 1 *ᵥ z))
    rw [hidden_loop_read, mulVec_mulVec]
    simp [hiddenLoopObservations, Matrix.mulVec]

theorem hidden_loop_observation_det : hiddenLoopObservations.det = 81 / 7579 := by
  rw [hiddenLoopObservations, det_fin_two, hidden_step_one]
  decide +kernel

theorem hidden_loop_rows_independent : LinearIndependent ℚ hiddenLoopObservations := by
  apply linearIndependent_rows_of_det_ne_zero
  rw [hidden_loop_observation_det]
  norm_num

theorem hidden_loop_reads_injective : Function.Injective (fun z =>
    ![loopRead (hiddenState z), loopRead (hiddenState (hiddenStep 1 *ᵥ z))]) := by
  have observe : Function.Injective hiddenLoopObservations.mulVec :=
    mulVec_injective_iff_isUnit.mpr (linearIndependent_rows_iff_isUnit.mp hidden_loop_rows_independent)
  intro z z' eq
  apply observe
  rw [hidden_loop_observations_read, hidden_loop_observations_read]
  exact eq

theorem hidden_unit_flux_read :
    loopRead (hiddenState ![0, 1]) = 0 ∧
    loopRead (hiddenState (hiddenStep 1 *ᵥ ![0, 1])) = -9 / 143 := by
  rw [hidden_loop_read, hidden_loop_read, hidden_step_one]
  decide +kernel

/-- Equal physical fields and equal current loop can require different next loop reads. -/
theorem no_loop_update_from_physical_and_current_loop :
    ¬ ∃ update : State 16 8 → ℚ → ℚ,
      ∀ {before after : State 18 9}, fineGauss before = 0 → VacuumMidpoint 1 before after →
        update (physicalProjection before) (loopRead before) = loopRead after := by
  rintro ⟨update, agrees⟩
  have stationary := agrees (hidden_gauss 0) (hidden_midpoint 1 0)
  have pulse := agrees (hidden_gauss ![0, 1]) (hidden_midpoint 1 ![0, 1])
  rw [hidden_projection, hidden_loop_read, hidden_loop_read, mulVec_zero, mulVec_zero,
    Pi.zero_apply] at stationary
  rw [hidden_projection, hidden_unit_flux_read.1, hidden_unit_flux_read.2] at pulse
  have contradiction := stationary.symm.trans pulse
  norm_num at contradiction

def coarseInjection (u : State 16 8) : State 18 9 :=
  ⟨inject *ᵥ u.electric, injectFlux *ᵥ u.magnetic⟩

theorem coarse_projection_left_inverse : Function.LeftInverse physicalProjection coarseInjection := by
  rintro ⟨electric, magnetic⟩
  simp only [physicalProjection, coarseInjection, mulVec_mulVec, coarsen_reproduces,
    magnetic_assembly.2.1, one_mulVec]

/-- The vacuum midpoint equations with independently assembled coarse masses and curl. -/
def CoarseVacuumMidpoint (h : ℚ) (before after : State 16 8) : Prop :=
  coarseMass *ᵥ (after.electric - before.electric) =
    h • (coarseCurlᵀ *ᵥ (coarseMagnetic *ᵥ
      RemeshingWhitneyAnnulusTimeEdge.midpoint before.magnetic after.magnetic)) ∧
  after.magnetic - before.magnetic = -h • (coarseCurl *ᵥ
    RemeshingWhitneyAnnulusTimeEdge.midpoint before.electric after.electric)

private theorem mulVec_midpoint {m n : ℕ} (A : Mat m n) (u v : Fin n → ℚ) :
    A *ᵥ RemeshingWhitneyAnnulusTimeEdge.midpoint u v =
      RemeshingWhitneyAnnulusTimeEdge.midpoint (A *ᵥ u) (A *ᵥ v) := by
  simp only [RemeshingWhitneyAnnulusTimeEdge.midpoint, mulVec_smul, mulVec_add]

theorem projected_midpoint {h : ℚ} {before after : State 18 9}
    (step : VacuumMidpoint h before after) :
    CoarseVacuumMidpoint h (physicalProjection before) (physicalProjection after) := by
  have load : injectᵀ * fineCurlᵀ * fineMagnetic = coarseCurlᵀ * coarseMagnetic * sumFlux := by
    rw [← transpose_mul, electric_incidence.2, transpose_mul, Matrix.mul_assoc,
      ← magnetic_assembly.2.2, ← Matrix.mul_assoc]
  constructor
  · change coarseMass *ᵥ (coarsen *ᵥ after.electric - coarsen *ᵥ before.electric) = _
    calc
      _ = injectᵀ *ᵥ (fineMass *ᵥ (after.electric - before.electric)) := by
        rw [← mulVec_sub, mulVec_mulVec, coarsen_adjoint, ← mulVec_mulVec]
      _ = _ := by
        rw [step.1]
        simp only [physicalProjection, ← mulVec_midpoint, mulVec_smul, mulVec_mulVec,
          ← Matrix.mul_assoc, load]
  · change sumFlux *ᵥ after.magnetic - sumFlux *ᵥ before.magnetic = _
    rw [← mulVec_sub, step.2]
    simp only [physicalProjection, ← mulVec_midpoint, mulVec_smul, mulVec_mulVec, coarsen_curl]

private theorem fine_mass_symmetric : fineMassᵀ = fineMass := by
  rw [fine_mass_entries]
  decide +kernel

private theorem coarse_mass_symmetric : coarseMassᵀ = coarseMass := by
  rw [coarse_mass_entries]
  decide +kernel

private theorem electric_injection_adjoint : fineMass * inject = coarsenᵀ * coarseMass := by
  simpa only [transpose_mul, transpose_transpose, fine_mass_symmetric, coarse_mass_symmetric]
    using (congrArg Matrix.transpose coarsen_adjoint).symm

private theorem magnetic_injection_adjoint : fineMagnetic * injectFlux = sumFluxᵀ * coarseMagnetic := by
  have fineSymm : fineMagneticᵀ = fineMagnetic := Matrix.diagonal_transpose _
  have coarseSymm : coarseMagneticᵀ = coarseMagnetic := Matrix.diagonal_transpose _
  simpa only [transpose_mul, transpose_transpose, fineSymm, coarseSymm]
    using (congrArg Matrix.transpose magnetic_assembly.2.2).symm

theorem injected_midpoint {h : ℚ} {before after : State 16 8}
    (step : CoarseVacuumMidpoint h before after) :
    VacuumMidpoint h (coarseInjection before) (coarseInjection after) := by
  have load : fineCurlᵀ * fineMagnetic * injectFlux = coarsenᵀ * coarseCurlᵀ * coarseMagnetic := by
    rw [Matrix.mul_assoc, magnetic_injection_adjoint, ← Matrix.mul_assoc, ← transpose_mul,
      ← coarsen_curl, transpose_mul]
  constructor
  · change fineMass *ᵥ (inject *ᵥ after.electric - inject *ᵥ before.electric) = _
    calc
      _ = coarsenᵀ *ᵥ (coarseMass *ᵥ (after.electric - before.electric)) := by
        rw [← mulVec_sub, mulVec_mulVec, electric_injection_adjoint, ← mulVec_mulVec]
      _ = _ := by
        rw [step.1]
        simp only [coarseInjection, ← mulVec_midpoint, mulVec_smul, mulVec_mulVec,
          ← Matrix.mul_assoc, load]
  · change injectFlux *ᵥ after.magnetic - injectFlux *ᵥ before.magnetic = _
    rw [← mulVec_sub, step.2]
    simp only [coarseInjection, ← mulVec_midpoint, mulVec_smul, mulVec_mulVec, electric_incidence.2]

private def electricResidual : Mat 18 2 := detail - inject * projected

private theorem electric_split : inject * coarsen + electricResidual * extract = 1 := by
  calc
    _ = inject * agglomerate + detail * extract := by
      simp only [coarsen, electricResidual, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    _ = 1 := detail_coordinates.2.2.2.2

private theorem electric_residual_load : fineMass * electricResidual = extractᵀ * detailMetric := by
  have projects : coarsen * electricResidual = 0 := by
    rw [electricResidual, Matrix.mul_sub, ← Matrix.mul_assoc coarsen inject,
      coarsen_reproduces, Matrix.one_mul, coarsen, Matrix.add_mul,
      detail_coordinates.2.1, Matrix.mul_assoc, detail_coordinates.2.2.2.1, Matrix.mul_one,
      zero_add, sub_self]
  have coordinates : extract * electricResidual = 1 := by
    simp only [electricResidual, Matrix.mul_sub, ← Matrix.mul_assoc extract inject,
      detail_coordinates.2.2.1, Matrix.zero_mul, detail_coordinates.2.2.2.1, sub_zero]
  rw [sub_eq_iff_eq_add'.mp electric_defect_factor, Matrix.add_mul]
  simp only [pullback, Matrix.mul_assoc, projects, coordinates, Matrix.mul_zero, Matrix.mul_one,
    zero_add]

/-- On electric details it suffices to test Gauss against the inserted vertex. -/
private theorem midpoint_gauss_on_details (a : Fin 2 → ℚ) :
    ((fineGradientᵀ * fineMass) *ᵥ (electricResidual *ᵥ a)) 8 = (3 / 2) * a 0 + a 1 := by
  have row : ∀ j : Fin 2,
      (fineGradientᵀ * (extractᵀ * detailMetric)) 8 j = (![3 / 2, 1] : Fin 2 → ℚ) j := by
    decide +kernel
  rw [mulVec_mulVec, Matrix.mul_assoc, electric_residual_load]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, row, cons_val_zero, cons_val_one,
    one_mul]

private theorem electric_from_projection_and_details (e : Fin 18 → ℚ)
    (zero : coarsen *ᵥ e = 0) : e = electricResidual *ᵥ (extract *ᵥ e) := by
  calc
    e = (inject * coarsen + electricResidual * extract) *ᵥ e := by
      rw [electric_split, one_mulVec]
    _ = _ := by rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, zero, mulVec_zero, zero_add]

private theorem hidden_electric_kernel {e : Fin 18 → ℚ}
    (projects : coarsen *ᵥ e = 0) (gauss : (fineGradientᵀ * fineMass) *ᵥ e = 0) :
    e = (-(53 / 144) * (extract *ᵥ e) 0) • fineWave := by
  let a := extract *ᵥ e
  have eDetails : e = electricResidual *ᵥ a := electric_from_projection_and_details e projects
  have waveDetails := electric_from_projection_and_details fineWave wave_coarsens_zero
  have gaussRelation : (3 / 2) * a 0 + a 1 = 0 := by
    have atMidpoint := congrFun gauss 8
    rw [eDetails, midpoint_gauss_on_details] at atMidpoint
    exact atMidpoint
  have waveCoordinates : extract *ᵥ fineWave = ![-144 / 53, 216 / 53] := by decide +kernel
  have coordinates : a = (-(53 / 144) * a 0) • (extract *ᵥ fineWave) := by
    rw [waveCoordinates]
    funext i
    fin_cases i
    · change a 0 = -(53 / 144) * a 0 * (-144 / 53)
      ring
    · change a 1 = -(53 / 144) * a 0 * (216 / 53)
      linarith only [gaussRelation]
  calc
    e = electricResidual *ᵥ a := eDetails
    _ = electricResidual *ᵥ ((-(53 / 144) * a 0) • (extract *ᵥ fineWave)) :=
      congrArg (fun v => electricResidual *ᵥ v) coordinates
    _ = _ := by rw [mulVec_smul, ← waveDetails]

private theorem hidden_magnetic_kernel {b : Fin 9 → ℚ} (projects : sumFlux *ᵥ b = 0) :
    b = ((fluxDifference *ᵥ b) 0 / 2) • childPulse := by
  let column : Mat 9 1 := of fun i _ => childPulse i
  have split : injectFlux * sumFlux + column * ((1 / 2 : ℚ) • fluxDifference) = 1 := by
    decide +kernel
  calc
    b = (injectFlux * sumFlux + column * ((1 / 2 : ℚ) • fluxDifference)) *ᵥ b := by
      rw [split, one_mulVec]
    _ = _ := by
      rw [add_mulVec, ← mulVec_mulVec, projects, mulVec_zero, zero_add, ← mulVec_mulVec,
        smul_mulVec]
      funext i
      simp [column, Matrix.mulVec, dotProduct, Pi.smul_apply]
      ring

theorem hidden_state_injective : Function.Injective hiddenState := by
  intro z z' equal
  have wave_ne_zero : fineWave ≠ 0 := by decide +kernel
  have electric : z 0 = z' 0 := smul_left_injective ℚ wave_ne_zero (congrArg State.electric equal)
  have magnetic : z 1 = z' 1 := smul_left_injective ℚ child_pulse_ne_zero (congrArg State.magnetic equal)
  funext i
  fin_cases i
  · exact electric
  · exact magnetic

/-- The two pulse coordinates exhaust the physical kernel on homogeneous Gauss directions. -/
theorem hidden_kernel_iff (u : State 18 9) :
    fineGauss u = 0 ∧ physicalProjection u = ⟨0, 0⟩ ↔ ∃! z, u = hiddenState z := by
  constructor
  · rintro ⟨gauss, projects⟩
    let a := -(53 / 144 : ℚ) * (extract *ᵥ u.electric) 0
    let b := (fluxDifference *ᵥ u.magnetic) 0 / 2
    have electric := hidden_electric_kernel (congrArg State.electric projects) gauss
    have magnetic := hidden_magnetic_kernel (congrArg State.magnetic projects)
    have eq : u = hiddenState ![a, b] := by
      cases u
      exact congrArg₂ State.mk electric magnetic
    exact ⟨![a, b], eq, fun _ other => hidden_state_injective (other.symm.trans eq)⟩
  · rintro ⟨z, rfl, -⟩
    exact ⟨hidden_gauss z, hidden_projection z⟩

/-- Two states on the same physical and Gauss fiber differ by a unique oscillator state. -/
theorem same_physical_fiber_iff (u v : State 18 9) :
    fineGauss u = fineGauss v ∧ physicalProjection u = physicalProjection v ↔
      ∃! z, (⟨u.electric - v.electric, u.magnetic - v.magnetic⟩ : State 18 9) = hiddenState z := by
  rw [← hidden_kernel_iff]
  simp only [fineGauss, physicalProjection, mulVec_sub, State.mk.injEq, sub_eq_zero]

/-- The stationary minimum on the Gauss fiber through the injected harmonic field. -/
def affineBase : State 18 9 := ⟨seededBefore.electric - fineHarmonic.col 0, 0⟩

-- Integrate the electric field along a spanning tree rooted at vertex zero.
private def affineBasePotential : Fin 9 → ℚ :=
  let e := affineBase.electric
  ![0, e 1 - e 5, e 0 - e 8, e 0, e 1, e 1 + e 13, e 0 + e 11, e 2, e 3]

private theorem affine_base_gradient : fineGradient *ᵥ affineBasePotential = affineBase.electric := by
  funext i
  fin_cases i <;> decide +kernel

private theorem fine_harmonic_gauss : (fineGradientᵀ * fineMass) *ᵥ fineHarmonic.col 0 = 0 := by
  have matrix : fineGradientᵀ * fineMass * fineHarmonic = 0 := by
    simpa only [transpose_mul, transpose_transpose, fine_mass_symmetric, transpose_zero,
      Matrix.mul_assoc] using congrArg Matrix.transpose harmonic_representatives.2.2.2.2.2.2.1
  change (fineGradientᵀ * fineMass * fineHarmonic).col 0 = 0
  rw [matrix]
  rfl

theorem affine_base_gauss : fineGauss affineBase = fineGauss seededBefore := by
  simp only [fineGauss, affineBase, mulVec_sub, fine_harmonic_gauss, sub_zero]

theorem affine_base_stationary (h : ℚ) : VacuumMidpoint h affineBase affineBase := by
  have curl : fineCurl *ᵥ affineBase.electric = 0 := by
    rw [← affine_base_gradient, mulVec_mulVec, fine_gradient_closed, zero_mulVec]
  have magnetic : affineBase.magnetic = 0 := rfl
  simp [VacuumMidpoint, RemeshingWhitneyAnnulusTimeEdge.midpoint, magnetic, mulVec_smul,
    mulVec_add, curl]

theorem affine_base_orthogonal (u : State 18 9) (gauss : fineGauss u = 0) :
    affineBase.electric ⬝ᵥ (fineMass *ᵥ u.electric) = 0 := by
  change (fineGradientᵀ * fineMass) *ᵥ u.electric = 0 at gauss
  rw [← affine_base_gradient, ← vecMul_transpose fineGradient affineBasePotential,
    ← dotProduct_mulVec, mulVec_mulVec, gauss, dotProduct_zero]

theorem affine_base_charge_split (u : State 18 9) (datum : fineGauss u = fineGauss seededBefore) :
    fineSquaredEnergy u = fineSquaredEnergy affineBase +
      fineSquaredEnergy ⟨u.electric - affineBase.electric, u.magnetic⟩ := by
  let direction : State 18 9 := ⟨u.electric - affineBase.electric, u.magnetic⟩
  change fineSquaredEnergy u = fineSquaredEnergy affineBase + fineSquaredEnergy direction
  have gauss : fineGauss direction = 0 := by
    change (fineGradientᵀ * fineMass) *ᵥ (u.electric - affineBase.electric) = 0
    rw [mulVec_sub]
    exact sub_eq_zero.mpr (datum.trans affine_base_gauss.symm)
  have forward := affine_base_orthogonal direction gauss
  have reverse : direction.electric ⬝ᵥ (fineMass *ᵥ affineBase.electric) = 0 := by
    rw [dotProduct_mulVec, ← fine_mass_symmetric, vecMul_transpose, dotProduct_comm, forward]
  have electric : squaredEnergy fineMass u.electric =
      squaredEnergy fineMass affineBase.electric + squaredEnergy fineMass direction.electric := by
    have split : u.electric = affineBase.electric + direction.electric := by
      change _ = _ + (_ - _)
      abel
    nth_rw 1 [split]
    simp only [squaredEnergy, mulVec_add, add_dotProduct, dotProduct_add, forward, reverse,
      zero_add, add_zero]
  have baseMagnetic : squaredEnergy fineMagnetic affineBase.magnetic = 0 := by
    change squaredEnergy fineMagnetic 0 = 0
    simp [squaredEnergy]
  simp only [fineSquaredEnergy, electric, baseMagnetic, add_zero, add_assoc]
  rfl

theorem affine_base_minimum (u : State 18 9) (datum : fineGauss u = fineGauss seededBefore) :
    fineSquaredEnergy affineBase ≤ fineSquaredEnergy u := by
  rw [affine_base_charge_split u datum]
  exact le_add_of_nonneg_right (RemeshingWhitneyAnnulusUniqueness.fine_energy_nonnegative _)

theorem affine_base_energy :
    fineSquaredEnergy affineBase = 292639746874249728 / 2295437011195324542713 := by
  let stationary : State 18 9 := ⟨seededBefore.electric, 0⟩
  have charge := affine_base_charge_split stationary (by rfl)
  have inputEnergy : squaredEnergy fineMass stationary.electric = coarseHarmonicEnergy := by
    change squaredEnergy fineMass (inject *ᵥ coarseHarmonic.col 0) = _
    rw [← squaredEnergy_pullback, injection_isometry]
    exact harmonic_representatives.2.2.2.1
  have difference : stationary.electric - affineBase.electric = fineHarmonic.col 0 := by
    change seededBefore.electric - (seededBefore.electric - fineHarmonic.col 0) = _
    abel
  have zeroMagnetic : squaredEnergy fineMagnetic stationary.magnetic = 0 := by
    change squaredEnergy fineMagnetic 0 = 0
    simp [squaredEnergy]
  have stationaryEnergy : fineSquaredEnergy stationary = coarseHarmonicEnergy := by
    rw [fineSquaredEnergy, inputEnergy, zeroMagnetic, add_zero]
  have differenceEnergy : fineSquaredEnergy ⟨stationary.electric - affineBase.electric,
      stationary.magnetic⟩ = fineHarmonicEnergy := by
    change squaredEnergy fineMass (stationary.electric - affineBase.electric) +
      squaredEnergy fineMagnetic stationary.magnetic = fineHarmonicEnergy
    rw [difference, harmonic_representatives.2.2.2.2.2.2.2, zeroMagnetic, add_zero]
  rw [stationaryEnergy, differenceEnergy] at charge
  norm_num [coarseHarmonicEnergy, fineHarmonicEnergy] at charge ⊢
  linarith only [charge]

theorem seeded_gauss_ne_zero : fineGauss seededBefore ≠ 0 := by
  intro zero
  have pairing := affine_base_orthogonal affineBase (affine_base_gauss.trans zero)
  have contradiction := affine_base_energy
  have magnetic : affineBase.magnetic = 0 := rfl
  simp only [fineSquaredEnergy, squaredEnergy, pairing, magnetic, mulVec_zero, dotProduct_zero,
    add_zero] at contradiction
  norm_num at contradiction

end Max.RemeshingWhitneyAnnulusMemory

/-- info: 'Max.RemeshingWhitneyAnnulusMemory.hidden_midpoint_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusMemory.hidden_midpoint_iff

/-- info: 'Max.RemeshingWhitneyAnnulusMemory.hidden_midpoint_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusMemory.hidden_midpoint_one

/-- info: 'Max.RemeshingWhitneyAnnulusMemory.hidden_gauss' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusMemory.hidden_gauss

/-- info: 'Max.RemeshingWhitneyAnnulusMemory.hidden_projection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusMemory.hidden_projection

/-- info: 'Max.RemeshingWhitneyAnnulusMemory.hidden_amplitude' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusMemory.hidden_amplitude

/-- info: 'Max.RemeshingWhitneyAnnulusMemory.hidden_original_energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusMemory.hidden_original_energy

/-- info: 'Max.RemeshingWhitneyAnnulusMemory.hidden_metric_positive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusMemory.hidden_metric_positive

/-- info: 'Max.RemeshingWhitneyAnnulusMemory.hidden_loop_observation_det' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusMemory.hidden_loop_observation_det

/-- info: 'Max.RemeshingWhitneyAnnulusMemory.hidden_loop_reads_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusMemory.hidden_loop_reads_injective

/-- info: 'Max.RemeshingWhitneyAnnulusMemory.hidden_loop_and_flux_coordinates' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusMemory.hidden_loop_and_flux_coordinates

/-- info: 'Max.RemeshingWhitneyAnnulusMemory.no_loop_update_from_physical_and_current_loop' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusMemory.no_loop_update_from_physical_and_current_loop

/-- info: 'Max.RemeshingWhitneyAnnulusMemory.projected_midpoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusMemory.projected_midpoint

/-- info: 'Max.RemeshingWhitneyAnnulusMemory.injected_midpoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusMemory.injected_midpoint

/-- info: 'Max.RemeshingWhitneyAnnulusMemory.hidden_kernel_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusMemory.hidden_kernel_iff

/-- info: 'Max.RemeshingWhitneyAnnulusMemory.same_physical_fiber_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusMemory.same_physical_fiber_iff

/-- info: 'Max.RemeshingWhitneyAnnulusMemory.affine_base_stationary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusMemory.affine_base_stationary

/-- info: 'Max.RemeshingWhitneyAnnulusMemory.affine_base_charge_split' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusMemory.affine_base_charge_split

/-- info: 'Max.RemeshingWhitneyAnnulusMemory.affine_base_minimum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusMemory.affine_base_minimum

/-- info: 'Max.RemeshingWhitneyAnnulusMemory.affine_base_energy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusMemory.affine_base_energy

/-- info: 'Max.RemeshingWhitneyAnnulusMemory.seeded_gauss_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyAnnulusMemory.seeded_gauss_ne_zero
