import Max.Remeshing.RemeshingAnnulusJointObservation

/-!
# Original-field coordinates for the registered annulus

The physical projection and the inserted vertex's Gauss datum determine a
stationary electric detail. The remaining two coordinates are the first
child's excess curl and half the signed difference of the child fluxes.
-/

namespace Max.RemeshingAnnulusObservationCoordinates

open Matrix RemeshingWhitneyAnnulusPeriod RemeshingWhitneyAnnulusTimeEdge
open RemeshingWhitneyAnnulusMemory
open RemeshingWhitneyControls (Mat pullback squaredEnergy)
open RemeshingAnnulusJointObservation (Pair Mass read energy)

set_option autoImplicit false
set_option maxRecDepth 4096

def unitWave : Fin 18 → ℚ := (53 / 360 : ℚ) • fineWave

def midpointTest : Fin 18 → ℚ := fineGradient.col 8

def stationaryDirection : Fin 18 → ℚ := midpointTest - inject *ᵥ (coarsen *ᵥ midpointTest)

def mass : Mass := ⟨53 / 180, 2, by norm_num, by norm_num⟩

def currentRow : Pair := ![-1 / 40, 0]

/-- The second read in unit-child-curl coordinates, at the declared duration. -/
def futureRow (h : ℚ) : Pair :=
  let frequencySquared := mass.magnetic / mass.electric
  let stiffness := frequencySquared * (h / 2) ^ 2
  ![-(1 / 40) * (1 - stiffness) / (1 + stiffness),
    -(1 / 40) * h * frequencySquared / (1 + stiffness)]

private def toMemory (x : Pair) : Pair := ![(53 / 360) * x 0, x 1]
private def fromMemory (z : Pair) : Pair := ![(360 / 53) * z 0, z 1]

def advance (h : ℚ) (x : Pair) : Pair := fromMemory (hiddenStep h *ᵥ toMemory x)

def stationary (η : ℚ) : State 18 9 := ⟨η • stationaryDirection, 0⟩

def oscillator (x : Pair) : State 18 9 := hiddenState (toMemory x)

private def plus (a b : State 18 9) : State 18 9 :=
  ⟨a.electric + b.electric, a.magnetic + b.magnetic⟩

private def known (p : State 16 8) (η : ℚ) : State 18 9 :=
  plus (coarseInjection p) (stationary η)

def field (p : State 16 8) (η : ℚ) (x : Pair) : State 18 9 := plus (known p η) (oscillator x)

def amplitude (p : State 16 8) (datum : ℚ) : ℚ :=
  (datum - fineGauss (coarseInjection p) 8) / (5 / 2)

def coordinates (u : State 18 9) : Pair :=
  ![(fineCurl *ᵥ u.electric) 0 - (coarseCurl *ᵥ (physicalProjection u).electric) 0 / 2,
    ((fluxDifference *ᵥ u.magnetic) 0) / 2]

def coarseLoop (p : State 16 8) : ℚ := (period *ᵥ p.electric) 0

private theorem oscillator_electric (x : Pair) : (oscillator x).electric = x 0 • unitWave := by
  simp only [oscillator, hiddenState, toMemory, cons_val_zero, unitWave, smul_smul]
  rw [mul_comm]

private theorem oscillator_magnetic (x : Pair) : (oscillator x).magnetic = x 1 • childPulse := rfl

theorem unit_wave_curl : fineCurl *ᵥ unitWave = childPulse := by
  rw [unitWave, mulVec_smul, pulse_curl, smul_smul]
  norm_num

/-- The unit-curl witness satisfies the original mass-load check edge by
    edge. Both weights are the quadratic energies of the actual fields. -/
theorem unit_wave_checks :
    fineCurl *ᵥ unitWave = childPulse ∧
    squaredEnergy fineMass unitWave = mass.electric ∧
    squaredEnergy fineMagnetic childPulse = mass.magnetic ∧
    mass.magnetic • (fineMass *ᵥ unitWave) =
      mass.electric • (fineCurlᵀ *ᵥ (fineMagnetic *ᵥ childPulse)) := by
  have load : fineMass *ᵥ unitWave =
      (53 / 360 : ℚ) • (fineCurlᵀ *ᵥ (fineMagnetic *ᵥ childPulse)) := by
    rw [unitWave, mulVec_smul, pulse_load]
  have flux : squaredEnergy fineMagnetic childPulse = 2 := by decide +kernel
  refine ⟨unit_wave_curl, ?_, flux, ?_⟩
  · change unitWave ⬝ᵥ (fineMass *ᵥ unitWave) = 53 / 180
    rw [load, dotProduct_smul, smul_eq_mul, dotProduct_mulVec, vecMul_transpose, unit_wave_curl]
    change (53 / 360 : ℚ) * squaredEnergy fineMagnetic childPulse = _
    rw [flux]
    norm_num
  · rw [load, smul_smul]
    norm_num [mass]

theorem oscillator_harmonic (x : Pair) : fineAmplitude *ᵥ (oscillator x).electric = 0 :=
  hidden_amplitude (toMemory x)

private theorem test_closed : fineCurl *ᵥ midpointTest = 0 := by
  change (fineCurl * midpointGradient).col 0 = 0
  rw [midpoint_period.2.1]
  rfl

theorem stationary_closed : fineCurl *ᵥ stationaryDirection = 0 := by
  rw [stationaryDirection, mulVec_sub, test_closed, mulVec_mulVec _ fineCurl inject,
    electric_incidence.2, ← mulVec_mulVec, mulVec_mulVec _ coarseCurl coarsen, coarsen_curl,
    ← mulVec_mulVec, test_closed]
  simp

private theorem stationary_projection : coarsen *ᵥ stationaryDirection = 0 := by
  rw [stationaryDirection, mulVec_sub, mulVec_mulVec _ coarsen inject, coarsen_reproduces, one_mulVec,
    sub_self]

private theorem test_details : extract *ᵥ midpointTest = ![1, 1] := by decide +kernel

theorem midpoint_projected_columns : coarsen *ᵥ midpointTest = projected.col 0 + projected.col 1 := by
  have old : agglomerate *ᵥ midpointTest = 0 := by
    change (agglomerate * midpointGradient).col 0 = 0
    rw [midpoint_period.1]
    rfl
  rw [coarsen, add_mulVec, old, zero_add, ← mulVec_mulVec, test_details]
  funext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem stationary_details : extract *ᵥ stationaryDirection = ![1, 1] := by
  rw [stationaryDirection, mulVec_sub, mulVec_mulVec _ extract inject, detail_coordinates.2.2.1,
    zero_mulVec, sub_zero, test_details]

private theorem wave_details : extract *ᵥ unitWave = ![-2 / 5, 3 / 5] := by decide +kernel

private theorem wave_projection : coarsen *ᵥ unitWave = 0 := by
  have projects := congrArg State.electric (hidden_projection ![1, 0])
  change coarsen *ᵥ ((1 : ℚ) • fineWave) = 0 at projects
  rw [one_smul] at projects
  rw [unitWave, mulVec_smul, projects, smul_zero]

private theorem pulse_projection : sumFlux *ᵥ childPulse = 0 := by decide +kernel

theorem field_projection (p : State 16 8) (η : ℚ) (x : Pair) :
    physicalProjection (field p η x) = p := by
  cases p with
  | mk e b =>
    simp only [field, plus, known, stationary, coarseInjection, physicalProjection,
      oscillator_electric, oscillator_magnetic, mulVec_add, mulVec_smul, mulVec_mulVec,
      coarsen_reproduces, magnetic_assembly.2.1, one_mulVec, stationary_projection,
      wave_projection, pulse_projection, smul_zero, add_zero]

private theorem pairing_pullback {k n : ℕ} (A : Mat k n) (D : Mat k k) (x y : Fin n → ℚ) :
    x ⬝ᵥ (pullback A D *ᵥ y) = (A *ᵥ x) ⬝ᵥ (D *ᵥ (A *ᵥ y)) := by
  simp only [pullback, ← mulVec_mulVec]
  rw [dotProduct_mulVec, vecMul_transpose]

private theorem pairing_split {k l n : ℕ} {H : Mat n n} {P : Mat k n} {D : Mat k k}
    {E : Mat l n} {Q : Mat l l} (split : H - pullback P D = pullback E Q) (x y : Fin n → ℚ) :
    x ⬝ᵥ (H *ᵥ y) = (P *ᵥ x) ⬝ᵥ (D *ᵥ (P *ᵥ y)) + (E *ᵥ x) ⬝ᵥ (Q *ᵥ (E *ᵥ y)) := by
  rw [sub_eq_iff_eq_add'.mp split, add_mulVec, dotProduct_add, pairing_pullback, pairing_pullback]

private theorem midpoint_pairing (u : State 18 9) :
    fineGauss u 8 = midpointTest ⬝ᵥ (fineMass *ᵥ u.electric) := by
  rw [fineGauss, ← mulVec_mulVec]
  rfl

theorem injected_midpoint_pairing (p : State 16 8) :
    fineGauss (coarseInjection p) 8 =
      (coarsen *ᵥ midpointTest) ⬝ᵥ (coarseMass *ᵥ p.electric) := by
  rw [midpoint_pairing, pairing_split electric_defect_factor]
  simp only [coarseInjection, mulVec_mulVec, coarsen_reproduces, detail_coordinates.2.2.1,
    one_mulVec, zero_mulVec, mulVec_zero, dotProduct_zero, add_zero]

theorem stationary_gauss : midpointTest ⬝ᵥ (fineMass *ᵥ stationaryDirection) = 5 / 2 := by
  rw [pairing_split electric_defect_factor, stationary_projection, mulVec_zero, dotProduct_zero,
    zero_add, test_details, stationary_details]
  decide +kernel

theorem midpoint_energy_defect :
    squaredEnergy fineMass midpointTest - squaredEnergy coarseMass (coarsen *ᵥ midpointTest) =
      5 / 2 := by
  have detail : (![1, 1] : Pair) ⬝ᵥ (detailMetric *ᵥ ![1, 1]) = 5 / 2 := by decide +kernel
  unfold squaredEnergy
  rw [pairing_split electric_defect_factor, test_details, detail]
  ring

theorem field_gauss (p : State 16 8) (η : ℚ) (x : Pair) :
    fineGauss (field p η x) 8 = fineGauss (coarseInjection p) 8 + (5 / 2) * η := by
  have hidden := congrFun (hidden_gauss (toMemory x)) 8
  change fineGauss (oscillator x) 8 = 0 at hidden
  rw [midpoint_pairing] at hidden
  simp only [midpoint_pairing, field, known, plus, stationary, mulVec_add, mulVec_smul,
    dotProduct_add, dotProduct_smul, smul_eq_mul, stationary_gauss, hidden, add_zero]
  ring

def finePairing (a b : State 18 9) : ℚ :=
  a.electric ⬝ᵥ (fineMass *ᵥ b.electric) + a.magnetic ⬝ᵥ (fineMagnetic *ᵥ b.magnetic)

def coarsePairing (p q : State 16 8) : ℚ :=
  p.electric ⬝ᵥ (coarseMass *ᵥ q.electric) + p.magnetic ⬝ᵥ (coarseMagnetic *ᵥ q.magnetic)

private theorem field_details (p : State 16 8) (η : ℚ) (x : Pair) :
    extract *ᵥ (field p η x).electric = η • ![1, 1] + x 0 • ![-2 / 5, 3 / 5] := by
  simp only [field, known, plus, stationary, coarseInjection, oscillator_electric, mulVec_add,
    mulVec_smul, mulVec_mulVec, detail_coordinates.2.2.1, zero_mulVec, zero_add,
    stationary_details, wave_details]

private theorem flux_injected : fluxDifference * injectFlux = 0 := by decide +kernel
private theorem flux_pulse : fluxDifference *ᵥ childPulse = ![2] := by decide +kernel

private theorem field_flux (p : State 16 8) (η : ℚ) (x : Pair) :
    fluxDifference *ᵥ (field p η x).magnetic = x 1 • ![2] := by
  simp only [field, known, plus, stationary, coarseInjection, oscillator_magnetic, mulVec_add,
    mulVec_smul, mulVec_mulVec, flux_injected, zero_mulVec, flux_pulse, add_zero, zero_add]

/-- In the original electric and magnetic pairings all three parts are mutually orthogonal. -/
theorem field_pairing (p q : State 16 8) (η θ : ℚ) (x y : Pair) :
    finePairing (field p η x) (field q θ y) = coarsePairing p q + (5 / 2) * η * θ +
      mass.electric * x 0 * y 0 + mass.magnetic * x 1 * y 1 := by
  rw [finePairing, pairing_split electric_defect_factor, pairing_split magnetic_defect_factor]
  have e (p : State 16 8) (η : ℚ) (x : Pair) := congrArg State.electric (field_projection p η x)
  have b (p : State 16 8) (η : ℚ) (x : Pair) := congrArg State.magnetic (field_projection p η x)
  change ∀ p η x, coarsen *ᵥ (field p η x).electric = p.electric at e
  change ∀ p η x, sumFlux *ᵥ (field p η x).magnetic = p.magnetic at b
  simp only [e, b, field_details, field_flux]
  simp [coarsePairing, mass, detailMetric, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem field_energy (p : State 16 8) (η : ℚ) (x : Pair) :
    fineSquaredEnergy (field p η x) = coarseSquaredEnergy p + (5 / 2) * η ^ 2 + energy mass x := by
  change finePairing (field p η x) (field p η x) = _
  rw [field_pairing]
  change _ = coarsePairing p p + _ + _
  unfold energy
  ring

private theorem injected_loop : finePeriod * inject = period := by
  rw [period_nested, Matrix.mul_assoc, detail_coordinates.1, Matrix.mul_one]

theorem stationary_loop : (finePeriod *ᵥ stationaryDirection) 0 = 3 / 8 := by
  have zero : (finePeriod *ᵥ midpointTest) 0 = 0 := by
    change (finePeriod * midpointGradient) 0 0 = 0
    rw [period_nested, Matrix.mul_assoc, midpoint_period.1, Matrix.mul_zero]
    rfl
  have coarse : (period *ᵥ (coarsen *ᵥ midpointTest)) 0 = -(3 / 8) := by
    change (period * (coarsen * midpointGradient)) 0 0 = _
    rw [midpoint_period.2.2]
    norm_num
  rw [stationaryDirection, mulVec_sub, mulVec_mulVec _ finePeriod inject, injected_loop, Pi.sub_apply,
    zero, coarse]
  ring

theorem field_loop (p : State 16 8) (η : ℚ) (x : Pair) :
    loopRead (field p η x) = coarseLoop p + (3 / 8) * η + read currentRow x := by
  have wave : loopRead (oscillator x) = read currentRow x := by
    rw [oscillator, hidden_loop_read]
    simp [toMemory, hiddenLoopRow, currentRow, RemeshingAnnulusJointObservation.read,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  change (finePeriod *ᵥ (oscillator x).electric) 0 = _ at wave
  simp only [loopRead, field, plus, known, coarseInjection, stationary, coarseLoop, mulVec_add,
    mulVec_smul, mulVec_mulVec _ finePeriod inject, injected_loop, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, stationary_loop, wave]
  ring

private theorem first_injected_flux (b : Fin 8 → ℚ) : (injectFlux *ᵥ b) 0 = b 0 / 2 := by
  have row : injectFlux 0 = fun j => if j = 0 then 1 / 2 else 0 := by decide +kernel
  simp [Matrix.mulVec, dotProduct, row, ite_mul]
  ring

private theorem field_curl (p : State 16 8) (η : ℚ) (x : Pair) :
    (fineCurl *ᵥ (field p η x).electric) 0 = (coarseCurl *ᵥ p.electric) 0 / 2 + x 0 := by
  simp only [field, known, plus, coarseInjection, stationary, oscillator_electric, mulVec_add,
    mulVec_smul, stationary_closed, smul_zero, add_zero, unit_wave_curl,
    mulVec_mulVec _ fineCurl inject, electric_incidence.2, ← mulVec_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, first_injected_flux]
  change _ + x 0 * 1 = _
  ring

theorem field_coordinates (p : State 16 8) (η : ℚ) (x : Pair) :
    coordinates (field p η x) = x := by
  rw [coordinates, field_projection, field_curl, field_flux]
  funext i
  fin_cases i <;> simp

private theorem projected_gauss (u : State 18 9) :
    nodalInjectionᵀ *ᵥ fineGauss u =
      (coarseGradientᵀ * coarseMass) *ᵥ (physicalProjection u).electric := by
  simp only [fineGauss, physicalProjection, mulVec_mulVec]
  rw [← Matrix.mul_assoc, ← transpose_mul, ← injected_nodal_tests, transpose_mul,
    Matrix.mul_assoc, ← coarsen_adjoint, Matrix.mul_assoc]

/-- The midpoint and projected nodal tests determine the complete fine Gauss datum. -/
theorem gauss_determined {u v : State 18 9} (projects : physicalProjection u = physicalProjection v)
    (midpoint : fineGauss u 8 = fineGauss v 8) : fineGauss u = fineGauss v := by
  let d := fineGauss u - fineGauss v
  let trim : Mat 9 9 := diagonal (fun i => if i = 8 then 0 else 1)
  have last : d 8 = 0 := sub_eq_zero.mpr midpoint
  have trimmed : trim *ᵥ d = d := by
    funext i
    by_cases h : i = 8 <;> simp [trim, mulVec_diagonal, h, last]
  have nested : nodalInjectionᵀ * trim = trim := by decide +kernel
  have tests : nodalInjectionᵀ *ᵥ d = 0 := by
    rw [show d = fineGauss u - fineGauss v from rfl, mulVec_sub, projected_gauss,
      projected_gauss, projects, sub_self]
  apply sub_eq_zero.mp
  change d = 0
  calc
    d = trim *ᵥ d := trimmed.symm
    _ = (nodalInjectionᵀ * trim) *ᵥ d := by rw [nested]
    _ = 0 := by rw [← mulVec_mulVec, trimmed, tests]

private theorem field_zero (p : State 16 8) (η : ℚ) : field p η 0 = known p η := by
  simp [field, plus, known, oscillator, toMemory, hiddenState]

private theorem from_to (x : Pair) : fromMemory (toMemory x) = x := by
  funext i
  fin_cases i <;> simp [fromMemory, toMemory]
  ring

private theorem to_from (z : Pair) : toMemory (fromMemory z) = z := by
  funext i
  fin_cases i <;> simp [fromMemory, toMemory]
  ring

/-- Every fine input is recovered from the registered coarse projection, the
    actual midpoint Gauss datum and the two signed child coordinates. -/
theorem decompose (u : State 18 9) :
    field (physicalProjection u) (amplitude (physicalProjection u) (fineGauss u 8))
      (coordinates u) = u := by
  let p := physicalProjection u
  let η := amplitude p (fineGauss u 8)
  let base := field p η 0
  have projects : physicalProjection u = physicalProjection base := (field_projection p η 0).symm
  have same : fineGauss u 8 = fineGauss base 8 := by
    rw [show base = field p η 0 from rfl, field_gauss]
    dsimp only [η, amplitude]
    ring
  obtain ⟨z, residual, _⟩ :=
    (same_physical_fiber_iff u base).mp ⟨gauss_determined projects same, projects⟩
  have baseEq : base = known p η := field_zero p η
  have repr : u = field p η (fromMemory z) := by
    have e := congrArg State.electric residual
    have b := congrArg State.magnetic residual
    change u.electric - base.electric = (hiddenState z).electric at e
    change u.magnetic - base.magnetic = (hiddenState z).magnetic at b
    rw [baseEq] at e b
    unfold field oscillator
    rw [to_from]
    exact congrArg₂ State.mk (sub_eq_iff_eq_add'.mp e) (sub_eq_iff_eq_add'.mp b)
  have recovered : coordinates u = fromMemory z := by rw [repr, field_coordinates]
  exact (congrArg (field p η) recovered).trans repr.symm

/-- The declared normalized oscillator reproduces both signs of the assembled update. -/
theorem oscillator_midpoint_iff (h : ℚ) (x y : Pair) :
    VacuumMidpoint h (oscillator x) (oscillator y) ↔ y = advance h x := by
  rw [oscillator, oscillator, hidden_midpoint_iff]
  exact ⟨fun eq => (from_to y).symm.trans (congrArg fromMemory eq),
    fun eq => by rw [eq, advance, to_from]⟩

private theorem stationary_midpoint (h η : ℚ) :
    VacuumMidpoint h (stationary η) (stationary η) := by
  simp [VacuumMidpoint, stationary, RemeshingWhitneyAnnulusTimeEdge.midpoint, mulVec_smul,
    mulVec_add, stationary_closed]

private theorem plus_midpoint_iff {h : ℚ} {a b : State 18 9} (step : VacuumMidpoint h a b)
    (x y : State 18 9) :
    VacuumMidpoint h (plus a x) (plus b y) ↔ VacuumMidpoint h x y := by
  have diff {n : ℕ} (a b x y : Fin n → ℚ) : b + y - (a + x) = (b - a) + (y - x) := by abel
  have mid {n : ℕ} (a x b y : Fin n → ℚ) :
      midpoint (a + x) (b + y) = midpoint a b + midpoint x y := by
    unfold RemeshingWhitneyAnnulusTimeEdge.midpoint
    rw [show a + x + (b + y) = a + b + (x + y) by abel, smul_add]
  simp only [VacuumMidpoint, plus, diff, mid, mulVec_add, smul_add, step.1, step.2, add_right_inj]

/-- Fixing any independently admitted coarse midpoint and the stationary
    direction leaves exactly the two-coordinate Cayley equation. -/
theorem field_midpoint_iff {h : ℚ} {p q : State 16 8} (coarse : CoarseVacuumMidpoint h p q)
    (η : ℚ) (x y : Pair) :
    VacuumMidpoint h (field p η x) (field q η y) ↔ y = advance h x := by
  have base : VacuumMidpoint h (known p η) (known q η) :=
    (plus_midpoint_iff (injected_midpoint coarse) _ _).mpr (stationary_midpoint h η)
  exact (plus_midpoint_iff base _ _).trans (oscillator_midpoint_iff h x y)

/-- The coarse and stationary energy is the actual minimum at fixed observed
    coarse field and midpoint Gauss datum. -/
theorem base_charge_isLeast (p : State 16 8) (m : ℚ) :
    IsLeast {e : ℚ | ∃ u, physicalProjection u = p ∧ fineGauss u 8 = m ∧ fineSquaredEnergy u = e}
      (coarseSquaredEnergy p + (5 / 2) * amplitude p m ^ 2) := by
  refine ⟨⟨field p (amplitude p m) 0, field_projection _ _ _, ?_, ?_⟩, ?_⟩
  · rw [field_gauss, amplitude]
    ring
  · rw [field_energy]
    simp [energy]
  · rintro _ ⟨u, project, datum, rfl⟩
    have eq := (congrArg fineSquaredEnergy (decompose u).symm).trans (field_energy _ _ _)
    rw [project, datum] at eq
    rw [eq]
    exact le_add_of_nonneg_right (RemeshingAnnulusJointObservation.energy_nonneg _ _)

theorem future_read (h : ℚ) (x : Pair) :
    read currentRow (advance h x) = read (futureRow h) x := by
  simp [RemeshingAnnulusJointObservation.read, currentRow, futureRow, advance, fromMemory,
    toMemory, mass, hiddenStep, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- At every positive duration the two declared reads determine the full
    hidden field, whose original energy is therefore the two-read charge. -/
theorem two_reads_injective {h : ℚ} (duration : 0 < h) :
    Function.Injective (fun x : Pair => (read currentRow x, read (futureRow h) x)) := by
  have frequency : 0 < mass.magnetic / mass.electric := div_pos mass.magnetic_pos mass.electric_pos
  have flux : futureRow h 1 ≠ 0 := by
    change -(1 / 40 : ℚ) * h * (mass.magnetic / mass.electric) /
      (1 + mass.magnetic / mass.electric * (h / 2) ^ 2) ≠ 0
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) duration.ne') frequency.ne')
      (by positivity)
  intro x y equal
  have electric := congrArg Prod.fst equal
  change read currentRow x = read currentRow y at electric
  simp [RemeshingAnnulusJointObservation.read, currentRow] at electric
  have future := congrArg Prod.snd equal
  change read (futureRow h) x = read (futureRow h) y at future
  simp only [RemeshingAnnulusJointObservation.read, electric, add_right_inj] at future
  funext i
  fin_cases i
  · exact electric
  · exact mul_left_cancel₀ flux future

open RemeshingAnnulusJointObservation in
/-- The unit-curl normalization gives the same three residual Grams as the
    assembled pulse normalization, including the signs of all cross terms. -/
theorem unit_duration_grams :
    gram mass currentRow (futureRow 1) = gram Controls.mass Controls.current Controls.future ∧
    residualGram mass currentRow (futureRow 1) currentRow =
      residualGram Controls.mass Controls.current Controls.future Controls.current ∧
    residualGram mass currentRow (futureRow 1) (combination currentRow (futureRow 1) 1 (-1)) =
      residualGram Controls.mass Controls.current Controls.future Controls.difference := by decide +kernel

private theorem gauss_step {h : ℚ} {a b : State 18 9} (step : VacuumMidpoint h a b) :
    fineGauss b 8 = fineGauss a 8 :=
  congrFun (vacuum_midpoint_closed_pairing midpointGradient midpoint_period.2.1 step) 0

theorem amplitude_step {h : ℚ} {p q : State 16 8} (step : CoarseVacuumMidpoint h p q)
    (datum : ℚ) : amplitude q datum = amplitude p datum := by
  rw [amplitude, amplitude, gauss_step (injected_midpoint step)]

/-- The coordinate budget and both literal signed reads refer to the same
    original fine trajectory, even with a nonzero Gauss datum or coarse field. -/
theorem history {h : ℚ} {before after : State 18 9} (step : VacuumMidpoint h before after) :
    let p := physicalProjection before
    let q := physicalProjection after
    let η := amplitude p (fineGauss before 8)
    let x := coordinates before
    CoarseVacuumMidpoint h p q ∧ after = field q η (advance h x) ∧
      fineSquaredEnergy before = coarseSquaredEnergy p + (5 / 2) * η ^ 2 + energy mass x ∧
      loopRead before = coarseLoop p + (3 / 8) * η + read currentRow x ∧
      loopRead after = coarseLoop q + (3 / 8) * η + read (futureRow h) x := by
  let p := physicalProjection before
  let q := physicalProjection after
  let η := amplitude p (fineGauss before 8)
  let x := coordinates before
  have coarse : CoarseVacuumMidpoint h p q := projected_midpoint step
  have start : field p η x = before := decompose before
  have finish : field q η (coordinates after) = after := by
    have eq := decompose after
    change field q (amplitude q (fineGauss after 8)) (coordinates after) = after at eq
    rwa [gauss_step step, amplitude_step coarse] at eq
  have evolves : coordinates after = advance h x := (field_midpoint_iff coarse η x _).mp
    (by rwa [start, finish])
  have arrival : after = field q η (advance h x) := by rw [← evolves, finish]
  exact ⟨coarse, arrival, (congrArg fineSquaredEnergy start.symm).trans (field_energy p η x),
    (congrArg loopRead start.symm).trans (field_loop p η x),
    (congrArg loopRead arrival).trans (by rw [field_loop, future_read])⟩

end Max.RemeshingAnnulusObservationCoordinates

/-- info: 'Max.RemeshingAnnulusObservationCoordinates.decompose' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingAnnulusObservationCoordinates.decompose

/-- info: 'Max.RemeshingAnnulusObservationCoordinates.field_pairing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingAnnulusObservationCoordinates.field_pairing

/-- info: 'Max.RemeshingAnnulusObservationCoordinates.base_charge_isLeast' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingAnnulusObservationCoordinates.base_charge_isLeast

/-- info: 'Max.RemeshingAnnulusObservationCoordinates.history' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingAnnulusObservationCoordinates.history
