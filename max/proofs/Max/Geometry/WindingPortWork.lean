import Max.BackwardEuler.PeriodLiftCertificate
import Mathlib.Data.Matrix.Reflection
import Mathlib.Tactic.Ring

/-! Signed work for a single normalized winding in finite rational coordinates. -/

namespace Max.WindingPortWork

open Matrix Max.PeriodLift

set_option autoImplicit false

section Work

variable {m n : Type*} [Fintype m]

/-- Add the observed period defect along the lift. A unit winding period
of the lift makes the resulting period equal to the observation. -/
def corrected (baseline : Matrix m n ℚ) (lift winding : m → ℚ) (observation : n → ℚ) :
    Matrix m n ℚ :=
  baseline + vecMulVec lift (observation - baselineᵀ *ᵥ winding)

/-- The part of the current paired with the baseline after subtracting
its signed winding component. -/
def fieldCurrent (lift winding current : m → ℚ) : m → ℚ :=
  current - (lift ⬝ᵥ current) • winding

theorem corrected_adjoint (baseline : Matrix m n ℚ) (lift winding current : m → ℚ)
    (observation : n → ℚ) :
    (corrected baseline lift winding observation)ᵀ *ᵥ current =
      baselineᵀ *ᵥ fieldCurrent lift winding current + (lift ⬝ᵥ current) • observation := by
  rw [mulVec_transpose, corrected, vecMul_add, vecMul_vecMulVec, ← mulVec_transpose,
    fieldCurrent, mulVec_sub, mulVec_smul, smul_sub, dotProduct_comm current lift]
  abel

variable [Fintype n]

theorem corrected_work (baseline : Matrix m n ℚ) (lift winding current : m → ℚ)
    (observation field : n → ℚ) :
    current ⬝ᵥ (corrected baseline lift winding observation *ᵥ field) =
      fieldCurrent lift winding current ⬝ᵥ (baseline *ᵥ field) +
        (lift ⬝ᵥ current) * (observation ⬝ᵥ field) := by
  rw [transpose_work, corrected_adjoint, add_dotProduct, smul_dotProduct, ← transpose_work]
  rfl

/-- With the same lift and winding in both maps, baseline error acts on
the field part of the current and observation error acts on its signed
winding component. -/
theorem paired_perturbation (baseline reference : Matrix m n ℚ) (lift winding current : m → ℚ)
    (observation exactObservation field : n → ℚ) :
    current ⬝ᵥ ((corrected baseline lift winding observation -
        corrected reference lift winding exactObservation) *ᵥ field) =
      fieldCurrent lift winding current ⬝ᵥ ((baseline - reference) *ᵥ field) +
        (lift ⬝ᵥ current) * ((observation - exactObservation) ⬝ᵥ field) := by
  rw [sub_mulVec, dotProduct_sub, corrected_work, corrected_work, sub_mulVec, dotProduct_sub,
    sub_dotProduct]
  ring

theorem pure_port_current (lift winding : m → ℚ) (normalized : winding ⬝ᵥ lift = 1) (amps : ℚ) :
    fieldCurrent lift winding (amps • winding) = 0 ∧ lift ⬝ᵥ (amps • winding) = amps := by
  have signed : lift ⬝ᵥ (amps • winding) = amps := by
    rw [dotProduct_smul, dotProduct_comm lift winding, normalized, smul_eq_mul, mul_one]
  exact ⟨by simp [fieldCurrent, signed], signed⟩

/-- A normalized lift enforces the observed period for every field. -/
theorem corrected_winding_period (baseline : Matrix m n ℚ) (lift winding : m → ℚ)
    (normalized : winding ⬝ᵥ lift = 1) (observation field : n → ℚ) :
    winding ⬝ᵥ (corrected baseline lift winding observation *ᵥ field) = observation ⬝ᵥ field := by
  obtain ⟨zeroCurrent, signed⟩ := pure_port_current lift winding normalized 1
  simp only [one_smul] at zeroCurrent signed
  rw [corrected_work, zeroCurrent, signed, zero_dotProduct, zero_add, one_mul]

/-- A pure port current cancels the entire baseline perturbation. -/
theorem pure_port_perturbation (baseline reference : Matrix m n ℚ) (lift winding : m → ℚ)
    (normalized : winding ⬝ᵥ lift = 1) (observation exactObservation field : n → ℚ) (amps : ℚ) :
    (amps • winding) ⬝ᵥ ((corrected baseline lift winding observation -
        corrected reference lift winding exactObservation) *ᵥ field) =
      amps * ((observation - exactObservation) ⬝ᵥ field) := by
  obtain ⟨zeroCurrent, signed⟩ := pure_port_current lift winding normalized amps
  rw [paired_perturbation, zeroCurrent, signed, zero_dotProduct, zero_add]

end Work

section IndependentDrive

variable {m n : Type*} [Fintype m] [DecidableEq m]

/-- Remove the field period before inserting the independent drive voltage. -/
def replacedPeriod (baseline : Matrix m n ℚ) (lift winding : m → ℚ) : Matrix m n ℚ :=
  (1 - vecMulVec lift winding) * baseline

theorem replaced_field_load (baseline : Matrix m n ℚ) (lift winding current : m → ℚ) :
    (replacedPeriod baseline lift winding)ᵀ *ᵥ current =
      baselineᵀ *ᵥ fieldCurrent lift winding current := by
  rw [replacedPeriod, mulVec_transpose, ← vecMul_vecMul, vecMul_sub, vecMul_one,
    vecMul_vecMulVec, dotProduct_comm current lift, ← mulVec_transpose]
  rfl

variable [Fintype n]

def replacedVoltage (baseline : Matrix m n ℚ) (lift winding : m → ℚ) (field : n → ℚ)
    (drive : ℚ) : m → ℚ :=
  replacedPeriod baseline lift winding *ᵥ field + drive • lift

theorem replaced_voltage_eq (baseline : Matrix m n ℚ) (lift winding : m → ℚ)
    (field : n → ℚ) (drive : ℚ) :
    replacedVoltage baseline lift winding field drive =
      baseline *ᵥ field + (drive - winding ⬝ᵥ (baseline *ᵥ field)) • lift := by
  rw [replacedVoltage, replacedPeriod, ← mulVec_mulVec, sub_mulVec, one_mulVec,
    vecMulVec_mulVec, op_smul_eq_smul, sub_smul]
  abel

theorem replaced_voltage_period (baseline : Matrix m n ℚ) (lift winding : m → ℚ)
    (normalized : winding ⬝ᵥ lift = 1) (field : n → ℚ) (drive : ℚ) :
    winding ⬝ᵥ replacedVoltage baseline lift winding field drive = drive := by
  rw [replaced_voltage_eq, dotProduct_add, dotProduct_smul, normalized, smul_eq_mul, mul_one]
  abel

/-- The field load and the signed drive current account for all replaced-period work. -/
theorem replaced_work (baseline : Matrix m n ℚ) (lift winding current : m → ℚ)
    (field : n → ℚ) (drive : ℚ) :
    current ⬝ᵥ replacedVoltage baseline lift winding field drive =
      (baselineᵀ *ᵥ fieldCurrent lift winding current) ⬝ᵥ field + (lift ⬝ᵥ current) * drive := by
  rw [replacedVoltage, dotProduct_add, transpose_work, replaced_field_load,
    dotProduct_smul, dotProduct_comm current lift, smul_eq_mul, mul_comm drive]

theorem pure_port_replaced_work (baseline : Matrix m n ℚ) (lift winding : m → ℚ)
    (normalized : winding ⬝ᵥ lift = 1) (field : n → ℚ) (drive amps : ℚ) :
    (replacedPeriod baseline lift winding)ᵀ *ᵥ (amps • winding) = 0 ∧
      (amps • winding) ⬝ᵥ replacedVoltage baseline lift winding field drive = amps * drive := by
  obtain ⟨zeroCurrent, signed⟩ := pure_port_current lift winding normalized amps
  constructor
  · rw [replaced_field_load, zeroCurrent, mulVec_zero]
  · rw [replaced_work, zeroCurrent, mulVec_zero, zero_dotProduct, zero_add, signed]

end IndependentDrive

/-- An accepted single-coordinate certificate with a normalized allowed
direction assembles the same one-period correction. -/
theorem checked_corrected {inputs volts constraints : Nat}
    (problem : Problem inputs volts 1 1 constraints) (cert : Certificate inputs 1 1)
    (accepted : problem.check cert = true) (normalized : problem.periodMap 0 0 = 1) :
    problem.corrected cert =
      corrected problem.baseline (fun k => problem.allowedEmbedding k 0)
        (problem.linkPeriods 0) (problem.observation 0) := by
  have realizes := ((problem.check_eq_true).mp accepted).2.1
  have liftRealizes (e : Fin inputs) : cert.lift 0 e =
      problem.observation 0 e - (problem.baselineᵀ *ᵥ problem.linkPeriods 0) e := by
    have entry := congr_fun₂ realizes (0 : Fin 1) e
    rw [Matrix.mul_apply, Fin.sum_univ_one, normalized, one_mul] at entry
    simpa only [Problem.defect, sub_apply, Matrix.mul_apply, mulVec_transpose, vecMul, dotProduct,
      Matrix.transpose_apply] using entry
  ext row col
  simp [Problem.corrected, corrected, Matrix.mul_apply, liftRealizes,
    vecMulVec_apply]

private def probeBaseline : Matrix (Fin 2) (Fin 1) ℚ := !![3; 5]
private def probeLift : Fin 2 → ℚ := ![1, 1]
private def probeWinding : Fin 2 → ℚ := ![1, 0]

/-- A zero lift leaves the baseline period at three when the observation is four. -/
theorem zero_lift_misses_period :
    let observation : Fin 1 → ℚ := ![4]
    let field : Fin 1 → ℚ := ![1]
    observation ⬝ᵥ field = 4 ∧
      probeWinding ⬝ᵥ (corrected probeBaseline 0 probeWinding observation *ᵥ field) = 3 := by
  decide +kernel

/-- A signed non-port probe retains a baseline contribution of minus six
and an observation contribution of four. -/
theorem signed_non_port_perturbation :
    let reference : Matrix (Fin 2) (Fin 1) ℚ := !![2; 1]
    let observation : Fin 1 → ℚ := ![2]
    let exactObservation : Fin 1 → ℚ := ![1]
    let field : Fin 1 → ℚ := ![-2]
    let current : Fin 2 → ℚ := ![-3, 1]
    fieldCurrent probeLift probeWinding current ⬝ᵥ ((probeBaseline - reference) *ᵥ field) = -6 ∧
      (probeLift ⬝ᵥ current) * ((observation - exactObservation) ⬝ᵥ field) = 4 ∧
      current ⬝ᵥ ((corrected probeBaseline probeLift probeWinding observation -
        corrected reference probeLift probeWinding exactObservation) *ᵥ field) = -2 := by
  decide +kernel

/-- A signed non-port replacement pays field work of minus four and
drive work of minus eight. -/
theorem signed_non_port_replacement :
    let field : Fin 1 → ℚ := ![-2]
    let current : Fin 2 → ℚ := ![-3, 1]
    let drive : ℚ := 4
    let load := (replacedPeriod probeBaseline probeLift probeWinding)ᵀ *ᵥ current
    load ⬝ᵥ field = -4 ∧ (probeLift ⬝ᵥ current) * drive = -8 ∧
      current ⬝ᵥ replacedVoltage probeBaseline probeLift probeWinding field drive = -12 := by
  decide +kernel

/-- For a drive equal to the field's old period, pairing the unmodified
baseline load as well as the drive charges a pure port twice. -/
theorem stale_field_load_doubles_port_work :
    let field : Fin 1 → ℚ := ![1]
    let current : Fin 2 → ℚ := (-2 : ℚ) • probeWinding
    let drive := probeWinding ⬝ᵥ (probeBaseline *ᵥ field)
    (replacedPeriod probeBaseline probeLift probeWinding)ᵀ *ᵥ current = 0 ∧
      current ⬝ᵥ replacedVoltage probeBaseline probeLift probeWinding field drive = -6 ∧
      (probeBaselineᵀ *ᵥ current) ⬝ᵥ field + (probeLift ⬝ᵥ current) * drive = -12 := by
  decide +kernel

private def sharedBiasPair : Problem 1 2 1 1 0 where
  inputMetric := 1
  voltageMetric := 1
  baseline := probeBaseline
  observation := !![3]
  linkPeriods := !![1, 0]
  allowedEmbedding := !![1; 1]
  preserve := 0

private def zeroCertificate : Certificate 1 1 1 where
  lift := 0
  multipliers := 0
  boundSq := 0
  factorRows := 0
  factor := 0
  weights := 0

/-- A matched baseline and observation can pass with zero correction
while their shared period differs from the trusted observation. -/
theorem zero_correction_keeps_shared_bias :
    let reference : Matrix (Fin 2) (Fin 1) ℚ := !![2; 4]
    sharedBiasPair.check zeroCertificate = true ∧
      sharedBiasPair.corrected zeroCertificate - sharedBiasPair.baseline = 0 ∧
      probeWinding ⬝ᵥ ((sharedBiasPair.corrected zeroCertificate -
        corrected reference probeLift probeWinding ![2]) *ᵥ ![1]) = 1 := by
  decide +kernel

end Max.WindingPortWork

/-- info: 'Max.WindingPortWork.corrected_winding_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingPortWork.corrected_winding_period

/-- info: 'Max.WindingPortWork.zero_lift_misses_period' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingPortWork.zero_lift_misses_period

/-- info: 'Max.WindingPortWork.paired_perturbation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingPortWork.paired_perturbation

/-- info: 'Max.WindingPortWork.pure_port_perturbation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingPortWork.pure_port_perturbation

/-- info: 'Max.WindingPortWork.replaced_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingPortWork.replaced_work

/-- info: 'Max.WindingPortWork.pure_port_replaced_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingPortWork.pure_port_replaced_work

/-- info: 'Max.WindingPortWork.checked_corrected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingPortWork.checked_corrected

/-- info: 'Max.WindingPortWork.signed_non_port_perturbation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingPortWork.signed_non_port_perturbation

/-- info: 'Max.WindingPortWork.signed_non_port_replacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingPortWork.signed_non_port_replacement

/-- info: 'Max.WindingPortWork.stale_field_load_doubles_port_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingPortWork.stale_field_load_doubles_port_work

/-- info: 'Max.WindingPortWork.zero_correction_keeps_shared_bias' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingPortWork.zero_correction_keeps_shared_bias
