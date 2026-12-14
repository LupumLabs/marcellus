import Max.BackwardEuler.PeriodLiftCertificate

/-!
# Closed winding corrections on a certified relative current class

A represented curl filling relates the thin and broad current vectors in the
same admitted coordinates. The bounds use a positive current Gram and its
inverse voltage Gram. The physical reconstruction, incidence and cut
interpretation, and visibility of a concentrating defect are model inputs.
-/

namespace Max.WindingClass

open Matrix
open Max.PeriodLift (energy transpose_work)

set_option autoImplicit false

section Class

variable {face potential field : Type*} [Fintype face] [Fintype potential] [Fintype field]

/-- The filling-weighted curl residual is the term entering the broad period.
The last term accounts for an inexact filling. -/
theorem broad_voltage_residual (curl : Matrix face potential ℚ)
    (thin broad : face → ℚ) (filling : potential → ℚ) (voltage : face → ℚ) :
    broad ⬝ᵥ voltage = thin ⬝ᵥ voltage -
      filling ⬝ᵥ (curlᵀ *ᵥ voltage) -
      (thin - broad - curl *ᵥ filling) ⬝ᵥ voltage := by
  rw [dotProduct_comm filling, ← transpose_work, dotProduct_comm voltage]
  simp only [sub_dotProduct]
  ring

theorem broad_voltage_of_closed {curl : Matrix face potential ℚ}
    {thin broad : face → ℚ} {filling : potential → ℚ} {voltage : face → ℚ}
    (fills : thin - broad = curl *ᵥ filling) (closed : curlᵀ *ᵥ voltage = 0) :
    broad ⬝ᵥ voltage = thin ⬝ᵥ voltage := by
  simpa [fills, closed] using broad_voltage_residual curl thin broad filling voltage

/-- The actual defect and period residual on a field probe determine the
broad current's correction work together with the two filling residuals. -/
theorem broad_period_residual (curl : Matrix face potential ℚ)
    (correction : Matrix face field ℚ) (thin broad : face → ℚ) (filling : potential → ℚ)
    (defect e : field → ℚ) :
    broad ⬝ᵥ (correction *ᵥ e) =
      defect ⬝ᵥ e + (thin ⬝ᵥ (correction *ᵥ e) - defect ⬝ᵥ e) -
        filling ⬝ᵥ ((curlᵀ * correction) *ᵥ e) -
        (thin - broad - curl *ᵥ filling) ⬝ᵥ (correction *ᵥ e) := by
  rw [← mulVec_mulVec, add_sub_cancel]
  exact broad_voltage_residual curl thin broad filling (correction *ᵥ e)

theorem broad_period_of_closed {curl : Matrix face potential ℚ}
    {correction : Matrix face field ℚ} {thin broad : face → ℚ} {filling : potential → ℚ}
    {defect : field → ℚ}
    (fills : thin - broad = curl *ᵥ filling) (closed : curlᵀ * correction = 0)
    (realizes : ∀ e, thin ⬝ᵥ (correction *ᵥ e) = defect ⬝ᵥ e) (e : field → ℚ) :
    broad ⬝ᵥ (correction *ᵥ e) = defect ⬝ᵥ e := by
  rw [← realizes e]
  apply broad_voltage_of_closed fills
  simp [mulVec_mulVec, closed]

end Class

section Metrics

variable {face : Type*} [Fintype face]

private theorem energy_pair_comm {metric : Matrix face face ℚ} (positive : metric.PosDef)
    (x y : face → ℚ) : x ⬝ᵥ (metric *ᵥ y) = y ⬝ᵥ (metric *ᵥ x) := by
  rw [transpose_work, Matrix.isHermitian_iff_isSymm.1 positive.1, dotProduct_comm]

private theorem energy_nonnegative {metric : Matrix face face ℚ} (positive : metric.PosDef)
    (x : face → ℚ) : 0 ≤ energy metric x := by
  simpa only [energy, star_trivial] using positive.posSemidef.dotProduct_mulVec_nonneg x

private theorem energy_positive {metric : Matrix face face ℚ} (positive : metric.PosDef)
    {x : face → ℚ} (nonzero : x ≠ 0) : 0 < energy metric x := by
  simpa only [energy, star_trivial] using positive.dotProduct_mulVec_pos nonzero

private theorem energy_pair_sq_le {metric : Matrix face face ℚ} (positive : metric.PosDef)
    (x y : face → ℚ) : (x ⬝ᵥ (metric *ᵥ y)) ^ 2 ≤ energy metric x * energy metric y := by
  by_cases hx : x = 0
  · simp [hx, energy]
  let ex := energy metric x
  let pair := x ⬝ᵥ (metric *ᵥ y)
  have h : 0 ≤ energy metric (ex • y - pair • x) :=
    energy_nonnegative positive _
  have expand : energy metric (ex • y - pair • x) =
      ex * (ex * energy metric y - pair ^ 2) := by
    simp only [energy, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, energy_pair_comm positive y x]
    dsimp [ex, pair, energy]
    ring
  rw [expand] at h
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (energy_positive positive hx)).1 h)

variable [DecidableEq face]

/-- Cauchy–Schwarz in the current Gram and its dual voltage Gram. -/
theorem dual_pair_sq_le {currentMetric voltageMetric : Matrix face face ℚ}
    (positive : currentMetric.PosDef) (dual : currentMetric * voltageMetric = 1)
    (current voltage : face → ℚ) :
    (current ⬝ᵥ voltage) ^ 2 ≤
      energy currentMetric current * energy voltageMetric voltage := by
  let lifted := voltageMetric *ᵥ voltage
  have recovers : currentMetric *ᵥ lifted = voltage := by
    simp [lifted, mulVec_mulVec, dual]
  have dualEnergy : energy currentMetric lifted = energy voltageMetric voltage := by
    rw [energy, recovers, dotProduct_comm lifted]
    rfl
  have h := energy_pair_sq_le positive current lifted
  rwa [recovers, dualEnergy] at h

variable {potential field : Type*} [Fintype potential] [Fintype field]

/-- Per-probe necessary bound for every closed correction that realizes the thin
period. A bounded broad current detects the full correction cost. -/
theorem closed_correction_energy_lower_bound {curl : Matrix face potential ℚ}
    {correction : Matrix face field ℚ} {thin broad : face → ℚ} {filling : potential → ℚ}
    {defect : field → ℚ} {currentMetric voltageMetric : Matrix face face ℚ}
    (positive : currentMetric.PosDef) (dual : currentMetric * voltageMetric = 1)
    (fills : thin - broad = curl *ᵥ filling) (closed : curlᵀ * correction = 0)
    (realizes : ∀ e, thin ⬝ᵥ (correction *ᵥ e) = defect ⬝ᵥ e) (e : field → ℚ) :
    (defect ⬝ᵥ e) ^ 2 ≤
      energy currentMetric broad * energy voltageMetric (correction *ᵥ e) := by
  rw [← broad_period_of_closed fills closed realizes e]
  exact dual_pair_sq_le positive dual broad (correction *ᵥ e)

/-- The normalized closed lift also pays for the broad current's period. -/
theorem closed_lift_energy_lower_bound {curl : Matrix face potential ℚ}
    {thin broad voltage : face → ℚ} {filling : potential → ℚ}
    {currentMetric voltageMetric : Matrix face face ℚ}
    (positive : currentMetric.PosDef) (dual : currentMetric * voltageMetric = 1)
    (fills : thin - broad = curl *ᵥ filling) (closed : curlᵀ *ᵥ voltage = 0)
    (normalized : thin ⬝ᵥ voltage = 1) :
    1 ≤ energy currentMetric broad * energy voltageMetric voltage := by
  have h := dual_pair_sq_le positive dual broad voltage
  rwa [broad_voltage_of_closed fills closed, normalized, one_pow] at h

end Metrics

section Minimum

variable {face potential field : Type*} [Fintype face] [Fintype potential] [Fintype field]

/-- A current representative orthogonal to curls minimizes energy in its
represented affine class. -/
theorem class_representative_minimal {currentMetric : Matrix face face ℚ}
    {curl : Matrix face potential ℚ} {representative other : face → ℚ}
    {filling : potential → ℚ} (positive : currentMetric.PosDef)
    (orthogonal : curlᵀ *ᵥ (currentMetric *ᵥ representative) = 0)
    (fills : other - representative = curl *ᵥ filling) :
    energy currentMetric representative ≤ energy currentMetric other := by
  have work : (currentMetric *ᵥ representative) ⬝ᵥ (curl *ᵥ filling) = 0 := by
    rw [transpose_work, orthogonal, zero_dotProduct]
  have cross : curl *ᵥ filling ⬝ᵥ (currentMetric *ᵥ representative) = 0 := by
    rwa [dotProduct_comm]
  have otherEq : other = representative + curl *ᵥ filling := by
    rw [add_comm]
    exact sub_eq_iff_eq_add.mp fills
  have decomposition : energy currentMetric other =
      energy currentMetric representative + energy currentMetric (curl *ᵥ filling) := by
    rw [otherEq]
    simp only [energy, mulVec_add, add_dotProduct, dotProduct_add,
      energy_pair_comm positive representative (curl *ᵥ filling), cross, add_zero, zero_add]
  rw [decomposition]
  exact le_add_of_nonneg_right (energy_nonnegative positive _)

/-- Unit lift supplied by a nonzero minimum current representative. -/
def classLift (currentMetric : Matrix face face ℚ) (representative : face → ℚ) : face → ℚ :=
  (energy currentMetric representative)⁻¹ • (currentMetric *ᵥ representative)

private theorem energy_smul (metric : Matrix face face ℚ) (scale : ℚ) (v : face → ℚ) :
    energy metric (scale • v) = scale ^ 2 * energy metric v := by
  simp only [energy, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

variable [DecidableEq face]

/-- The reciprocal class energy is attainable under exactly the closedness
and single period constraint. -/
theorem classLift_spec {currentMetric voltageMetric : Matrix face face ℚ}
    {curl : Matrix face potential ℚ} {thin representative : face → ℚ}
    {filling : potential → ℚ} (positive : currentMetric.PosDef)
    (dual : currentMetric * voltageMetric = 1) (nonzero : representative ≠ 0)
    (orthogonal : curlᵀ *ᵥ (currentMetric *ᵥ representative) = 0)
    (fills : thin - representative = curl *ᵥ filling) :
    curlᵀ *ᵥ (classLift currentMetric representative) = 0 ∧
      thin ⬝ᵥ (classLift currentMetric representative) = 1 ∧
      energy voltageMetric (classLift currentMetric representative) =
        (energy currentMetric representative)⁻¹ := by
  have hEnergy := (energy_positive positive nonzero).ne'
  have hClosed : curlᵀ *ᵥ (classLift currentMetric representative) = 0 := by
    simp [classLift, mulVec_smul, orthogonal]
  refine ⟨hClosed, ?_, ?_⟩
  · rw [← broad_voltage_of_closed fills hClosed, classLift, dotProduct_smul, smul_eq_mul, ← energy,
      inv_mul_cancel₀ hEnergy]
  · have dualRev : voltageMetric * currentMetric = 1 := mul_eq_one_comm.mp dual
    have hAction : voltageMetric *ᵥ (currentMetric *ᵥ representative) = representative := by
      simp [mulVec_mulVec, dualRev]
    have liftedEnergy : energy voltageMetric (currentMetric *ᵥ representative) =
        energy currentMetric representative := by
      rw [energy, hAction, dotProduct_comm, ← energy]
    rw [classLift, energy_smul, liftedEnergy]
    field_simp

/-- Multiplying the class lift by the actual defect simultaneously attains the
per-probe energy lower bound for all fields. -/
theorem classCorrection_spec {currentMetric voltageMetric : Matrix face face ℚ}
    {curl : Matrix face potential ℚ} {thin representative : face → ℚ}
    {filling : potential → ℚ} (positive : currentMetric.PosDef)
    (dual : currentMetric * voltageMetric = 1) (nonzero : representative ≠ 0)
    (orthogonal : curlᵀ *ᵥ (currentMetric *ᵥ representative) = 0)
    (fills : thin - representative = curl *ᵥ filling) (defect : field → ℚ) :
    let correction := vecMulVec (classLift currentMetric representative) defect
    curlᵀ * correction = 0 ∧
      (∀ e, thin ⬝ᵥ (correction *ᵥ e) = defect ⬝ᵥ e) ∧
      (∀ e, energy voltageMetric (correction *ᵥ e) =
        (defect ⬝ᵥ e) ^ 2 * (energy currentMetric representative)⁻¹) := by
  obtain ⟨closed, normalized, attained⟩ := classLift_spec positive dual nonzero orthogonal fills
  let lift := classLift currentMetric representative
  have eval (e : field → ℚ) :
      vecMulVec lift defect *ᵥ e = (defect ⬝ᵥ e) • lift := by
    rw [vecMulVec_mulVec]
    ext f
    exact mul_comm _ _
  change curlᵀ * vecMulVec lift defect = 0 ∧
    (∀ e, thin ⬝ᵥ (vecMulVec lift defect *ᵥ e) = defect ⬝ᵥ e) ∧
    (∀ e, energy voltageMetric (vecMulVec lift defect *ᵥ e) =
      (defect ⬝ᵥ e) ^ 2 * (energy currentMetric representative)⁻¹)
  change curlᵀ *ᵥ lift = 0 at closed
  change thin ⬝ᵥ lift = 1 at normalized
  change energy voltageMetric lift = (energy currentMetric representative)⁻¹ at attained
  refine ⟨?_, ?_, ?_⟩
  · simp [mul_vecMulVec, closed]
  · intro e
    rw [eval e, dotProduct_smul, normalized, smul_eq_mul, mul_one]
  · intro e
    rw [eval e, energy_smul, attained]

/-- The same rank-one correction minimizes the voltage energy on every probe
among all corrections with the required period and closedness. -/
theorem classCorrection_minimal {currentMetric voltageMetric : Matrix face face ℚ}
    {curl : Matrix face potential ℚ} {thin representative : face → ℚ}
    {filling : potential → ℚ} (positive : currentMetric.PosDef)
    (dual : currentMetric * voltageMetric = 1) (nonzero : representative ≠ 0)
    (orthogonal : curlᵀ *ᵥ (currentMetric *ᵥ representative) = 0)
    (fills : thin - representative = curl *ᵥ filling)
    {other : Matrix face field ℚ} {defect : field → ℚ} (closed : curlᵀ * other = 0)
    (realizes : ∀ e, thin ⬝ᵥ (other *ᵥ e) = defect ⬝ᵥ e) (e : field → ℚ) :
    energy voltageMetric (vecMulVec (classLift currentMetric representative) defect *ᵥ e) ≤
      energy voltageMetric (other *ᵥ e) := by
  have h := closed_correction_energy_lower_bound positive dual fills closed realizes e
  rw [(classCorrection_spec positive dual nonzero orthogonal fills defect).2.2 e, ← div_eq_mul_inv]
  exact (div_le_iff₀ (energy_positive positive nonzero)).2 (by simpa [mul_comm] using h)

end Minimum

end Max.WindingClass

/-- info: 'Max.WindingClass.broad_period_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingClass.broad_period_residual

/-- info: 'Max.WindingClass.closed_correction_energy_lower_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingClass.closed_correction_energy_lower_bound

/-- info: 'Max.WindingClass.closed_lift_energy_lower_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingClass.closed_lift_energy_lower_bound

/-- info: 'Max.WindingClass.class_representative_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingClass.class_representative_minimal

/-- info: 'Max.WindingClass.classCorrection_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingClass.classCorrection_spec

/-- info: 'Max.WindingClass.classCorrection_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WindingClass.classCorrection_minimal
