import Navier.Semantics.RadauHistoryContraction.Startup
import Navier.Semantics.RadauTank

/-! Perturbation and initialization bounds for the actual coupled macro update,
and the exact binding of its frozen inputs to the rational publication plan. -/

namespace Navier.Semantics.RadauHistoryContraction

set_option autoImplicit false

noncomputable section

variable {L R P : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Encoding the two wave differences with their weights is reversible, including
when the physical observation has a kernel. -/
def scaledCoordinates (X W : Type*) [AddCommGroup W] [Module ℝ W] :
    History X W ≃ X × W × W where
  toFun Y := (Y.state, (16 : ℝ) • Y.recent, (8 : ℝ) • Y.older)
  invFun u := ⟨u.1, (1/16 : ℝ) • u.2.1, (1/8 : ℝ) • u.2.2⟩
  left_inv := by rintro ⟨x,d,e⟩; simp [smul_smul]
  right_inv := by rintro ⟨x,d,e⟩; simp [smul_smul]

theorem weightedNorm_eq_product_norm {X W : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (Y : History X W) :
    Y.weightedNorm = ‖scaledCoordinates X W Y‖ := by
  simp [scaledCoordinates, History.weightedNorm, Prod.norm_def, norm_smul]

def History.difference {X W : Type*} [Sub X] [Sub W] (Y Z : History X W) : History X W :=
  ⟨Y.state-Z.state, Y.recent-Z.recent, Y.older-Z.older⟩

theorem macroStep_difference (A : Port L P) (B : Port R P) {h : ℝ} (hh : 0 ≤ h)
    (Y Z : CoupledHistory L R P) :
    (macroStep A B h Y).difference (macroStep A B h Z) = macroStep A B h (Y.difference Z) := by
  have he : macroEndpoint A B h (Y.difference Z) = macroEndpoint A B h Y - macroEndpoint A B h Z := by
    rw [macroEndpoint_eq_assembled A B hh]
    simp only [assembled, History.difference, map_sub]
    abel
  change History.mk _ _ _ = History.mk _ _ _
  congr 1
  · exact he.symm
  · change observation A B (_ - _) - observation A B (_ - _) =
      observation A B (macroEndpoint A B h (Y.difference Z) - (Y.state-Z.state))
    rw [← map_sub, he]
    congr 1
    abel

/-- Two different physical states and virtual histories propagate with the same
constant one, for every number of completed macro windows. -/
theorem perturbation_propagation (A : Port L P) (B : Port R P) {h : ℝ}
    (hh : 0 ≤ h) (hs : h ≤ 1/64) (Y Z : CoupledHistory L R P) (n : ℕ) :
    (((macroStep A B h)^[n] Y).difference ((macroStep A B h)^[n] Z)).weightedNorm ≤
      (1-h/2)^n * (Y.difference Z).weightedNorm := by
  have he : ((macroStep A B h)^[n] Y).difference ((macroStep A B h)^[n] Z) =
      (macroStep A B h)^[n] (Y.difference Z) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', macroStep_difference A B hh, ih]
  rw [he]
  exact macroStep_iterate A B hh hs _ n

/-- At `h = 1/64`, this scalar exact flow halves the physical state. The
resulting new wave difference has weight eight on unit input. -/
theorem exact_decay_memory_control :
    Real.exp (-(64*Real.log 2)*(1/64)) = 1/2 ∧
    (1/2 : ℝ) ≤ 1-(1/64)*(1-2*(1/64)) ∧ 3*(1/64 : ℝ) < |1/2-1| ∧
    let Y : History ℝ ℝ := ⟨1,0,0⟩
    let G := shift id (assembled (fun x : ℝ => x/2) (fun _ : ℝ => 0) (fun _ : ℝ => 0))
    Y.weightedNorm = 1 ∧ (G Y).weightedNorm = 8 ∧ (1-(1/64)/2)*Y.weightedNorm < (G Y).weightedNorm := by
  have he : -(64*Real.log 2)*(1/64) = -Real.log 2 := by ring
  rw [he, Real.exp_neg, Real.exp_log (by norm_num : 0 < (2 : ℝ))]
  norm_num [History.weightedNorm, shift, assembled, Real.norm_eq_abs, max_def]

/-- The rational three-sample polynomial used by the tank, cast into the real
difference coordinates used by the endpoint theorem. -/
theorem tank_predict_eq_frozen (raw : RadauTank.History) (θ : ℚ) :
    (raw.predict θ : ℝ) = frozen (θ : ℝ) (raw.current : ℝ)
      ((raw.current : ℝ) - raw.previous) ((raw.previous : ℝ) - raw.oldest) := by
  rw [frozen_from_samples]
  unfold RadauTank.History.predict
  push_cast
  simp only [smul_eq_mul]

/-- The scalar benchmark has unit input gain and identity observation on either side. -/
def scalarPort : Port ℝ ℝ :=
  ⟨ContinuousLinearMap.id ℝ ℝ, ContinuousLinearMap.id ℝ ℝ,
    ContinuousLinearMap.norm_id_le, ContinuousLinearMap.norm_id_le⟩

def ofTankHistories (left right : RadauTank.History) : CoupledHistory ℝ ℝ ℝ :=
  ⟨(left.current, right.current),
    ((left.current : ℝ)-left.previous, (right.current : ℝ)-right.previous),
    ((left.previous : ℝ)-left.oldest, (right.previous : ℝ)-right.oldest)⟩

def planFineInputs (p : RadauTank.Plan) : Fin 4 → ℚ :=
  ![p.midpoint 0, p.midpoint 1, p.endpoint.fine 0, p.endpoint.fine 1]

/-- For scalar identity observations, all six real wave inputs used in
`macroEndpoint` equal the original, unattenuated `Plan.predict` entries. -/
theorem tankPlan_inputs (left right : RadauTank.History) (h : ℚ) (hh : 0 < h) :
    let p := RadauTank.Plan.predict h hh left right
    let Y := ofTankHistories left right
    (∀ i, (p.endpoint.coarse i : ℝ) = coarseWave scalarPort.output Y i) ∧
    (∀ j, (planFineInputs p j : ℝ) = fineWave scalarPort.output Y j) := by
  constructor
  · intro i
    exact tank_predict_eq_frozen right (MultirateWork.radauFullAtNodes.time i)
  · intro j
    fin_cases j <;> exact tank_predict_eq_frozen left (MultirateWork.radauHalvesAtNodes.time _)

end

/-- info: 'Navier.Semantics.RadauHistoryContraction.forcedStages_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms forcedStages_unique

/-- info: 'Navier.Semantics.RadauHistoryContraction.endpoint_operator_norms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms endpoint_operator_norms

/-- info: 'Navier.Semantics.RadauHistoryContraction.macroEndpoint_eq_assembled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms macroEndpoint_eq_assembled

/-- info: 'Navier.Semantics.RadauHistoryContraction.macroStep_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms macroStep_rows

/-- info: 'Navier.Semantics.RadauHistoryContraction.macroStep_exponential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms macroStep_exponential

/-- info: 'Navier.Semantics.RadauHistoryContraction.perturbation_propagation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms perturbation_propagation

/-- info: 'Navier.Semantics.RadauHistoryContraction.exact_decay_memory_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exact_decay_memory_control

/-- info: 'Navier.Semantics.RadauHistoryContraction.tankPlan_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tankPlan_inputs

/-- info: 'Navier.Semantics.RadauHistoryContraction.initialized_input_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms initialized_input_decay

end Navier.Semantics.RadauHistoryContraction
