import Max.Remeshing.RemeshingWhitneyRotationResetBase

/-! # Sharp squared gain of the rotation and reset words -/

namespace Max.RemeshingWhitneyRotationReset

noncomputable section
set_option autoImplicit false

open NeutralQuadraticEnvelope (Label)
open scoped BigOperators Matrix

/-- Apply only the channel factor of each label in execution order. -/
def runChannels : List Label → Amplitude → Amplitude
  | [], x => x
  | l :: p, x => runChannels p (channelOnColumns l x)

private theorem map_base_channel (f : Base →ₗ[ℝ] Base) (l : Label) (x : Amplitude) :
    (fun i => f (channelOnColumns l x i)) = channelOnColumns l (fun i => f (x i)) := by
  have apply_channel (a : Amplitude) (i : Fin 3) :
      channelOnColumns l a i = ∑ k, channelMatrix l i k • a k := by
    simp [channelOnColumns, LinearMap.sum_apply, LinearMap.proj_apply]
  funext i
  simp only [apply_channel, map_sum, map_smul]

/-- A whole amplitude word separates into its channel word and the corresponding base power. -/
theorem run_factor (p : List Label) (x : Amplitude) :
    run p x = runChannels p (fun i => (baseAction ^ p.length) (x i)) := by
  induction p generalizing x with
  | nil => simp [runChannels]
  | cons l p ih =>
    simp only [run_cons, ih, ampAction, LinearMap.comp_apply, List.length_cons, runChannels,
      map_base_channel, pow_succ, Module.End.mul_apply, baseOnChannels_apply]

def columnState (x : Amplitude) (j : Fin 4) : NeutralQuadraticEnvelope.State :=
  (⟨x 0 j, x 1 j⟩, x 2 j)

private theorem stateCoordinates_columnState (x : Amplitude) (j : Fin 4) (i : Fin 3) :
    stateCoordinates (columnState x j) i = x i j := by
  fin_cases i <;> rfl

private theorem stateCoordinates_injective : Function.Injective stateCoordinates := by
  intro s t h
  exact Prod.ext (Complex.ext (congrFun h 0) (congrFun h 1)) (congrFun h 2)

private theorem columnState_channelOnColumns (l : Label) (x : Amplitude) (j : Fin 4) :
    columnState (channelOnColumns l x) j = NeutralQuadraticEnvelope.step l (columnState x j) := by
  apply stateCoordinates_injective
  funext i
  simp only [stateCoordinates_step, stateCoordinates_columnState, channelOnColumns_apply]

theorem columnState_runChannels (p : List Label) (x : Amplitude) (j : Fin 4) :
    columnState (runChannels p x) j = NeutralQuadraticEnvelope.run p (columnState x j) := by
  induction p generalizing x with
  | nil => rfl
  | cons l p ih => simp [runChannels, ih, NeutralQuadraticEnvelope.run, columnState_channelOnColumns]

private theorem energy_columns (x : Amplitude) :
    energy x = ∑ j, baseWeight j * NeutralQuadraticEnvelope.energy (columnState x j) := by
  simp only [energy, baseEnergy, ← stateCoordinates_energy, stateCoordinates_columnState,
    Finset.mul_sum]
  exact Finset.sum_comm

private theorem energy_runChannels_le (p : List Label) (x : Amplitude) :
    energy (runChannels p x) ≤ (17 / 16) * energy x := by
  simp only [energy_columns, columnState_runChannels, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  calc
    baseWeight j * NeutralQuadraticEnvelope.energy
        (NeutralQuadraticEnvelope.run p (columnState x j)) ≤
        baseWeight j * ((17 / 16) * NeutralQuadraticEnvelope.energy (columnState x j)) :=
      mul_le_mul_of_nonneg_left
        (NeutralQuadraticEnvelope.energy_word_le p (columnState x j)) (baseWeight_nonneg j)
    _ = (17 / 16) * (baseWeight j * NeutralQuadraticEnvelope.energy (columnState x j)) := by ring

private theorem baseEnergy_pow_le (n : ℕ) (x : Base) :
    baseEnergy ((baseAction ^ n) x) ≤ baseGainOne * baseEnergy x := by
  rcases n with _ | _ | n
  · simpa using le_mul_of_one_le_left (baseEnergy_nonneg x) one_le_baseGainOne
  · simpa using baseEnergy_action_le x
  · change baseEnergy ((baseAction ^ (n + 2)) x) ≤ _
    rw [baseAction_pow_add_two]
    exact (baseEnergy_action_twice_le x).trans
      (mul_le_mul_of_nonneg_right baseGainTwo_lt_baseGainOne.le (baseEnergy_nonneg x))

private theorem energy_basePower_le (n : ℕ) (x : Amplitude) :
    energy (fun i => (baseAction ^ n) (x i)) ≤ baseGainOne * energy x := by
  simp only [energy, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => baseEnergy_pow_le n (x i)

/-- The sharp squared gain over all finite amplitude words. -/
def amplitudeGain : ℝ := (17 / 16) * baseGainOne

theorem amplitudeGain_gt_one : 1 < amplitudeGain := by
  unfold amplitudeGain
  linarith only [one_le_baseGainOne]

theorem amplitudeGain_lt_two : amplitudeGain < 2 := by
  unfold amplitudeGain
  linarith only [baseGainOne_lt_32_div_17]

theorem energy_run_le (p : List Label) (x : Amplitude) :
    energy (run p x) ≤ amplitudeGain * energy x := by
  rw [run_factor, amplitudeGain, mul_assoc]
  exact (energy_runChannels_le p _).trans
    (mul_le_mul_of_nonneg_left (energy_basePower_le p.length x) (by norm_num))

/-- Form the channel by base pure tensor in the amplitude ordering. -/
def pureTensor (a : Fin 3 → ℝ) (x : Base) : Amplitude := fun i => a i • x

theorem energy_pureTensor (a : Fin 3 → ℝ) (x : Base) :
    energy (pureTensor a x) = (∑ i, a i ^ 2) * baseEnergy x := by
  simp only [energy, pureTensor, baseEnergy_smul, Finset.sum_mul]

theorem ampAction_pureTensor (l : Label) (a : Fin 3 → ℝ) (x : Base) :
    ampAction l (pureTensor a x) = pureTensor (channelMatrix l *ᵥ a) (baseAction x) := by
  funext i j
  simp only [ampAction_apply, pureTensor, map_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Finset.sum_mul, mul_assoc]

def channelMaximizer : Fin 3 → ℝ := ![1 / 4, 0, 1]

private theorem channelMaximizer_coordinates :
    stateCoordinates ((1 / 4 : ℂ), (1 : ℝ)) = channelMaximizer := by
  funext i
  fin_cases i <;> norm_num [stateCoordinates_apply, channelMaximizer, Matrix.cons_val, Complex.div_im,
    Complex.div_re, Complex.normSq_apply]

private theorem channelMaximizer_squares_pos : 0 < ∑ i, channelMaximizer i ^ 2 := by
  rw [← channelMaximizer_coordinates, stateCoordinates_energy]
  exact NeutralQuadraticEnvelope.reset_attains_gain.1

private theorem channelMaximizer_attains :
    (∑ i, (channelMatrix .reset *ᵥ channelMaximizer) i ^ 2) =
      (17 / 16) * ∑ i, channelMaximizer i ^ 2 := by
  have h : channelMatrix .reset *ᵥ channelMaximizer =
      stateCoordinates (NeutralQuadraticEnvelope.step .reset ((1 / 4 : ℂ), (1 : ℝ))) := by
    funext i
    rw [← channelMaximizer_coordinates]
    exact (stateCoordinates_step .reset _ i).symm
  rw [h, ← channelMaximizer_coordinates, stateCoordinates_energy, stateCoordinates_energy]
  exact NeutralQuadraticEnvelope.reset_attains_gain.2

def resetMaximizer : Amplitude := pureTensor channelMaximizer baseMaximizer

theorem resetMaximizer_pos : 0 < energy resetMaximizer := by
  rw [resetMaximizer, energy_pureTensor]
  exact mul_pos channelMaximizer_squares_pos baseMaximizer_pos

theorem resetMaximizer_attains :
    energy (run [.reset] resetMaximizer) = amplitudeGain * energy resetMaximizer := by
  simp only [run_cons, run_nil, resetMaximizer, ampAction_pureTensor, energy_pureTensor,
    baseMaximizer_attains, channelMaximizer_attains, amplitudeGain]
  ring

/-- A constant bounds every finite amplitude word precisely when it bounds the one reset maximizer. -/
theorem sharp_squared_gain (g : ℝ) :
    (∀ p x, energy (run p x) ≤ g * energy x) ↔ amplitudeGain ≤ g := by
  constructor
  · intro h
    have hmax := h [.reset] resetMaximizer
    rw [resetMaximizer_attains] at hmax
    exact le_of_mul_le_mul_right hmax resetMaximizer_pos
  · intro h p x
    exact (energy_run_le p x).trans (mul_le_mul_of_nonneg_right h (energy_nonneg x))

end
end Max.RemeshingWhitneyRotationReset

/-- info: 'Max.RemeshingWhitneyRotationReset.run_factor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.run_factor

/-- info: 'Max.RemeshingWhitneyRotationReset.energy_run_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.energy_run_le

/-- info: 'Max.RemeshingWhitneyRotationReset.resetMaximizer_attains' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.resetMaximizer_attains

/-- info: 'Max.RemeshingWhitneyRotationReset.sharp_squared_gain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.sharp_squared_gain

/-- info: 'Max.RemeshingWhitneyRotationReset.amplitudeGain_lt_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.RemeshingWhitneyRotationReset.amplitudeGain_lt_two
