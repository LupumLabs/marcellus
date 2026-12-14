import Max.Contact.ContactHeatRCReset

/-! # Parallel-contact controls for finite RC resets

Two named contacts connect the same pair of unit capacitors. Changing the
conductance split at fixed total conductance preserves the entire reset
voltage trajectory and the total heat. The marked contact's heat changes
with its conductance share.
-/

namespace Max.ContactHeatRCReset.Controls

open Max.ContactHeatRC Max.ContactHeatReset Max.ContactHeatSchedule Matrix

set_option autoImplicit false

noncomputable section

private def graph : Contacts (Fin 2) (Fin 2) := ⟨fun _ => 0, fun _ => 1⟩

private def witness : Matrix (Fin 2) (Fin 2) ℝ := (1/8 : ℝ) • !![1,-1; -1,1]

private def lap (sum : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![sum,-sum; -sum,sum]

private theorem lap_eq (rates : Fin 2 → ℝ) : graph.laplacian rates = lap (rates 0 + rates 1) := by
  ext i j
  rw [Contacts.laplacian_entries]
  fin_cases i <;> fin_cases j <;>
    norm_num [graph, Contacts.incidence, lap, Fin.sum_univ_two]

private theorem form_iff (rates : Fin 2 → ℝ) :
    ExactForm (graph.laplacian rates) (fun _ => 1) witness (rates 0) (graph.incidence 0) ↔
      rates 0 = rates 1 := by
  rw [ExactForm, lap_eq, show diagonal (fun _ : Fin 2 => (1 : ℝ)) = 1 from rfl, one_mul, mul_one]
  constructor
  · intro checked
    have entry := congrFun (congrFun checked 0) 0
    norm_num [lap, witness, graph, Contacts.incidence, Matrix.mul_apply, Fin.sum_univ_two,
      vecMulVec_apply] at entry
    linarith
  · intro equalRates
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [lap, witness, graph, Contacts.incidence, Matrix.mul_apply, Fin.sum_univ_two,
        vecMulVec_apply, equalRates] <;> ring

private def modeRate (m : Bool) : ℝ := if m then 2 else 1

/-- Each registered episode mode uses the same conductance on both parallel
contacts, one in the first mode and two in the second. -/
def modes : CheckedModes (Fin 2) (Fin 2) Bool where
  graph := graph
  capacity _ := 1
  capacity_pos _ := zero_lt_one
  marked := 0
  witness := witness
  witness_symmetric := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  rates m _ := modeRate m
  rates_pos m _ := by cases m <;> norm_num [modeRate]
  form m := (form_iff (fun _ => modeRate m)).mpr rfl

theorem parallel_contacts :
    modes.graph.Connected ∧
    modes.graph.tail 0 = 0 ∧ modes.graph.head 0 = 1 ∧
    modes.graph.tail 1 = 0 ∧ modes.graph.head 1 = 1 := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro i j
  fin_cases i <;> fin_cases j
  · exact .refl
  · exact .single ⟨0, Or.inl ⟨rfl, rfl⟩⟩
  · exact .single ⟨0, Or.inr ⟨rfl, rfl⟩⟩
  · exact .refl

def state (a : ℝ) : Fin 2 → ℝ := ![a, -a]

private theorem lap_action (sum a : ℝ) : lap sum *ᵥ state a = state (2 * sum * a) := by
  funext i
  fin_cases i <;> simp [lap, state, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private def path (k a t : ℝ) : Fin 2 → ℝ := state (a * Real.exp (-4*k*t))

private def halfLife (k : ℝ) : ℝ := Real.log 2 / (4*k)

private theorem halfLife_pos {k : ℝ} (positive : 0 < k) : 0 < halfLife k :=
  div_pos (Real.log_pos (by norm_num)) (mul_pos (by norm_num) positive)

private theorem path_initial (k a : ℝ) : path k a 0 = state a := by simp [path]

private theorem path_terminal {k : ℝ} (nonzero : k ≠ 0) (a : ℝ) :
    path k a (halfLife k) = state (a/2) := by
  have exponent : -4*k*halfLife k = -Real.log 2 := by
    unfold halfLife
    field_simp
  rw [path, exponent, Real.exp_neg, Real.exp_log (by norm_num), div_eq_mul_inv]

private theorem path_evolves (rates : Fin 2 → ℝ) (k a : ℝ) (sum : rates 0 + rates 1 = 2*k) :
    Follows modes.capacity (modes.graph.laplacian rates) (path k a) := by
  intro t i
  have decay : HasDerivAt (fun t => Real.exp (-4*k*t)) (-4*k*Real.exp (-4*k*t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-4*k)).exp
  have pulseRate := decay.const_mul a
  change HasDerivAt (fun s => path k a s i) (-((graph.laplacian rates *ᵥ path k a t) i) / 1) t
  rw [lap_eq, sum, path, lap_action, div_one]
  fin_cases i
  · change HasDerivAt (fun s => a * Real.exp (-4*k*s))
      (-(2*(2*k)*(a * Real.exp (-4*k*t)))) t
    convert pulseRate using 1 <;> first | rfl | ring
  · change HasDerivAt (fun s => -(a * Real.exp (-4*k*s)))
      (-(-(2*(2*k)*(a * Real.exp (-4*k*t))))) t
    convert pulseRate.neg using 1 <;> first | rfl | ring

def pulse (m : Bool) (a : ℝ) : Episode modes where
  mode := m
  duration := halfLife (modeRate m)
  duration_pos := halfLife_pos (modes.rates_pos m 0)
  voltage := path (modeRate m) a
  evolves := path_evolves _ _ _ (by change modeRate m + modeRate m = 2 * modeRate m; ring)

private theorem pulse_initial (m : Bool) (a : ℝ) : (pulse m a).initial = state a :=
  path_initial _ _

private theorem pulse_terminal (m : Bool) (a : ℝ) : (pulse m a).terminal = state (a/2) :=
  path_terminal (modes.rates_pos m 0).ne' a

private theorem potential_state (a : ℝ) : modes.uncenteredPotential (state a) = a^2 / 2 := by
  change potential (fun _ => 1) witness (state a) = _
  norm_num [potential, witness, state, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal]
  ring

private theorem energy_state (a : ℝ) : storedEnergy modes.capacity (state a) = a^2 := by
  change storedEnergy (fun _ => 1) (state a) = _
  norm_num [storedEnergy, state, Fin.sum_univ_two]

private theorem pulse_heat (m : Bool) (a : ℝ) : (pulse m a).heat = 3*a^2 / 8 := by
  rw [Episode.heat_eq, pulse_initial, pulse_terminal, potential_state, potential_state]
  ring

private theorem first_terminal : (pulse false 2).terminal = state 1 := by
  rw [pulse_terminal]
  norm_num

private def resetWithSplit (rates : Fin 2 → ℝ) (nonnegative : ∀ e, 0 ≤ rates e)
    (sum : rates 0 + rates 1 = 2) : Reset modes (pulse false 2).terminal (pulse true (1/2)).initial where
  rates := rates
  rates_nonnegative := nonnegative
  duration := halfLife 1
  duration_pos := halfLife_pos zero_lt_one
  voltage := path 1 1
  evolves := path_evolves rates 1 1 (by rw [sum, mul_one])
  starts_at := (path_initial 1 1).trans first_terminal.symm
  ends_at := (path_terminal one_ne_zero 1).trans (pulse_initial true (1/2)).symm

def balancedReset : Reset modes (pulse false 2).terminal (pulse true (1/2)).initial :=
  resetWithSplit (fun _ => 1) (fun _ => zero_le_one) (by norm_num)

def skewedReset : Reset modes (pulse false 2).terminal (pulse true (1/2)).initial :=
  resetWithSplit ![3/2, 1/2] (by intro e; fin_cases e <;> norm_num) (by norm_num)

private theorem reset_total (r : Reset modes (pulse false 2).terminal (pulse true (1/2)).initial) :
    r.totalHeat = 3/4 := by
  rw [r.totalHeat_eq_energyDrop, energyDrop, first_terminal, pulse_initial, energy_state, energy_state]
  norm_num

private theorem balanced_exact : balancedReset.WitnessExact :=
  (form_iff (fun _ => 1)).mpr rfl

private theorem skewed_inexact : ¬ skewedReset.WitnessExact := by
  intro checked
  have sameRates := (form_iff ![3/2, 1/2]).mp checked
  norm_num at sameRates

private theorem switch_witness_drop :
    witnessDrop modes (pulse false 2).terminal (pulse true (1/2)).initial = 3/8 := by
  rw [witnessDrop, first_terminal, pulse_initial, potential_state, potential_state]
  norm_num

private theorem balanced_marked : balancedReset.markedHeat = 3/8 :=
  (balancedReset.markedHeat_eq_of_witnessExact balanced_exact).trans switch_witness_drop

private theorem skewed_marked : skewedReset.markedHeat = 9/16 := by
  have proportional : skewedReset.markedHeat = (3/2) * balancedReset.markedHeat := by
    change (∫ t in 0..halfLife 1, (3/2) * (graph.incidence 0 ⬝ᵥ path 1 1 t)^2) =
      (3/2) * ∫ t in 0..halfLife 1, 1 * (graph.incidence 0 ⬝ᵥ path 1 1 t)^2
    rw [intervalIntegral.integral_const_mul]
    simp only [one_mul]
  rw [proportional, balanced_marked]
  norm_num

/-- The two resets realize the same nonzero endpoint pair with the same
generator, trajectory, positive duration, and total heat. Their marked
heats differ, and the registered form certifies the balanced split. -/
theorem parallel_reset_controls :
    (pulse false 2).terminal = state 1 ∧ (pulse true (1/2)).initial = state (1/2) ∧
    modes.graph.laplacian balancedReset.rates = modes.graph.laplacian skewedReset.rates ∧
    balancedReset.voltage = skewedReset.voltage ∧
    balancedReset.duration = Real.log 2 / 4 ∧ skewedReset.duration = balancedReset.duration ∧
    0 < balancedReset.duration ∧ 0 < skewedReset.duration ∧
    balancedReset.totalHeat = 3/4 ∧ skewedReset.totalHeat = 3/4 ∧
    witnessDrop modes (pulse false 2).terminal (pulse true (1/2)).initial = 3/8 ∧
    balancedReset.markedHeat = 3/8 ∧ skewedReset.markedHeat = 9/16 ∧
    balancedReset.WitnessExact ∧ ¬ skewedReset.WitnessExact := by
  refine ⟨first_terminal, pulse_initial _ _, ?_, rfl, ?_, rfl, balancedReset.duration_pos,
    skewedReset.duration_pos, reset_total _, reset_total _, switch_witness_drop, balanced_marked,
    skewed_marked, balanced_exact, skewed_inexact⟩
  · change graph.laplacian (fun _ => 1) = graph.laplacian ![3/2, 1/2]
    rw [lap_eq, lap_eq]
    norm_num
  · change halfLife 1 = Real.log 2 / 4
    norm_num [halfLife]

def switched : Schedule modes := (Schedule.single (pulse false 2)).snoc (pulse true (1/2))

def completed (r : Reset modes (pulse false 2).terminal (pulse true (1/2)).initial) :
    Processes switched := .snoc (.single (pulse false 2)) (pulse true (1/2)) r

/-- Both resets join the same two positive-duration source-free episodes.
Changing just the reset conductance split changes the combined marked
heat from the witness endpoint drop `63/32` to `69/32`. -/
theorem switched_reset_controls :
    (pulse false 2).mode ≠ (pulse true (1/2)).mode ∧
    modes.rates (pulse false 2).mode ≠ modes.rates (pulse true (1/2)).mode ∧
    0 < (pulse false 2).duration ∧ 0 < (pulse true (1/2)).duration ∧
    switched.heat = 51/32 ∧ witnessDrop modes switched.initial switched.terminal = 63/32 ∧
    (completed balancedReset).markedHeat = 63/32 ∧ (completed skewedReset).markedHeat = 69/32 ∧
    (completed balancedReset).discrepancy = 0 ∧ (completed skewedReset).discrepancy = 3/16 := by
  have ratesDiffer : modes.rates (pulse false 2).mode ≠ modes.rates (pulse true (1/2)).mode := by
    intro sameRates
    have marked := congrFun sameRates 0
    norm_num [modes, pulse, modeRate] at marked
  have episodesHeat : switched.heat = 51/32 := by
    norm_num [switched, Schedule.heat, pulse_heat]
  have endpoint : witnessDrop modes switched.initial switched.terminal = 63/32 := by
    norm_num [switched, Schedule.initial, Schedule.terminal, witnessDrop, pulse_initial, pulse_terminal,
      potential_state]
  refine ⟨Bool.false_ne_true, ratesDiffer, (pulse false 2).duration_pos, (pulse true (1/2)).duration_pos,
    episodesHeat, endpoint, ?_, ?_, ?_, ?_⟩
  · change switched.heat + (0 + balancedReset.markedHeat) = 63/32
    rw [episodesHeat, balanced_marked]
    norm_num
  · change switched.heat + (0 + skewedReset.markedHeat) = 69/32
    rw [episodesHeat, skewed_marked]
    norm_num
  · change 0 + (balancedReset.markedHeat - witnessDrop modes (pulse false 2).terminal
      (pulse true (1/2)).initial) = 0
    rw [balanced_marked, switch_witness_drop, sub_self, add_zero]
  · change 0 + (skewedReset.markedHeat - witnessDrop modes (pulse false 2).terminal
      (pulse true (1/2)).initial) = 3/16
    rw [skewed_marked, switch_witness_drop]
    norm_num

end
end Max.ContactHeatRCReset.Controls

/-- info: 'Max.ContactHeatRCReset.Controls.parallel_contacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatRCReset.Controls.parallel_contacts

/-- info: 'Max.ContactHeatRCReset.Controls.parallel_reset_controls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatRCReset.Controls.parallel_reset_controls

/-- info: 'Max.ContactHeatRCReset.Controls.switched_reset_controls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatRCReset.Controls.switched_reset_controls
