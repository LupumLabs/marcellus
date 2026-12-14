import Max.Contact.ContactHeatPath

/-! # Marked contact heat over a finite schedule

Every episode uses the same contact graph, capacitances, named contact, and
quadratic witness. Episode clocks start at zero. The schedule records every
interval integral and the signed change of the uncentered charge potential
at each switch. Voltage continuity is a separate condition on successive episodes.
-/

namespace Max.ContactHeatSchedule

open Max.ContactHeatRC Matrix

set_option autoImplicit false

/-- One symmetric witness satisfies the marked-contact equation for every
declared positive rate mode on the same capacitor network. -/
structure CheckedModes (N E M : Type*) [Fintype N] [DecidableEq N] [Fintype E] [Fintype M] where
  graph : Contacts N E
  capacity : N → ℝ
  capacity_pos : ∀ i, 0 < capacity i
  marked : E
  witness : Matrix N N ℝ
  witness_symmetric : witness.transpose = witness
  rates : M → E → ℝ
  rates_pos : ∀ m e, 0 < rates m e
  form : ∀ m, ExactForm (graph.laplacian (rates m)) capacity witness
    (rates m marked) (graph.incidence marked)

variable {N E M : Type*} [Fintype N] [DecidableEq N] [Fintype E] [Fintype M]

/-- The witness quadratic form evaluated on the uncentered charges `qᵢ = cᵢ vᵢ`.
Within each source-free episode total charge is conserved. A switch between
different total charges can change this potential even between uniform
voltages, where the marked power is zero. -/
noncomputable abbrev CheckedModes.uncenteredPotential (family : CheckedModes N E M) :=
  ContactHeatRC.potential family.capacity family.witness

theorem CheckedModes.mode_integral (family : CheckedModes N E M) (m : M) {v : ℝ → N → ℝ}
    (evolves : Follows family.capacity (family.graph.laplacian (family.rates m)) v) (s t : ℝ) :
    ∫ u in s..t, family.rates m family.marked * (family.graph.incidence family.marked ⬝ᵥ v u) ^ 2 =
      family.uncenteredPotential (v s) - family.uncenteredPotential (v t) :=
  exact_integral family.capacity_pos (family.graph.laplacian_transpose _) (family.form m) evolves s t

/-- A positive-duration episode follows its registered mode on its local
clock. The finite heat integral uses the interval from zero to `duration`. -/
structure Episode (family : CheckedModes N E M) where
  mode : M
  duration : ℝ
  duration_pos : 0 < duration
  voltage : ℝ → N → ℝ
  evolves : Follows family.capacity (family.graph.laplacian (family.rates mode)) voltage

variable {family : CheckedModes N E M}

def Episode.initial (e : Episode family) : N → ℝ := e.voltage 0

def Episode.terminal (e : Episode family) : N → ℝ := e.voltage e.duration

noncomputable def Episode.heat (e : Episode family) : ℝ :=
  ∫ u in 0..e.duration, family.rates e.mode family.marked *
    (family.graph.incidence family.marked ⬝ᵥ e.voltage u) ^ 2

theorem Episode.heat_eq (e : Episode family) :
    e.heat = family.uncenteredPotential e.initial - family.uncenteredPotential e.terminal :=
  family.mode_integral e.mode e.evolves 0 e.duration

/-- A nonempty finite schedule, extended at its chronological end. -/
inductive Schedule (family : CheckedModes N E M) where
  | single (episode : Episode family)
  | snoc (earlier : Schedule family) (episode : Episode family)

namespace Schedule

def initial : Schedule family → N → ℝ
  | .single e => e.initial
  | .snoc earlier _ => earlier.initial

def terminal : Schedule family → N → ℝ
  | .single e => e.terminal
  | .snoc _ e => e.terminal

/-- Sum of the actual marked power integrals in the declared episodes. -/
noncomputable def heat : Schedule family → ℝ
  | .single e => e.heat
  | .snoc earlier e => earlier.heat + e.heat

/-- Each summand is the uncentered potential immediately after the switch
minus its value immediately before the switch. -/
noncomputable def jumpSum : Schedule family → ℝ
  | .single _ => 0
  | .snoc earlier e => earlier.jumpSum +
      (family.uncenteredPotential e.initial - family.uncenteredPotential earlier.terminal)

/-- All voltage coordinates agree at every switch. -/
def VoltageMatched : Schedule family → Prop
  | .single _ => True
  | .snoc earlier e => earlier.VoltageMatched ∧ earlier.terminal = e.initial

/-- The uncentered marked-contact witness potential agrees at each switch. -/
def PotentialMatched : Schedule family → Prop
  | .single _ => True
  | .snoc earlier e => earlier.PotentialMatched ∧
      family.uncenteredPotential earlier.terminal = family.uncenteredPotential e.initial

/-- The sum of the marked heat integrals equals the endpoint potential drop
plus signed accounting corrections for mismatches between switch states. -/
theorem heat_balance (s : Schedule family) :
    s.heat = family.uncenteredPotential s.initial - family.uncenteredPotential s.terminal + s.jumpSum := by
  induction s with
  | single e => simpa only [heat, initial, terminal, jumpSum, add_zero] using e.heat_eq
  | snoc earlier e ih =>
    simp only [heat, initial, terminal, jumpSum, ih, e.heat_eq]
    ring

/-- The endpoint formula holds precisely when the signed jumps sum to zero. -/
theorem endpoint_iff (s : Schedule family) :
    s.heat = family.uncenteredPotential s.initial - family.uncenteredPotential s.terminal ↔ s.jumpSum = 0 := by
  rw [s.heat_balance]
  exact add_eq_left

theorem VoltageMatched.potentialMatched {s : Schedule family} (matched : s.VoltageMatched) :
    s.PotentialMatched := by
  induction s with
  | single _ => trivial
  | snoc earlier e ih => exact ⟨ih matched.1, congrArg family.uncenteredPotential matched.2⟩

theorem PotentialMatched.jumpSum_zero {s : Schedule family} (matched : s.PotentialMatched) :
    s.jumpSum = 0 := by
  induction s with
  | single _ => rfl
  | snoc earlier e ih =>
    rw [jumpSum, ih matched.1, matched.2, sub_self, add_zero]

theorem heat_of_potentialMatched {s : Schedule family} (matched : s.PotentialMatched) :
    s.heat = family.uncenteredPotential s.initial - family.uncenteredPotential s.terminal :=
  s.endpoint_iff.mpr matched.jumpSum_zero

/-- Matching every voltage gives the endpoint formula on a continuous
physical schedule. Potential matching or cancellation alone accounts for
the scalar integral and places fewer constraints on the voltage data. -/
theorem heat_of_voltageMatched {s : Schedule family} (matched : s.VoltageMatched) :
    s.heat = family.uncenteredPotential s.initial - family.uncenteredPotential s.terminal :=
  heat_of_potentialMatched matched.potentialMatched

end Schedule

namespace FourCapacitors

/-! Contacts `01`, `02`, and `12` have unit conductance. Contact `23` has
conductance one or two. All capacitances are `3/2` and the named contact is
`01`. In the voltage mode `(a, -a, 0, 0)` the stored potential is `a²`. -/

noncomputable section

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

private def graph : Contacts (Fin 4) (Fin 4) := ⟨![0, 0, 1, 2], ![1, 2, 2, 3]⟩
private def rates (remote : ℝ) : Fin 4 → ℝ := ![1, 1, 1, remote]
private def capacity : Fin 4 → ℝ := fun _ => 3 / 2
private def witness : Matrix (Fin 4) (Fin 4) ℝ := (1/9 : ℝ) •
  !![1,-1,0,0; -1,1,0,0; 0,0,0,0; 0,0,0,0]

private def lap (remote : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2,-1,-1,0; -1,2,-1,0; -1,-1,2+remote,-remote; 0,0,-remote,remote]

private theorem lap_eq (remote : ℝ) : graph.laplacian (rates remote) = lap remote := by
  have incidence : graph.incidence = !![(1:ℝ),-1,0,0; 1,0,-1,0; 0,1,-1,0; 0,0,1,-1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [graph, Contacts.incidence, Fin.ext_iff]
  ext i j
  rw [Contacts.laplacian_entries]
  simp only [incidence, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> norm_num [rates, lap]

private theorem form (remote : ℝ) :
    ExactForm (graph.laplacian (rates remote)) capacity witness 1 (graph.incidence 0) := by
  rw [ExactForm, lap_eq]
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.mul_assoc (diagonal capacity),
    Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four, capacity, witness, lap, graph, Contacts.incidence,
      Fin.ext_iff, vecMulVec_apply]

/-- The same marked-contact witness applies in both modes. -/
def modes : CheckedModes (Fin 4) (Fin 4) Bool where
  graph := graph
  capacity := capacity
  capacity_pos := fun _ => by norm_num [capacity]
  marked := 0
  witness := witness
  witness_symmetric := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  rates m := rates (if m then 2 else 1)
  rates_pos := by intro m e; cases m <;> fin_cases e <;> norm_num [rates]
  form m := form (if m then 2 else 1)

theorem rates_not_proportional : ¬ ∃ k : ℝ, ∀ e, modes.rates true e = k * modes.rates false e := by
  rintro ⟨k, h⟩
  have named := h 0
  have remote := h 3
  norm_num [modes, rates] at named remote
  linarith

private def voltages (a : ℝ) : Fin 4 → ℝ := ![a, -a, 0, 0]

private theorem action (remote a : ℝ) :
    graph.laplacian (rates remote) *ᵥ voltages a = voltages (3*a) := by
  rw [lap_eq]
  funext i
  fin_cases i <;> norm_num [lap, voltages, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

private theorem potential_voltage (a : ℝ) : modes.uncenteredPotential (voltages a) = a ^ 2 := by
  norm_num [CheckedModes.uncenteredPotential, ContactHeatRC.potential, modes, capacity, witness, voltages,
    Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.diagonal]
  ring

open Max.ContactHeatPath (firstGap logarithmic_delay)

private theorem evolves (m : Bool) (a : ℝ) :
    Follows modes.capacity (modes.graph.laplacian (modes.rates m)) (fun t => voltages (a*firstGap t)) := by
  intro t i
  have gap : HasDerivAt firstGap (-2 * firstGap t) t := by
    change HasDerivAt (fun s : ℝ => Real.exp (-2*s)) (-2*Real.exp (-2*t)) t
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
  have pulseRate := gap.const_mul a
  change HasDerivAt (fun s => voltages (a*firstGap s) i)
    (-((graph.laplacian (rates _) *ᵥ voltages (a*firstGap t)) i) / (3/2)) t
  rw [action]
  fin_cases i
  · change HasDerivAt (fun s => a * firstGap s) (-(3*(a*firstGap t)) / (3/2)) t
    rw [show -(3*(a*firstGap t)) / (3/2) = a*(-2*firstGap t) by ring]
    exact pulseRate
  · change HasDerivAt (fun s => -(a * firstGap s)) (-(-(3*(a*firstGap t))) / (3/2)) t
    rw [show -(-(3*(a*firstGap t))) / (3/2) = -(a*(-2*firstGap t)) by ring]
    exact pulseRate.neg
  · simpa [voltages] using hasDerivAt_const t (0 : ℝ)
  · simpa [voltages] using hasDerivAt_const t (0 : ℝ)

/-- During one positive half-life the initial voltage amplitude halves. -/
def pulse (m : Bool) (a : ℝ) : Episode modes where
  mode := m
  duration := Real.log 2 / 2
  duration_pos := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  voltage t := voltages (a * firstGap t)
  evolves := evolves m a

private theorem pulse_initial (m : Bool) (a : ℝ) : (pulse m a).initial = voltages a := by
  simp [Episode.initial, pulse, firstGap]

private theorem pulse_terminal (m : Bool) (a : ℝ) : (pulse m a).terminal = voltages (a/2) := by
  change voltages (a * firstGap (Real.log 2 / 2)) = voltages (a/2)
  rw [logarithmic_delay, mul_one_div]

private theorem pulse_heat (m : Bool) (a : ℝ) : (pulse m a).heat = 3*a^2/4 := by
  rw [Episode.heat_eq, pulse_initial, pulse_terminal, potential_voltage, potential_voltage]
  ring

/-- Two positive-duration episodes in different rate modes. The caller
supplies each episode's starting voltage amplitude. -/
def switched (a b : ℝ) : Schedule modes := (Schedule.single (pulse false a)).snoc (pulse true b)

private theorem switched_voltage_iff (a b : ℝ) : (switched a b).VoltageMatched ↔ a/2 = b := by
  simp only [switched, Schedule.VoltageMatched, Schedule.terminal, true_and, pulse_terminal, pulse_initial]
  exact ⟨fun h => congrFun h 0, congrArg voltages⟩

/-- Both schedules have actual heat `3/4`. Putting the nonzero pulse second
adds one unit of potential at the switch. Putting it first removes `1/4`. -/
theorem signed_jump_controls :
    (switched 0 1).heat = 3/4 ∧ (switched 0 1).jumpSum = 1 ∧
    modes.uncenteredPotential (switched 0 1).initial - modes.uncenteredPotential (switched 0 1).terminal = -1/4 ∧
    ¬ (switched 0 1).VoltageMatched ∧
    (switched 1 0).heat = 3/4 ∧ (switched 1 0).jumpSum = -1/4 ∧
    modes.uncenteredPotential (switched 1 0).initial - modes.uncenteredPotential (switched 1 0).terminal = 1 ∧
    ¬ (switched 1 0).VoltageMatched := by
  simp only [switched_voltage_iff]
  simp only [switched, Schedule.heat, Schedule.jumpSum, Schedule.initial,
    Schedule.terminal, pulse_heat, pulse_initial, pulse_terminal, potential_voltage]
  norm_num

/-- Starting the second mode from the first mode's terminal voltage gives
a continuous switch and the exact heat `15/16`. -/
theorem voltage_matched_switch :
    (switched 1 (1/2)).VoltageMatched ∧ (switched 1 (1/2)).jumpSum = 0 ∧
    (switched 1 (1/2)).heat = 15/16 := by
  simp only [switched_voltage_iff]
  simp only [switched, Schedule.terminal, Schedule.jumpSum, Schedule.heat, pulse_heat,
    pulse_initial, pulse_terminal, potential_voltage]
  norm_num

/-- Reversing the sign of the nonzero terminal voltages leaves the switch
potential unchanged. The joined heat sum still has its endpoint value. -/
theorem potential_neutral_switch :
    (switched 1 (-1/2)).PotentialMatched ∧ ¬ (switched 1 (-1/2)).VoltageMatched ∧
    (switched 1 (-1/2)).jumpSum = 0 ∧ (switched 1 (-1/2)).heat = 15/16 := by
  simp only [switched_voltage_iff]
  simp only [switched, Schedule.PotentialMatched, Schedule.terminal,
    Schedule.jumpSum, Schedule.heat, pulse_heat, pulse_initial, pulse_terminal, potential_voltage]
  norm_num

/-- A downward jump of one followed by an upward jump of one cancels in
the sum, even though the potential changes at both switches. -/
theorem cancelling_switches :
    let middle := switched 2 0
    let all := middle.snoc (pulse false 1)
    middle.jumpSum = -1 ∧ all.jumpSum = 0 ∧ ¬ all.PotentialMatched ∧ all.heat = 15/4 := by
  dsimp only
  simp only [switched, Schedule.jumpSum, Schedule.terminal, Schedule.PotentialMatched, Schedule.heat,
    pulse_initial, pulse_terminal, potential_voltage, pulse_heat]
  norm_num

end
end FourCapacitors

namespace TwoCapacitors

private def graph : Contacts (Fin 2) (Fin 1) := ⟨fun _ => 0, fun _ => 1⟩
private noncomputable def witness : Matrix (Fin 2) (Fin 2) ℝ := (1/4 : ℝ) • !![5,3; 3,5]

private theorem form (r : ℝ) : ExactForm (graph.laplacian (fun _ => r)) (fun _ => 1)
    witness r (graph.incidence 0) := by
  have lap : graph.laplacian (fun _ => r) = !![r,-r; -r,r] := by
    ext i j
    rw [Contacts.laplacian_entries]
    fin_cases i <;> fin_cases j <;> simp [graph, Contacts.incidence]
  rw [ExactForm, lap, show diagonal (fun _ : Fin 2 => (1 : ℝ)) = 1 from rfl, one_mul, mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [witness, graph, Contacts.incidence, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec_apply] <;> ring

private noncomputable def modes : CheckedModes (Fin 2) (Fin 1) Bool where
  graph := graph
  capacity _ := 1
  capacity_pos _ := zero_lt_one
  marked := 0
  witness := witness
  witness_symmetric := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  rates m _ := if m then 2 else 1
  rates_pos m _ := by cases m <;> norm_num
  form m := form (if m then 2 else 1)

private noncomputable def uniformEpisode (m : Bool) (level : ℝ) : Episode modes where
  mode := m
  duration := 1
  duration_pos := zero_lt_one
  voltage _ _ := level
  evolves := by
    intro t i
    change HasDerivAt (fun _ => level) (-((graph.laplacian (modes.rates m) *ᵥ (fun _ => level)) i) / 1) t
    rw [graph.laplacian_constant]
    simpa using hasDerivAt_const t level

private theorem uniform_potential (level : ℝ) : modes.uncenteredPotential (fun _ => level) = 4 * level ^ 2 := by
  norm_num [CheckedModes.uncenteredPotential, ContactHeatRC.potential, modes, witness, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, diagonal]
  ring

private theorem centered_uniform (level : ℝ) : centered modes.capacity (fun _ => level) = fun _ => 0 := by
  funext i
  simp [centered, mean, modes]

/-- A uniform voltage switch changes total charge. Both episodes have zero
marked heat and zero centered potential. Their uncentered jump is four. -/
theorem uniform_charge_switch :
    ∃ (family : CheckedModes (Fin 2) (Fin 1) Bool) (before after : Episode family),
      family.graph.tail family.marked = 0 ∧ family.graph.head family.marked = 1 ∧
      family.capacity = (fun _ => 1) ∧ family.witness = (1/4 : ℝ) • !![5,3; 3,5] ∧
      family.rates before.mode family.marked = 1 ∧ family.rates after.mode family.marked = 2 ∧
      before.voltage = (fun _ _ => 0) ∧ after.voltage = (fun _ _ => 1) ∧
      let s := (Schedule.single before).snoc after
      before.heat = 0 ∧ after.heat = 0 ∧ s.heat = 0 ∧ s.jumpSum = 4 ∧ ¬ s.VoltageMatched ∧
      family.uncenteredPotential s.initial = 0 ∧ family.uncenteredPotential s.terminal = 4 ∧
      family.uncenteredPotential (centered family.capacity s.initial) = 0 ∧
      family.uncenteredPotential (centered family.capacity s.terminal) = 0 := by
  refine ⟨modes, uniformEpisode false 0, uniformEpisode true 1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have different : (fun _ : Fin 2 => (0 : ℝ)) ≠ (fun _ => 1) := fun h => zero_ne_one (congrFun h 0)
  dsimp only
  simp only [Schedule.heat, Schedule.jumpSum, Schedule.initial, Schedule.terminal, Schedule.VoltageMatched,
    Episode.heat_eq, Episode.initial, Episode.terminal, uniformEpisode, centered_uniform, uniform_potential]
  norm_num [different]

end TwoCapacitors

end Max.ContactHeatSchedule

/-- info: 'Max.ContactHeatSchedule.CheckedModes.mode_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatSchedule.CheckedModes.mode_integral

/-- info: 'Max.ContactHeatSchedule.Schedule.heat_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatSchedule.Schedule.heat_balance

/-- info: 'Max.ContactHeatSchedule.Schedule.endpoint_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatSchedule.Schedule.endpoint_iff

/-- info: 'Max.ContactHeatSchedule.Schedule.heat_of_potentialMatched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatSchedule.Schedule.heat_of_potentialMatched

/-- info: 'Max.ContactHeatSchedule.Schedule.heat_of_voltageMatched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatSchedule.Schedule.heat_of_voltageMatched

/-- info: 'Max.ContactHeatSchedule.FourCapacitors.rates_not_proportional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatSchedule.FourCapacitors.rates_not_proportional

/-- info: 'Max.ContactHeatSchedule.FourCapacitors.signed_jump_controls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatSchedule.FourCapacitors.signed_jump_controls

/-- info: 'Max.ContactHeatSchedule.FourCapacitors.voltage_matched_switch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatSchedule.FourCapacitors.voltage_matched_switch

/-- info: 'Max.ContactHeatSchedule.FourCapacitors.potential_neutral_switch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatSchedule.FourCapacitors.potential_neutral_switch

/-- info: 'Max.ContactHeatSchedule.FourCapacitors.cancelling_switches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatSchedule.FourCapacitors.cancelling_switches

/-- info: 'Max.ContactHeatSchedule.TwoCapacitors.uniform_charge_switch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ContactHeatSchedule.TwoCapacitors.uniform_charge_switch
