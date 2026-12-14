import Max.Heat.ResistancePatchAdmission
import Max.Heat.SteadyResistancePatch

/-! The exact old circuit and unit-drive solves represented by an admitted native preparation. -/

namespace Max.ResistancePatchCircuit

open Aeneas Aeneas.Std
open MaxResistancePatchSource.resistance_patch
open ResistancePatchAdmission
open CurrentCertificate (Circuit Node finiteSum)
open SteadyResistanceUpdate (unitDrive unitVoltage unitResponse)
open scoped BigOperators

set_option autoImplicit false

variable {p : PreparedResistancePatch} {cells electrodes : Usize} {words : Slice U64}

def conductanceScale (p : PreparedResistancePatch) : ℤ := 2 ^ p.load.conductance_fraction_bits.val

def voltageScale (p : PreparedResistancePatch) : ℤ := p.load.voltage_denominator.val

def currentScale (p : PreparedResistancePatch) : ℤ := conductanceScale p * voltageScale p

theorem conductanceScale_pos (p : PreparedResistancePatch) : 0 < conductanceScale p :=
  pow_pos (by decide) _

theorem voltageScale_pos (h : Admitted p cells electrodes words) : 0 < voltageScale p := by
  unfold voltageScale
  exact_mod_cast h.denominator_pos

theorem currentScale_pos (h : Admitted p cells electrodes words) : 0 < currentScale p :=
  mul_pos (conductanceScale_pos p) (voltageScale_pos h)

def decodeNode (n : MaxResistancePatchSource.circuit.Node) (h : NodeInBounds cells electrodes n) :
    Node cells.val electrodes.val :=
  match n with
  | .Cell i => .cell ⟨i.val, h⟩
  | .Electrode i => .electrode ⟨i.val, h⟩

/-- Face directions, conductances, prescribed voltages and inflows all come from the preparation. -/
def circuit (h : Admitted p cells electrodes words) :
    Circuit cells.val electrodes.val p.faces.length where
  tail f := decodeNode _ (h.face_tail f)
  head f := decodeNode _ (h.face_head f)
  conductance f := ((u32At p.load.conductance_numerators f.val).val : ℚ) / conductanceScale p
  conductance_pos f := div_pos (by exact_mod_cast h.conductance_pos f)
    (by exact_mod_cast conductanceScale_pos p)
  electrodePotential v := ((i32At p.load.electrode_potential v.val).val : ℚ) / voltageScale p
  motionalVoltage f := ((i32At p.load.motional_voltage f.val).val : ℚ) / voltageScale p
  portInflow v := ((i64At p.load.port_inflow v.val).val : ℚ) / currentScale p

abbrev index (h : Admitted p cells electrodes words) := unitIndex p h

def base (p : PreparedResistancePatch) (v : Fin cells.val) : ℚ :=
  ((i32At p.load.base_potential v.val).val : ℚ) / voltageScale p

def increment (p : PreparedResistancePatch) (i : Fin p.units.face_ids.length) (v : Fin cells.val) : ℚ :=
  ((unitDelta p i v.val).val : ℚ) / voltageScale p

def column (p : PreparedResistancePatch) (i : Fin p.units.face_ids.length) (v : Fin cells.val) : ℚ :=
  base p v + increment p i v

private def terminal {n m : Nat} (cell : Fin n → ℚ) (electrode : Fin m → ℚ) : Node n m → ℚ
  | .cell v => cell v
  | .electrode v => electrode v

private theorem replay_terminal {n m s : Nat} (c : Circuit n m s) (v : Fin n → ℚ) (f : Fin s) :
    c.replay v f = c.conductance f *
      (terminal v c.electrodePotential (c.tail f) - terminal v c.electrodePotential (c.head f) +
        c.motionalVoltage f) := by
  unfold Circuit.replay Circuit.gradient Circuit.offset
  cases c.tail f <;> cases c.head f <;> dsimp! [terminal] <;> ring

private theorem response_terminal {n m s : Nat} (c : Circuit n m s) (e : Fin s)
    (b d : Fin n → ℚ) (f : Fin s) :
    unitResponse c e b (b + d) f = c.conductance f *
      (terminal d 0 (c.tail f) - terminal d 0 (c.head f) + unitVoltage e f) := by
  apply mul_left_cancel₀ (ne_of_gt (SteadyResistanceUpdate.resistance_pos c f))
  rw [SteadyResistanceUpdate.resistance_mul_unitResponse, add_sub_cancel_left,
    ← mul_assoc, SteadyResistanceUpdate.resistance, inv_mul_cancel₀ (ne_of_gt (c.conductance_pos f)),
    one_mul]
  unfold Circuit.gradient
  cases c.tail f <;> cases c.head f <;> rfl

private theorem base_terminal (h : Admitted p cells electrodes words)
    (n : MaxResistancePatchSource.circuit.Node) (hn : NodeInBounds cells electrodes n) :
    terminal (base p) (circuit h).electrodePotential (decodeNode n hn) =
      (nodePotential p.load n : ℚ) / voltageScale p := by cases n <;> rfl

private theorem increment_terminal (i : Fin p.units.face_ids.length)
    (n : MaxResistancePatchSource.circuit.Node) (hn : NodeInBounds cells electrodes n) :
    terminal (increment p i) 0 (decodeNode n hn) =
      (unitNodePotential p i n : ℚ) / voltageScale p := by
  cases n
  · rfl
  · change 0 = ((0 : ℤ) : ℚ) / voltageScale p
    simp

/-- The captured numerator, including electrode and motional voltage, is the original face replay. -/
theorem base_replay (h : Admitted p cells electrodes words) (f : Fin p.faces.length) :
    (circuit h).replay (base p) f = (baseCurrentNumerator p f : ℚ) / currentScale p := by
  rw [replay_terminal]
  change _ * (terminal _ _ (decodeNode _ (h.face_tail f)) -
    terminal _ _ (decodeNode _ (h.face_head f)) + _) = _
  rw [base_terminal, base_terminal]
  simp only [circuit, currentScale, baseCurrentNumerator, currentNumerator]
  push_cast
  ring

/-- Homogeneous response currents include the positive unit voltage on their own original face. -/
theorem unit_response (h : Admitted p cells electrodes words) (i : Fin p.units.face_ids.length)
    (f : Fin p.faces.length) :
    unitResponse (circuit h) (index h i) (base p) (column p i) f =
      (unitCurrentNumerator p i f : ℚ) / currentScale p := by
  change unitResponse _ _ _ (base p + increment p i) _ = _
  rw [response_terminal]
  change _ * (terminal _ _ (decodeNode _ (h.face_tail f)) -
    terminal _ _ (decodeNode _ (h.face_head f)) + _) = _
  rw [increment_terminal, increment_terminal]
  have same : f = index h i ↔ f.val = (unitFace p i).val := Fin.ext_iff
  have nz : (voltageScale p : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (voltageScale_pos h)
  simp only [circuit, unitVoltage, same, unitCurrentNumerator_apply, currentScale]
  split
  all_goals
    push_cast
    simp only [voltageScale, Int.cast_natCast] at *
    field_simp
  all_goals ring

private theorem node_incidence (v : Fin cells.val)
    (n : MaxResistancePatchSource.circuit.Node) (hn : NodeInBounds cells electrodes n) :
    (if decodeNode n hn = .cell v then (1 : ℚ) else 0) = (nodeIncidence n v.val : ℚ) := by
  cases n <;> simp [decodeNode, nodeIncidence, Fin.ext_iff, apply_ite]

private theorem outflow_scaled (h : Admitted p cells electrodes words)
    (j : Fin p.faces.length → ℤ) (v : Fin cells.val) :
    (circuit h).outflow (fun f => (j f : ℚ) / currentScale p) v =
      (rowBalance p j v.val : ℚ) / currentScale p := by
  have incidence (f : Fin p.faces.length) : (circuit h).incidence v f =
      (nodeIncidence (faceAt p f).tail v.val : ℚ) - (nodeIncidence (faceAt p f).head v.val : ℚ) := by
    change (if decodeNode _ (h.face_tail f) = .cell v then _ else _) -
      (if decodeNode _ (h.face_head f) = .cell v then _ else _) = _
    rw [node_incidence, node_incidence]
  simp only [Circuit.outflow, finiteSum, List.sum_ofFn, incidence, rowBalance, Int.cast_sum,
    Int.cast_sub, Int.cast_mul, div_eq_mul_inv, Finset.sum_mul, mul_assoc]

theorem base_steady (h : Admitted p cells electrodes words) : (circuit h).Steady (base p) := by
  intro v
  rw [funext (base_replay h), outflow_scaled, h.base v]
  rfl

theorem column_steady (h : Admitted p cells electrodes words) (i : Fin p.units.face_ids.length) :
    (unitDrive (circuit h) (index h i)).Steady (column p i) := by
  intro v
  have zero := outflow_scaled h (unitCurrentNumerator p i) v
  rw [← funext (unit_response h i), h.unit i v, Int.cast_zero, zero_div] at zero
  change (circuit h).outflow
    ((unitDrive (circuit h) (index h i)).replay (column p i) - (circuit h).replay (base p)) v = 0 at zero
  rw [Circuit.outflow_sub_current, Pi.sub_apply, base_steady h v, sub_eq_zero] at zero
  exact zero

end Max.ResistancePatchCircuit

/-- info: 'Max.ResistancePatchCircuit.base_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ResistancePatchCircuit.base_replay

/-- info: 'Max.ResistancePatchCircuit.unit_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ResistancePatchCircuit.unit_response

/-- info: 'Max.ResistancePatchCircuit.base_steady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ResistancePatchCircuit.base_steady

/-- info: 'Max.ResistancePatchCircuit.column_steady' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ResistancePatchCircuit.column_steady
