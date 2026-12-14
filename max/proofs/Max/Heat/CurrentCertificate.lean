import Std

/-!
# Exact finite-circuit current certificate

The graph uses positive current from tail to head and positive ideal-port inflow into a cell.
All data and replays are exact rationals. The same conductance, electrode voltage, motional
voltage and ideal-port data define both the candidate replay and the exact steady reference.
Full feasibility checks every cell, including any gauge cell. In a floating component this
requires exact balance of the prescribed port currents. Electrodes have fixed voltage and
can supply net current. The results apply given an exact steady reference.

Finite binary64 words can denote exact rational inputs to this model. Interpreting the
Rust input words, enclosing rounded evaluation and export, and constructing a feasible
witness are separate obligations.
-/

namespace Max.CurrentCertificate

set_option autoImplicit false

/-- Exact sum over a finite ordered index set. -/
def finiteSum {n : Nat} (f : Fin n → Rat) : Rat := (List.ofFn f).sum

private theorem sum_empty (f : Fin 0 → Rat) : finiteSum f = 0 := by
  simp [finiteSum, List.ofFn_zero]

private theorem sum_succ {n : Nat} (f : Fin (n + 1) → Rat) :
    finiteSum f = f 0 + finiteSum (fun i => f i.succ) := by
  simp [finiteSum, List.ofFn_succ]

private theorem sum_zero (n : Nat) : finiteSum (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => exact sum_empty _
  | succ n ih => rw [sum_succ, ih, Rat.add_zero]

private theorem sum_add {n : Nat} (f g : Fin n → Rat) :
    finiteSum (fun i => f i + g i) = finiteSum f + finiteSum g := by
  induction n with
  | zero => simp only [sum_empty, Rat.add_zero]
  | succ n ih =>
    simp only [sum_succ, ih]
    grind

private theorem sum_sub {n : Nat} (f g : Fin n → Rat) :
    finiteSum (fun i => f i - g i) = finiteSum f - finiteSum g := by
  induction n with
  | zero => simp only [sum_empty, Rat.sub_self]
  | succ n ih =>
    simp only [sum_succ, ih]
    grind

private theorem sum_mul_left {n : Nat} (a : Rat) (f : Fin n → Rat) :
    finiteSum (fun i => a * f i) = a * finiteSum f := by
  induction n with
  | zero => simp only [sum_empty, Rat.mul_zero]
  | succ n ih => simp only [sum_succ, ih, Rat.mul_add]

private theorem sum_mul_right {n : Nat} (f : Fin n → Rat) (a : Rat) :
    finiteSum (fun i => f i * a) = finiteSum f * a := by
  simpa only [Rat.mul_comm] using sum_mul_left a f

private theorem sum_swap {n m : Nat} (f : Fin n → Fin m → Rat) :
    finiteSum (fun i => finiteSum (f i)) = finiteSum (fun j => finiteSum (fun i => f i j)) := by
  induction n with
  | zero => simp only [sum_empty, sum_zero]
  | succ n ih => simp only [sum_succ, sum_add, ih]

private theorem sum_pick {n : Nat} (f : Fin n → Rat) (i : Fin n) :
    finiteSum (fun j => if i = j then f j else 0) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [sum_succ, Ne.symm (Fin.succ_ne_zero _), sum_zero, Rat.add_zero]
    · simp [sum_succ, Fin.succ_ne_zero, ih, Rat.zero_add]

private theorem sum_nonneg {n : Nat} (f : Fin n → Rat) (h : ∀ i, 0 ≤ f i) :
    0 ≤ finiteSum f := by
  induction n with
  | zero => rw [sum_empty]; exact Rat.le_refl
  | succ n ih =>
    rw [sum_succ]
    exact Rat.add_nonneg (h 0) (ih _ (fun i => h i.succ))

private theorem term_le_sum {n : Nat} (f : Fin n → Rat) (h : ∀ i, 0 ≤ f i) (i : Fin n) :
    f i ≤ finiteSum f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [sum_succ]
    refine Fin.cases ?_ (fun j => ?_) i
    · have ht := sum_nonneg (fun j : Fin n => f j.succ) (fun j => h j.succ)
      grind
    · have h0 := h 0
      have ht := ih (fun k => f k.succ) (fun k => h k.succ) j
      grind

/-- An oriented endpoint is a free cell or a fixed-voltage electrode. -/
inductive Node (cells electrodes : Nat) where
  | cell (index : Fin cells)
  | electrode (index : Fin electrodes)
  deriving DecidableEq

/-- Membership in a selection of cells. Electrodes are outside the selection. -/
def Node.inCells {cells electrodes : Nat} (node : Node cells electrodes)
    (select : Fin cells → Bool) : Bool :=
  match node with
  | .cell v => select v
  | .electrode _ => false

/-- The ordered faces and fixed data of one exact circuit. -/
structure Circuit (cells electrodes faces : Nat) where
  tail : Fin faces → Node cells electrodes
  head : Fin faces → Node cells electrodes
  conductance : Fin faces → Rat
  conductance_pos : ∀ e, 0 < conductance e
  electrodePotential : Fin electrodes → Rat
  motionalVoltage : Fin faces → Rat
  portInflow : Fin cells → Rat

namespace Circuit

variable {cells electrodes faces : Nat} (c : Circuit cells electrodes faces)

private def cellVoltage (p : Fin cells → Rat) : Node cells electrodes → Rat
  | .cell v => p v
  | .electrode _ => 0

private def fixedVoltage (p : Fin electrodes → Rat) : Node cells electrodes → Rat
  | .cell _ => 0
  | .electrode v => p v

private def endpointCoefficient (v : Fin cells) (node : Node cells electrodes) : Rat :=
  if node = .cell v then 1 else 0

/-- One free incidence entry, +1 at a cell tail and −1 at a cell head. -/
def incidence (v : Fin cells) (e : Fin faces) : Rat :=
  endpointCoefficient v (c.tail e) - endpointCoefficient v (c.head e)

/-- Contribution of the free potentials to the oriented face drop. -/
def gradient (p : Fin cells → Rat) (e : Fin faces) : Rat :=
  cellVoltage p (c.tail e) - cellVoltage p (c.head e)

/-- Fixed voltage drop from electrodes and motion. -/
def offset (e : Fin faces) : Rat :=
  c.motionalVoltage e +
    (fixedVoltage c.electrodePotential (c.tail e) - fixedVoltage c.electrodePotential (c.head e))

/-- Exact constitutive replay `G (Aᵀ p + h)` in amperes. -/
def replay (p : Fin cells → Rat) (e : Fin faces) : Rat :=
  c.conductance e * (c.gradient p e + c.offset e)

/-- Net outward represented-face current at a cell, in amperes. -/
def outflow (i : Fin faces → Rat) (v : Fin cells) : Rat :=
  finiteSum (fun e => c.incidence v e * i e)

/-- Every original cell row balances its prescribed ideal-port inflow. -/
def Feasible (i : Fin faces → Rat) : Prop := ∀ v, c.outflow i v = c.portInflow v

/-- The constitutive replay of this potential satisfies full steady continuity. -/
def Steady (p : Fin cells → Rat) : Prop := c.Feasible (c.replay p)

private theorem endpoint_sum (p : Fin cells → Rat) (node : Node cells electrodes) :
    finiteSum (fun v => p v * endpointCoefficient v node) = cellVoltage p node := by
  cases node with
  | cell i =>
    calc
      _ = finiteSum (fun v => if i = v then p v else 0) := by
        apply congrArg finiteSum
        funext v
        by_cases h : i = v <;> simp [endpointCoefficient, h, Rat.mul_one, Rat.mul_zero]
      _ = _ := sum_pick p i
  | electrode i => simp [endpointCoefficient, cellVoltage, Rat.mul_zero, sum_zero]

/-- Free face drops are given by the transpose of the oriented free incidence. -/
theorem gradient_eq_incidence_sum (p : Fin cells → Rat) (e : Fin faces) :
    c.gradient p e = finiteSum (fun v => p v * c.incidence v e) := by
  have h (a b d : Rat) : a * (b - d) = a * b - a * d := by grind
  simp only [gradient, incidence, h, sum_sub, endpoint_sum]

/-- Finite graph Green identity, derived from the oriented endpoints. -/
theorem green (p : Fin cells → Rat) (i : Fin faces → Rat) :
    finiteSum (fun e => c.gradient p e * i e) =
      finiteSum (fun v => p v * c.outflow i v) := by
  calc
    _ = finiteSum (fun e => finiteSum (fun v => p v * (c.incidence v e * i e))) := by
      simp only [c.gradient_eq_incidence_sum, ← sum_mul_right, Rat.mul_assoc]
    _ = finiteSum (fun v => finiteSum (fun e => p v * (c.incidence v e * i e))) :=
      sum_swap _
    _ = _ := by simp only [outflow, sum_mul_left]

/-- Every floating cell set closed under incident faces has exactly balanced ideal ports. -/
theorem closedCells_portBalance {f : Fin faces → Rat} (hFlow : c.Feasible f)
    (select : Fin cells → Bool)
    (hClosed : ∀ e, (c.tail e).inCells select = (c.head e).inCells select) :
    finiteSum (fun v => if select v then c.portInflow v else 0) = 0 := by
  let p : Fin cells → Rat := fun v => if select v then 1 else 0
  have hNode (node : Node cells electrodes) :
      cellVoltage p node = if node.inCells select then 1 else 0 := by
    cases node <;> simp [cellVoltage, Node.inCells, p]
  have hDrop (e : Fin faces) : c.gradient p e = 0 := by
    simp only [gradient, hNode, hClosed e, Rat.sub_self]
  have hWork (v : Fin cells) : p v * c.outflow f v = if select v then c.portInflow v else 0 := by
    rw [hFlow v]
    simp only [p]
    split <;> simp
  have h := c.green p f
  simp only [hDrop, Rat.zero_mul, sum_zero, hWork] at h
  exact h.symm

private theorem outflow_sub (i j : Fin faces → Rat) (v : Fin cells) :
    c.outflow (fun e => i e - j e) v = c.outflow i v - c.outflow j v := by
  have h (a b d : Rat) : a * (b - d) = a * b - a * d := by grind
  simp only [outflow, h, sum_sub]

private theorem voltage_sub (p pStar : Fin cells → Rat) (node : Node cells electrodes) :
    cellVoltage (fun v => p v - pStar v) node = cellVoltage p node - cellVoltage pStar node := by
  cases node <;> simp [cellVoltage, Rat.sub_self]

/-- Shared electrode and motional offsets cancel in the replay difference. -/
theorem replay_sub (p pStar : Fin cells → Rat) (e : Fin faces) :
    c.replay p e - c.replay pStar e =
      c.conductance e * c.gradient (fun v => p v - pStar v) e := by
  simp only [replay, gradient, voltage_sub]
  grind

/-- Resistance-weighted pairing of represented currents. -/
def weightedInner (i j : Fin faces → Rat) : Rat :=
  finiteSum (fun e => i e * j e / c.conductance e)

/-- Exact Ohmic heat rate on one represented face, in watts. -/
def faceHeat (i : Fin faces → Rat) (e : Fin faces) : Rat :=
  (i e) ^ 2 / c.conductance e

/-- Sum of Ohmic heat rates, also the squared resistance norm of a current vector. -/
def heat (i : Fin faces → Rat) : Rat := finiteSum (c.faceHeat i)

theorem faceHeat_nonneg (i : Fin faces → Rat) (e : Fin faces) : 0 ≤ c.faceHeat i e := by
  rw [faceHeat, Rat.div_def]
  exact Rat.mul_nonneg Lean.Grind.OrderedRing.sq_nonneg
    (Rat.le_of_lt (Rat.inv_pos.mpr (c.conductance_pos e)))

theorem heat_nonneg (i : Fin faces → Rat) : 0 ≤ c.heat i :=
  sum_nonneg _ (c.faceHeat_nonneg i)

private theorem conductance_ne_zero (e : Fin faces) : c.conductance e ≠ 0 := by
  have hg := c.conductance_pos e
  grind

private theorem inner_replay_sub (p pStar : Fin cells → Rat) (i : Fin faces → Rat) :
    c.weightedInner (fun e => c.replay p e - c.replay pStar e) i =
      finiteSum (fun v => (p v - pStar v) * c.outflow i v) := by
  rw [← c.green (fun v => p v - pStar v) i]
  unfold weightedInner
  apply congrArg finiteSum
  funext e
  change (c.replay p e - c.replay pStar e) * i e / c.conductance e = _
  rw [c.replay_sub]
  calc
    _ = (c.gradient (fun v => p v - pStar v) e * i e) * c.conductance e / c.conductance e := by
      congr 1
      grind
    _ = _ := Rat.mul_div_cancel (c.conductance_ne_zero e)

private theorem heat_difference (i j : Fin faces → Rat) :
    c.heat i - c.heat j =
      c.heat (fun e => i e - j e) + 2 * c.weightedInner (fun e => i e - j e) j := by
  unfold heat faceHeat weightedInner
  rw [← sum_sub, ← sum_mul_left, ← sum_add]
  apply congrArg finiteSum
  funext e
  simp only [Rat.div_def]
  grind

/-- Squared resistance error of the candidate replay relative to a reference replay. -/
def currentErrorSq (p pStar : Fin cells → Rat) : Rat :=
  c.heat (fun e => c.replay p e - c.replay pStar e)

/-- Exact squared mismatch between the replay and a current witness, in watts. -/
def gap (p : Fin cells → Rat) (f : Fin faces → Rat) : Rat :=
  c.heat (fun e => c.replay p e - f e)

/-- The replay error is orthogonal to the difference of two fully feasible currents. -/
theorem feasible_orthogonality {p pStar : Fin cells → Rat} {f : Fin faces → Rat}
    (hStar : c.Steady pStar) (hFlow : c.Feasible f) :
    c.weightedInner (fun e => c.replay p e - c.replay pStar e)
      (fun e => c.replay pStar e - f e) = 0 := by
  unfold Steady Feasible at hStar
  unfold Feasible at hFlow
  rw [c.inner_replay_sub]
  simp only [c.outflow_sub, hStar, hFlow, Rat.sub_self, Rat.mul_zero, sum_zero]

/-- A fully feasible current witness gives the exact weighted hypercircle identity. -/
theorem hypercircle {p pStar : Fin cells → Rat} {f : Fin faces → Rat}
    (hStar : c.Steady pStar) (hFlow : c.Feasible f) :
    c.gap p f = c.gap pStar f + c.currentErrorSq p pStar := by
  have hd (e : Fin faces) :
      (c.replay p e - f e) - (c.replay pStar e - f e) = c.replay p e - c.replay pStar e := by
    grind
  have h := c.heat_difference (fun e => c.replay p e - f e) (fun e => c.replay pStar e - f e)
  simp only [hd, c.feasible_orthogonality (p := p) hStar hFlow, Rat.mul_zero, Rat.add_zero] at h
  change c.gap p f - c.gap pStar f = c.currentErrorSq p pStar at h
  grind

/-- The exact mismatch bounds the global squared resistance-weighted current error. -/
theorem currentError_le_gap {p pStar : Fin cells → Rat} {f : Fin faces → Rat}
    (hStar : c.Steady pStar) (hFlow : c.Feasible f) :
    c.currentErrorSq p pStar ≤ c.gap p f := by
  rw [c.hypercircle hStar hFlow]
  have h := c.heat_nonneg (fun e => c.replay pStar e - f e)
  change 0 ≤ c.gap pStar f at h
  grind

/-- A face's squared replay error in amperes squared is bounded by conductance times the gap. -/
theorem faceCurrentErrorSq_le_gap {p pStar : Fin cells → Rat} {f : Fin faces → Rat}
    (hStar : c.Steady pStar) (hFlow : c.Feasible f) (e : Fin faces) :
    (c.replay p e - c.replay pStar e) ^ 2 ≤ c.conductance e * c.gap p f := by
  let d : Fin faces → Rat := fun k => c.replay p k - c.replay pStar k
  have hTerm : c.faceHeat d e ≤ c.currentErrorSq p pStar :=
    term_le_sum _ (c.faceHeat_nonneg d) e
  have h := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hTerm (c.currentError_le_gap hStar hFlow))
    (Rat.le_of_lt (c.conductance_pos e))
  rw [faceHeat, Rat.div_mul_cancel (c.conductance_ne_zero e)] at h
  simpa only [d, Rat.mul_comm] using h

/-- Reference balance check for a supplied current witness, scanning all faces for each cell. -/
def checkFeasible (f : Fin faces → Rat) : Bool :=
  (List.ofFn (fun v : Fin cells => v)).all (fun v => decide (c.outflow f v = c.portInflow v))

theorem checkFeasible_iff (f : Fin faces → Rat) : c.checkFeasible f = true ↔ c.Feasible f := by
  simp [checkFeasible, Feasible, List.mem_ofFn]

/-- Compute the exact mismatch only when the supplied witness passes every balance row. -/
def certifyGap (p : Fin cells → Rat) (f : Fin faces → Rat) : Option Rat :=
  if c.checkFeasible f then some (c.gap p f) else none

theorem certifyGap_sound {p pStar : Fin cells → Rat} {f : Fin faces → Rat} {U : Rat}
    (hStar : c.Steady pStar) (h : c.certifyGap p f = some U) :
    c.currentErrorSq p pStar ≤ U := by
  unfold certifyGap at h
  split at h
  next hCheck =>
    cases h
    exact c.currentError_le_gap hStar ((c.checkFeasible_iff f).mp hCheck)
  next => contradiction

/-- Signed work rate of the ideal ports at the given cell potentials. -/
def portWork (p : Fin cells → Rat) : Rat := finiteSum (fun v => p v * c.portInflow v)

/-- Exact total heat bias including the signed ideal-port work of the potential difference. -/
theorem heatBias {p pStar : Fin cells → Rat} (hStar : c.Steady pStar) :
    c.heat (c.replay p) - c.heat (c.replay pStar) =
      c.currentErrorSq p pStar + 2 * c.portWork (fun v => p v - pStar v) := by
  unfold Steady Feasible at hStar
  simpa only [currentErrorSq, c.inner_replay_sub, hStar, portWork] using
    c.heat_difference (c.replay p) (c.replay pStar)

/-- With no ideal ports, exact replay heat exceeds steady heat by precisely the squared error. -/
theorem zeroPortHeatBias {p pStar : Fin cells → Rat} (hStar : c.Steady pStar)
    (hPorts : ∀ v, c.portInflow v = 0) :
    c.heat (c.replay p) - c.heat (c.replay pStar) = c.currentErrorSq p pStar := by
  simpa only [portWork, hPorts, Rat.mul_zero, sum_zero, Rat.add_zero] using c.heatBias hStar

/-- The zero-port steady heat lies between replay heat minus the gap and replay heat. -/
theorem zeroPortHeatBounds {p pStar : Fin cells → Rat} {f : Fin faces → Rat}
    (hStar : c.Steady pStar) (hFlow : c.Feasible f) (hPorts : ∀ v, c.portInflow v = 0) :
    c.heat (c.replay p) - c.gap p f ≤ c.heat (c.replay pStar) ∧
      c.heat (c.replay pStar) ≤ c.heat (c.replay p) := by
  have hBias := c.zeroPortHeatBias (p := p) hStar hPorts
  have hError := c.currentError_le_gap (p := p) hStar hFlow
  have hNonneg : 0 ≤ c.currentErrorSq p pStar := c.heat_nonneg _
  grind

/-- A separately enclosed reporting discrepancy shifts the zero-port signed heat error range. -/
theorem zeroPortReportedHeatBiasBounds {p pStar : Fin cells → Rat} {f : Fin faces → Rat}
    {reported lower upper U : Rat} (hStar : c.Steady pStar) (hFlow : c.Feasible f)
    (hPorts : ∀ v, c.portInflow v = 0) (hGap : c.gap p f ≤ U)
    (hLower : lower ≤ reported - c.heat (c.replay p))
    (hUpper : reported - c.heat (c.replay p) ≤ upper) :
    lower ≤ reported - c.heat (c.replay pStar) ∧
      reported - c.heat (c.replay pStar) ≤ upper + U := by
  have ⟨hLo, hHi⟩ := c.zeroPortHeatBounds (p := p) hStar hFlow hPorts
  grind

end Circuit

namespace Examples

private def portCircuit : Circuit 2 0 1 where
  tail := fun _ => .cell 0
  head := fun _ => .cell 1
  conductance := fun _ => 1
  conductance_pos := by intro; decide
  electrodePotential := Fin.elim0
  motionalVoltage := fun _ => 0
  portInflow := fun v => if v = 0 then 1 else -1

private def portReference (v : Fin 2) : Rat := if v = 0 then 1 else 0
private def portCandidate (v : Fin 2) : Rat := if v = 0 then 1 / 2 else 0

/--
A one-siemens resistor with balanced +1 A and −1 A ideal ports dissipates 1 W at steady
state. A replay with half the correct voltage drop gives only 1/4 W, even though the
squared current error and the gap from the feasible 1 A witness are both 1/4 W.
-/
theorem balancedPorts_canLowerReplayHeat :
    portCircuit.Steady portReference ∧
    portCircuit.certifyGap portCandidate (fun _ => 1) = some (1 / 4) ∧
    portCircuit.heat (portCircuit.replay portReference) = 1 ∧
    portCircuit.heat (portCircuit.replay portCandidate) = 1 / 4 ∧
    portCircuit.currentErrorSq portCandidate portReference = 1 / 4 := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact (portCircuit.checkFeasible_iff _).mp (by decide +kernel)

private def twoFaceCircuit : Circuit 1 2 2 where
  tail := fun _ => .cell 0
  head := .electrode
  conductance := fun e => if e = 0 then 1 else 2
  conductance_pos := by intro e; split <;> decide
  electrodePotential := fun v => if v = 0 then -3 / 4 else 3 / 4
  motionalVoltage := fun _ => 1 / 4
  portInflow := fun _ => 0

private def twoFaceReference (_ : Fin 1) : Rat := 0
private def twoFaceCandidate (_ : Fin 1) : Rat := -1 / 4
private def twoFaceWitness (e : Fin 2) : Rat := if e = 0 then 3 / 4 else -3 / 4

/--
On the 1 S and 2 S faces, a feasible witness keeps the replay's first current at 3/4 A
and sets its second current to −3/4 A. The exact first current is 1 A, so the zero
first-face mismatch cannot bound that face's error. The global gap is strictly safe.
-/
theorem twoFaceWitness_hasStrictGap :
    twoFaceCircuit.Steady twoFaceReference ∧
    twoFaceCircuit.certifyGap twoFaceCandidate twoFaceWitness = some (9 / 32) ∧
    twoFaceCircuit.currentErrorSq twoFaceCandidate twoFaceReference = 3 / 16 ∧
    twoFaceCircuit.replay twoFaceCandidate 0 = twoFaceWitness 0 ∧
    twoFaceCircuit.replay twoFaceCandidate 0 ≠ twoFaceCircuit.replay twoFaceReference 0 := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact (twoFaceCircuit.checkFeasible_iff _).mp (by decide +kernel)

/-- A zero-port replay can overestimate total heat while underestimating a face's heat. -/
theorem zeroPorts_canLowerFaceHeat :
    (∀ v, twoFaceCircuit.portInflow v = 0) ∧
    twoFaceCircuit.Steady twoFaceReference ∧
    twoFaceCircuit.heat (twoFaceCircuit.replay twoFaceReference) = 3 / 2 ∧
    twoFaceCircuit.heat (twoFaceCircuit.replay twoFaceCandidate) = 27 / 16 ∧
    twoFaceCircuit.faceHeat (twoFaceCircuit.replay twoFaceReference) 0 = 1 ∧
    twoFaceCircuit.faceHeat (twoFaceCircuit.replay twoFaceCandidate) 0 = 9 / 16 := by
  refine ⟨fun _ => rfl, twoFaceWitness_hasStrictGap.1,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Examples

end Max.CurrentCertificate
