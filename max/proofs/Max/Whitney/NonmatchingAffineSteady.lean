import Max.Arithmetic.BoxFluxHeat
import Max.Whitney.TransferSolveBudget

/-!
# Exact steady circuit for the nonmatching affine box fixture

The conductor is the unit cube split in half along each axis. All represented
faces point in the positive coordinate direction. Each exterior face has its
own electrode, and no cell has ideal-port inflow. The drive potential has slope
`9s` in x and `-9s` in y. Both signs use the same motional voltage.
-/

namespace Max.NonmatchingAffineSteady

open Max.BoxFluxHeat (Box Registration Side Slot)
open Max.CurrentCertificate (Circuit Node finiteSum)
open scoped BigOperators

set_option autoImplicit false

abbrev Axis := Fin 3
abbrev Cell := Fin 8
abbrev Electrode := Fin 24
abbrev Face := Fin 36
abbrev Point := Axis → ℚ

/-- The public transfer face order groups the 12 patches of each normal axis. -/
def faceAxis (f : Face) : Axis := ⟨f.val / 12, by omega⟩

/-- Within an axis, z varies fastest, then y, then x. The normal coordinate
indexes a knot and each transverse coordinate indexes a half interval. -/
def faceKnots (f : Face) : Axis → Nat :=
  let k := f.val % 12
  if faceAxis f = 0 then ![k / 4, k / 2 % 2, k % 2]
  else if faceAxis f = 1 then ![k / 6, k / 2 % 3, k % 2]
  else ![k / 6, k / 3 % 2, k % 3]

private def firstTransverse (axis : Axis) : Axis := if axis = 0 then 1 else 0
private def secondTransverse (axis : Axis) : Axis := if axis = 2 then 1 else 2

private def faceIndex (axis : Axis) (knots : Axis → Nat) : Face :=
  Fin.ofNat 36 (12 * axis.val +
    if axis = 0 then 4 * knots 0 + 2 * knots 1 + knots 2
    else if axis = 1 then 6 * knots 0 + 2 * knots 1 + knots 2
    else 6 * knots 0 + 3 * knots 1 + knots 2)

private def cellKnots (v : Cell) : Axis → Nat := ![v.val / 4, v.val / 2 % 2, v.val % 2]

private def cellIndex (knots : Axis → Nat) : Cell :=
  Fin.ofNat 8 (4 * knots 0 + 2 * knots 1 + knots 2)

def normalKnot (f : Face) : Nat := faceKnots f (faceAxis f)

private def faceCell (f : Face) (normal : Nat) : Cell :=
  cellIndex (fun a => if a = faceAxis f then normal else faceKnots f a)

/-- Electrodes are ordered by axis, outer side and the two transverse interval indices. -/
def boundaryElectrode (f : Face) (side : Fin 2) : Electrode :=
  let axis := faceAxis f
  Fin.ofNat 24 (8 * axis.val + 4 * side.val +
    2 * faceKnots f (firstTransverse axis) + faceKnots f (secondTransverse axis))

def tail (f : Face) : Node 8 24 :=
  if normalKnot f = 0 then .electrode (boundaryElectrode f 0)
  else .cell (faceCell f (normalKnot f - 1))

def head (f : Face) : Node 8 24 :=
  if normalKnot f = 2 then .electrode (boundaryElectrode f 1)
  else .cell (faceCell f (normalKnot f))

/-- Every cell has its two registered faces along each axis. -/
def slotFace (v : Cell) (axis : Axis) (side : Side) : Face :=
  faceIndex axis fun a => cellKnots v a + if a = axis ∧ side = .upper then 1 else 0

def faceCentre (f : Face) (a : Axis) : ℚ :=
  (faceKnots f a : ℚ) / 2 + if a = faceAxis f then 0 else 1 / 4

def cellCentre (v : Cell) (a : Axis) : ℚ := (cellKnots v a : ℚ) / 2 + 1 / 4

def electrodeCentre (v : Electrode) (a : Axis) : ℚ :=
  let axis : Axis := ⟨v.val / 8, by omega⟩
  if a = axis then (v.val / 4 % 2 : Nat)
  else if a = firstTransverse axis then ((v.val / 2 % 2 : Nat) : ℚ) / 2 + 1 / 4
  else ((v.val % 2 : Nat) : ℚ) / 2 + 1 / 4

def faceArea : ℚ := 1 / 4

def linkDistance (f : Face) : ℚ := if normalKnot f = 1 then 1 / 2 else 1 / 4

/-- The motional field evaluated in physical coordinates. -/
def field (p : Point) (a : Axis) : ℚ :=
  if a = 0 then 1 + p 1 - p 2 else if a = 1 then p 2 - p 0 else p 0 - p 1 - 1

def drivePotential (p : Point) : ℚ := 9 * (p 0 - p 1)

def driveGradient (a : Axis) : ℚ := if a = 0 then 9 else if a = 1 then -9 else 0

def steadyPotential (s : ℚ) (v : Cell) : ℚ := s * drivePotential (cellCentre v)

def electrodePotential (s : ℚ) (v : Electrode) : ℚ := s * drivePotential (electrodeCentre v)

def conductance (f : Face) : ℚ := faceArea / linkDistance f

private theorem conductance_pos (f : Face) : 0 < conductance f := by
  unfold conductance linkDistance
  split <;> norm_num [faceArea]

private theorem conductance_mul_distance (f : Face) : conductance f * linkDistance f = faceArea := by
  unfold conductance linkDistance
  split <;> norm_num [faceArea]

def normalField (f : Face) : ℚ := field (faceCentre f) (faceAxis f)

def motionalVoltage (f : Face) : ℚ := linkDistance f * normalField f

def circuit (s : ℚ) : Circuit 8 24 36 where
  tail := tail
  head := head
  conductance := conductance
  conductance_pos := conductance_pos
  electrodePotential := electrodePotential s
  motionalVoltage := motionalVoltage
  portInflow := fun _ => 0

/-- Axis-positive current at a face. The normal component of the field has
no dependence on the normal coordinate. -/
def current (s : ℚ) (f : Face) : ℚ :=
  faceArea * (normalField f - s * driveGradient (faceAxis f))

def nodeCentre : Node 8 24 → Point
  | .cell v => cellCentre v
  | .electrode v => electrodeCentre v

/-- The endpoints differ only in the face's normal coordinate, by its dual link length. -/
theorem endpoint_displacement : ∀ (f : Face) (a : Axis),
    nodeCentre (head f) a - nodeCentre (tail f) a =
      if a = faceAxis f then linkDistance f else 0 := by decide +kernel

/-- The outer half-link meets the electrode at the actual face centre. -/
theorem electrode_at_face : ∀ (f : Face) (a : Axis),
    (∀ v : Electrode, tail f = .electrode v → electrodeCentre v a = faceCentre f a) ∧
    (∀ v : Electrode, head f = .electrode v → electrodeCentre v a = faceCentre f a) := by
  decide +kernel

/-- Each exterior electrode is incident to exactly one represented face. -/
theorem electrode_once : ∀ v : Electrode, ∃! f : Face, tail f = .electrode v ∨ head f = .electrode v := by
  unfold ExistsUnique
  decide +kernel

private theorem unit_drop (f : Face) :
    drivePotential (nodeCentre (tail f)) - drivePotential (nodeCentre (head f)) =
      -(linkDistance f * driveGradient (faceAxis f)) := by
  unfold drivePotential
  calc
    _ = -(9 * ((nodeCentre (head f) 0 - nodeCentre (tail f) 0) -
         (nodeCentre (head f) 1 - nodeCentre (tail f) 1))) := by ring
    _ = _ := by
      rw [endpoint_displacement f 0, endpoint_displacement f 1]
      generalize faceAxis f = a
      fin_cases a <;> norm_num [driveGradient] <;> ring

private def nodePotential (s : ℚ) (node : Node 8 24) : ℚ := s * drivePotential (nodeCentre node)

private theorem replay_eq_endpoint (s : ℚ) (f : Face) :
    (circuit s).replay (steadyPotential s) f =
      conductance f * (nodePotential s (tail f) - nodePotential s (head f) + motionalVoltage f) := by
  unfold Circuit.replay Circuit.gradient Circuit.offset
  simp only [circuit]
  cases tail f with
  | cell t =>
    cases head f with
    | cell h =>
      change conductance f * ((steadyPotential s t - steadyPotential s h) +
        (motionalVoltage f + (0 - 0))) = _
      simp only [nodePotential, nodeCentre, steadyPotential]
      ring
    | electrode h =>
      change conductance f * ((steadyPotential s t - 0) +
        (motionalVoltage f + (0 - electrodePotential s h))) = _
      simp only [nodePotential, nodeCentre, steadyPotential, electrodePotential]
      ring
  | electrode t =>
    cases head f with
    | cell h =>
      change conductance f * ((0 - steadyPotential s h) +
        (motionalVoltage f + (electrodePotential s t - 0))) = _
      simp only [nodePotential, nodeCentre, steadyPotential, electrodePotential]
      ring
    | electrode h =>
      change conductance f * ((0 - 0) +
        (motionalVoltage f + (electrodePotential s t - electrodePotential s h))) = _
      simp only [nodePotential, nodeCentre, electrodePotential]
      ring

theorem replay_eq_current (s : ℚ) (f : Face) :
    (circuit s).replay (steadyPotential s) f = current s f := by
  rw [replay_eq_endpoint]
  have drop : nodePotential s (tail f) - nodePotential s (head f) =
      -(s * (linkDistance f * driveGradient (faceAxis f))) := by
    unfold nodePotential
    rw [← mul_sub, unit_drop f, mul_neg]
  rw [drop]
  unfold motionalVoltage current
  calc
    _ = (conductance f * linkDistance f) * (normalField f - s * driveGradient (faceAxis f)) := by ring
    _ = _ := by rw [conductance_mul_distance]

/-- The lower coordinate face has the cell at its head and the upper face has
it at its tail. Together the slot checks account for every represented incidence. -/
theorem slot_incidence : ∀ (v : Cell) (f : Face),
    (circuit 0).incidence v f =
      ∑ a : Axis, ((if slotFace v a .upper = f then 1 else 0) -
        (if slotFace v a .lower = f then 1 else 0)) := by decide +kernel

theorem slot_orientation : ∀ (v : Cell) (a : Axis),
    head (slotFace v a .lower) = .cell v ∧ tail (slotFace v a .lower) ≠ .cell v ∧
    tail (slotFace v a .upper) = .cell v ∧ head (slotFace v a .upper) ≠ .cell v := by decide +kernel

/-- Each registered slot is a quarter unit from its cell centre in its outward direction. -/
theorem slot_geometry : ∀ (v : Cell) (a : Axis) (side : Side) (b : Axis),
    faceCentre (slotFace v a side) b =
      cellCentre v b + if b = a then side.axisSign / 4 else 0 := by decide +kernel

private theorem slot_traces : ∀ (v : Cell) (a : Axis) (side : Side),
    faceAxis (slotFace v a side) = a ∧ normalField (slotFace v a side) = field (cellCentre v) a := by
  decide +kernel

private def halfBox : Box :=
  ⟨fun _ => 1 / 2, fun _ => by norm_num, 1, by norm_num⟩

private def faceAt (slot : Slot 8) : Option Face := some (slotFace slot.1 slot.2.1 slot.2.2)

private theorem slot_once : ∀ (v : Cell) (f : Face), tail f = .cell v ∨ head f = .cell v →
    ∃! place : Axis × Side, faceAt (v, place) = some f := by
  unfold ExistsUnique
  decide +kernel

/-- All six slots of each half box are represented, with opposing sides at each shared face. -/
def registration (s : ℚ) : Registration (circuit s) where
  box := fun _ => halfBox
  faceAt := faceAt
  distinct := (show ∀ f, tail f ≠ head f by decide +kernel)
  incident := by
    rintro ⟨v, a, side⟩ f present
    change some (slotFace v a side) = some f at present
    have eq := Option.some.inj present
    subst f
    cases side with
    | lower => exact Or.inr (slot_orientation v a).1
    | upper => exact Or.inl (slot_orientation v a).2.2.1
  occursOnce := slot_once
  represented := (show ∀ f, ∃ slot, faceAt slot = some f by decide +kernel)
  opposite := by
    rintro f ⟨v, a, left⟩ ⟨w, b, right⟩ different leftFace rightFace
    change some (slotFace v a left) = some f at leftFace
    change some (slotFace w b right) = some f at rightFace
    have same := Option.some.inj (leftFace.trans rightFace.symm)
    constructor
    · exact (slot_traces v a left).1.symm.trans ((congrArg faceAxis same).trans (slot_traces w b right).1)
    · intro sides
      change left = right at sides
      subst right
      cases left with
      | lower =>
        exact different (Node.cell.inj ((slot_orientation v a).1.symm.trans
          ((congrArg head same).trans (slot_orientation w b).1)))
      | upper =>
        exact different (Node.cell.inj ((slot_orientation v a).2.2.1.symm.trans
          ((congrArg tail same).trans (slot_orientation w b).2.2.1)))

/-- Conductance is the reciprocal of the sum of the represented box half-resistances. -/
theorem registered_conductances (s : ℚ) : (registration s).PhysicalConductances := by
  have h : (registration 0).PhysicalConductances := by
    unfold Registration.PhysicalConductances
    decide +kernel
  exact h

theorem axisFlux_eq_faceCurrent (s : ℚ) (i : Face → ℚ) (v : Cell) (a : Axis) (side : Side) :
    (registration s).axisFlux i (v, a, side) = i (slotFace v a side) := by
  change side.axisSign * (circuit s).incidence v (slotFace v a side) * i (slotFace v a side) = _
  have hi : (circuit s).incidence v (slotFace v a side) = side.axisSign := by
    change (if tail (slotFace v a side) = .cell v then (1 : ℚ) else 0) -
      (if head (slotFace v a side) = .cell v then 1 else 0) = _
    rcases slot_orientation v a with ⟨head_lo, tail_lo, tail_hi, head_hi⟩
    cases side <;> simp [head_lo, tail_lo, tail_hi, head_hi, Side.axisSign]
  rw [hi]
  cases side <;> norm_num [Side.axisSign]

/-- Both faces of a cell along one axis carry its corresponding physical midpoint flux. -/
theorem slot_current (s : ℚ) (v : Cell) (a : Axis) (side : Side) :
    current s (slotFace v a side) = faceArea * (field (cellCentre v) a - s * driveGradient a) := by
  rw [current, (slot_traces v a side).1, (slot_traces v a side).2]

/-- Collect each free row as upper flux minus lower flux along each of its axes. -/
theorem outflow_eq_slots (s : ℚ) (i : Face → ℚ) (v : Cell) :
    (circuit s).outflow i v = ∑ a : Axis, (i (slotFace v a .upper) - i (slotFace v a .lower)) := by
  rw [Circuit.outflow, finiteSum, List.sum_ofFn]
  have incidence (e : Face) : (circuit s).incidence v e = (circuit 0).incidence v e := rfl
  simp_rw [incidence, slot_incidence, Finset.sum_mul, sub_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [Finset.sum_sub_distrib, ite_mul]

/-- The manufactured potential satisfies every free-cell row of the exact circuit. -/
theorem steady (s : ℚ) : (circuit s).Steady (steadyPotential s) := by
  intro v
  rw [outflow_eq_slots]
  simp only [replay_eq_current, slot_current, sub_self, Finset.sum_const_zero]
  rfl

private def motionCurrent (f : Face) : ℚ := faceArea * normalField f
private def gradientCurrent (f : Face) : ℚ := faceArea * driveGradient (faceAxis f)

private theorem current_affine (s : ℚ) (f : Face) :
    current s f = motionCurrent f - s * gradientCurrent f := by
  unfold current motionCurrent gradientCurrent
  ring

private theorem heat_coefficients :
    (∑ f : Face, motionCurrent f ^ 2 / conductance f) = 19 / 8 ∧
    (∑ f : Face, 2 * motionCurrent f * gradientCurrent f / conductance f) = 18 ∧
    (∑ f : Face, gradientCurrent f ^ 2 / conductance f) = 162 := by decide +kernel

/-- The network heat is evaluated on the same currents that satisfy all steady rows. -/
theorem steady_heat (s : ℚ) :
    (circuit s).heat ((circuit s).replay (steadyPotential s)) = 19 / 8 - 18 * s + 162 * s ^ 2 := by
  rw [Circuit.heat, finiteSum, List.sum_ofFn]
  simp only [Circuit.faceHeat, replay_eq_current, current_affine]
  change (∑ f : Face, (motionCurrent f - s * gradientCurrent f) ^ 2 / conductance f) = _
  calc
    _ = ∑ f : Face, (motionCurrent f ^ 2 / conductance f -
        s * (2 * motionCurrent f * gradientCurrent f / conductance f) +
        s ^ 2 * (gradientCurrent f ^ 2 / conductance f)) := by
      apply Finset.sum_congr rfl
      intro f _
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        heat_coefficients.1, heat_coefficients.2.1, heat_coefficients.2.2]
      ring

/-- The computed value is the unique physical steady heat of this circuit. -/
theorem steadyHeat (s H : ℚ) :
    (circuit s).IsSteadyHeat H ↔ H = 19 / 8 - 18 * s + 162 * s ^ 2 := by
  have h : (circuit s).IsSteadyHeat (19 / 8 - 18 * s + 162 * s ^ 2) :=
    ⟨_, steady s, steady_heat s⟩
  exact ⟨fun hH => (circuit s).isSteadyHeat_unique hH h, fun eq => eq.symm ▸ h⟩

/-- The registered face reconstruction has equal lower and upper flux along
each axis, so its integrated Ohmic heat equals the steady circuit heat. -/
theorem steady_volume_heat (s : ℚ) :
    (registration s).volumeHeat (current s) = 19 / 8 - 18 * s + 162 * s ^ 2 := by
  have equality := ((registration s).circuit_heat_equality_controls
    (registered_conductances s) (current s)).1
  have h : (registration s).volumeHeat (current s) = (circuit s).heat (current s) :=
    equality.mpr (fun v a => by simp only [axisFlux_eq_faceCurrent, slot_current])
  exact h.trans (by simpa only [funext (replay_eq_current s)] using steady_heat s)

def voltageWork (s : ℚ) : ℚ := finiteSum fun f => motionalVoltage f * current s f

def motionEnergy : ℚ := finiteSum fun f => conductance f * motionalVoltage f ^ 2

private theorem work_coefficients :
    (∑ f : Face, motionalVoltage f * motionCurrent f) = 19 / 8 ∧
    (∑ f : Face, motionalVoltage f * gradientCurrent f) = 9 := by decide +kernel

/-- The oriented motion-current pairing has the opposite sign to fluid work. -/
theorem voltage_work (s : ℚ) : voltageWork s = 19 / 8 - 9 * s := by
  rw [voltageWork, finiteSum, List.sum_ofFn]
  simp_rw [current_affine, mul_sub, ← mul_assoc, mul_comm (motionalVoltage _) s, mul_assoc]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, work_coefficients.1, work_coefficients.2]
  ring

theorem motion_energy : motionEnergy = 19 / 8 := by decide +kernel

private theorem motion_current (f : Face) : conductance f * motionalVoltage f = current 0 f := by
  rw [motionalVoltage, ← mul_assoc, conductance_mul_distance]
  simp [current]

/-- The motional flux is balanced. The graph Green identity therefore makes the
work independent of the replay's free potential at fixed electrode drive. -/
theorem replay_voltage_work (s : ℚ) (p : Cell → ℚ) :
    finiteSum (fun f => motionalVoltage f * (circuit s).replay p f) = voltageWork s := by
  have balanced (v : Cell) : (circuit s).outflow (current 0) v = 0 := by
    rw [outflow_eq_slots]
    simp only [slot_current, sub_self, Finset.sum_const_zero]
  rw [← sub_eq_zero]
  calc
    _ = finiteSum (fun f => motionalVoltage f * ((circuit s).replay p f -
        (circuit s).replay (steadyPotential s) f)) := by
      simp only [voltageWork, finiteSum, List.sum_ofFn, mul_sub, Finset.sum_sub_distrib, replay_eq_current]
    _ = finiteSum (fun f => (circuit s).gradient (fun v => p v - steadyPotential s v) f * current 0 f) := by
      apply congrArg finiteSum
      funext f
      rw [(circuit s).replay_sub, ← motion_current]
      change motionalVoltage f * (conductance f * _) = _
      ring
    _ = 0 := by
      rw [(circuit s).green]
      simp only [balanced, finiteSum, List.sum_ofFn, mul_zero, Finset.sum_const_zero]

/-- Exact work in the real-valued ledger used by the solve and transfer bounds. -/
theorem replay_work (s : ℚ) (p : Cell → ℚ) :
    Max.TransferSolveBudget.replayWork (circuit s) p = ((19 / 8 - 9 * s : ℚ) : ℝ) := by
  rw [← voltage_work, ← replay_voltage_work s p]
  simp only [Max.TransferSolveBudget.replayWork, Max.TransferSolveBudget.faceWork, finiteSum,
    List.sum_ofFn, Rat.cast_sum, Rat.cast_mul, circuit]

theorem motion_energy_real (s : ℚ) : Max.TransferSolveBudget.motionEnergy (circuit s) = 19 / 8 := by
  have h : Max.TransferSolveBudget.motionEnergy (circuit s) = (motionEnergy : ℝ) := by
    simp only [Max.TransferSolveBudget.motionEnergy, motionEnergy, finiteSum, List.sum_ofFn,
      Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, circuit]
  rw [h, motion_energy]
  norm_num

/-- Exact network heat and oriented pairing for the two shipped drive signs. -/
theorem signed_replays :
    (circuit 1).IsSteadyHeat (1171 / 8) ∧ voltageWork 1 = -53 / 8 ∧
    (circuit (-1)).IsSteadyHeat (1459 / 8) ∧ voltageWork (-1) = 91 / 8 := by
  exact ⟨⟨_, steady 1, by rw [steady_heat]; norm_num⟩, by rw [voltage_work]; norm_num,
    ⟨_, steady (-1), by rw [steady_heat]; norm_num⟩, by rw [voltage_work]; norm_num⟩

/-- Starting the replay at zero free potential adds 324 W of heat at either shipped sign. -/
theorem zero_potential_heat_bias :
    (circuit 1).heat ((circuit 1).replay 0) - (circuit 1).heat ((circuit 1).replay (steadyPotential 1)) = 324 ∧
    (circuit (-1)).heat ((circuit (-1)).replay 0) -
      (circuit (-1)).heat ((circuit (-1)).replay (steadyPotential (-1))) = 324 := by decide +kernel

end Max.NonmatchingAffineSteady
