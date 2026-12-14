import Max.Generated.RescanSource.Types
import Max.Heat.CurrentCertificate

/-!
# Native rescan incidence in exact amperes

The native witness rescan adds outward face current at a cell tail and
subtracts it at a cell head. Electrodes are outside the native row array.
The rational certificate uses the same ordering and positive port inflow.
-/

namespace Max.Rescan

open MaxRescanSource

set_option autoImplicit false

def endpointDelta (node : circuit.Node) (cell : Nat) (amount : Int) : Int :=
  match node with
  | .Cell index => if index.val = cell then amount else 0
  | .Electrode _ => 0

def faceDelta (face : circuit.Face) (cell : Nat) (amount : Int) : Int :=
  endpointDelta face.tail cell amount + endpointDelta face.head cell (-amount)

def originalOutflow (faces : List (circuit.Face × Int)) (cell : Nat) : Int :=
  (faces.map fun (face, amount) => faceDelta face cell amount).sum

/-- Source and model refer to the same indexed endpoint with the same role. -/
def EndpointMatches {cells electrodes : Nat} :
    circuit.Node → Max.CurrentCertificate.Node cells electrodes → Prop
  | .Cell native, .cell model => native.val = model.val
  | .Electrode native, .electrode model => native.val = model.val
  | _, _ => False

/-- One exact native current unit is a binary64 minimum subnormal, in amperes. -/
def binary64UnitAmps : Rat := 1 / (2 : Rat) ^ 1074

theorem binary64UnitAmps_pos : 0 < binary64UnitAmps := by
  rw [binary64UnitAmps, Rat.div_def, Rat.one_mul, Rat.inv_pos]
  exact Rat.pow_pos (by decide)

def unitsToAmps (units : Int) : Rat := (units : Rat) * binary64UnitAmps

theorem unitsToAmps_injective : Function.Injective unitsToAmps := by
  intro left right equal
  have cancelled := congrArg (fun value : Rat => value * binary64UnitAmps⁻¹) equal
  have nonzero := Rat.ne_of_gt binary64UnitAmps_pos
  simpa only [unitsToAmps, Rat.mul_assoc, Rat.mul_inv_cancel _ nonzero, Rat.mul_one, Rat.intCast_inj]
    using cancelled

private theorem unitsToAmps_add (left right : Int) :
    unitsToAmps (left + right) = unitsToAmps left + unitsToAmps right := by
  simp only [unitsToAmps, Rat.intCast_add, Rat.add_mul]

private theorem unitsToAmps_neg (units : Int) : unitsToAmps (-units) = -unitsToAmps units := by
  simp only [unitsToAmps, Rat.intCast_neg, Rat.neg_mul]

private theorem unitsToAmps_sum (units : List Int) :
    unitsToAmps units.sum = (units.map unitsToAmps).sum := by
  induction units with
  | nil => simp [unitsToAmps]
  | cons head rest ih => simp only [List.sum_cons, List.map_cons, unitsToAmps_add, ih]

private theorem endpointDelta_amps {cells electrodes : Nat}
    {native : circuit.Node} {model : Max.CurrentCertificate.Node cells electrodes}
    (agrees : EndpointMatches native model) (cell : Fin cells) (amount : Int) :
    unitsToAmps (endpointDelta native cell.val amount) =
      (if model = .cell cell then 1 else 0) * unitsToAmps amount := by
  cases native with
  | Cell index =>
    cases model with
    | cell j =>
      change index.val = j.val at agrees
      have same : index.val = cell.val ↔ j = cell := by rw [agrees]; exact Fin.val_inj
      by_cases h : j = cell <;> simp [endpointDelta, same, h, unitsToAmps]
    | electrode _ => exact False.elim agrees
  | Electrode index =>
    cases model with
    | cell _ => exact False.elim agrees
    | electrode _ => simp [endpointDelta, unitsToAmps]

/-- The signed native contribution of one face agrees with the certificate's
incidence entry for every original cell, with no selection of free rows. -/
theorem faceDelta_amps {cells electrodes faces : Nat}
    (c : Max.CurrentCertificate.Circuit cells electrodes faces) (native : circuit.Face)
    (e : Fin faces) (cell : Fin cells) (units : Int)
    (tail : EndpointMatches native.tail (c.tail e)) (head : EndpointMatches native.head (c.head e)) :
    unitsToAmps (faceDelta native cell.val units) = c.incidence cell e * unitsToAmps units := by
  rw [faceDelta, unitsToAmps_add, endpointDelta_amps tail, endpointDelta_amps head, unitsToAmps_neg]
  change _ = ((if c.tail e = .cell cell then 1 else 0) - (if c.head e = .cell cell then 1 else 0)) *
    unitsToAmps units
  grind

/-- An ordered native witness list represents the model's outflow in exact amperes. -/
theorem originalOutflow_amps {cells electrodes faces : Nat}
    (c : Max.CurrentCertificate.Circuit cells electrodes faces) (native : Fin faces → circuit.Face)
    (units : Fin faces → Int) (tails : ∀ e, EndpointMatches (native e).tail (c.tail e))
    (heads : ∀ e, EndpointMatches (native e).head (c.head e)) (cell : Fin cells) :
    unitsToAmps (originalOutflow (List.ofFn fun e => (native e, units e)) cell.val) =
      c.outflow (fun e => unitsToAmps (units e)) cell := by
  unfold originalOutflow Max.CurrentCertificate.Circuit.outflow Max.CurrentCertificate.finiteSum
  simp only [List.map_ofFn, unitsToAmps_sum]
  congr 1
  apply congrArg List.ofFn
  funext e
  exact faceDelta_amps c (native e) e cell (units e) (tails e) (heads e)

/-- The integer outflow condition on all original cells and the model's exact
feasibility condition agree whenever the original faces and ports agree. -/
theorem originalOutflow_eq_ports_iff_feasible {cells electrodes faces : Nat}
    (c : Max.CurrentCertificate.Circuit cells electrodes faces) (native : Fin faces → circuit.Face)
    (units : Fin faces → Int) (ports : Fin cells → Int)
    (tails : ∀ e, EndpointMatches (native e).tail (c.tail e))
    (heads : ∀ e, EndpointMatches (native e).head (c.head e))
    (agreedPorts : ∀ v, c.portInflow v = unitsToAmps (ports v)) :
    (∀ v : Fin cells, originalOutflow (List.ofFn fun e => (native e, units e)) v.val = ports v) ↔
      c.Feasible (fun e => unitsToAmps (units e)) := by
  constructor
  · intro rows cell
    rw [agreedPorts cell, ← originalOutflow_amps c native units tails heads cell, rows cell]
  · intro feasible cell
    apply unitsToAmps_injective
    rw [originalOutflow_amps c native units tails heads, ← agreedPorts cell]
    exact feasible cell

/-- The same theorem in the native row guard form, including the gauge row. -/
theorem originalOutflow_guard_iff_feasible {cells electrodes faces : Nat}
    (c : Max.CurrentCertificate.Circuit cells electrodes faces) (native : Fin faces → circuit.Face)
    (units : Fin faces → Int) (ports : Fin cells → Int)
    (tails : ∀ e, EndpointMatches (native e).tail (c.tail e))
    (heads : ∀ e, EndpointMatches (native e).head (c.head e))
    (agreedPorts : ∀ v, c.portInflow v = unitsToAmps (ports v)) :
    (∀ cell : Nat, ∀ bound : cell < cells,
      originalOutflow (List.ofFn fun e => (native e, units e)) cell = ports ⟨cell, bound⟩) ↔
      c.Feasible (fun e => unitsToAmps (units e)) := by
  rw [← originalOutflow_eq_ports_iff_feasible c native units ports tails heads agreedPorts]
  exact ⟨fun guarded v => guarded v.val v.isLt, fun indexed cell bound => indexed ⟨cell, bound⟩⟩

end Max.Rescan

/-- info: 'Max.Rescan.originalOutflow_amps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.Rescan.originalOutflow_amps

/-- info: 'Max.Rescan.originalOutflow_guard_iff_feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.Rescan.originalOutflow_guard_iff_feasible
