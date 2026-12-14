import Max.Heat.RescanReplay

/-! The native checker decides the witness balances on all original cell rows. -/

namespace Max.Rescan

open Aeneas Aeneas.Std Result Max.CompactBinary64 MaxRescanSource
open MaxRescanSource.heat.forest
open core.result.Result.Insts.CoreOpsTry (branch)
open core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible (from_residual)

set_option exponentiation.threshold 2200

def ValidPorts (count : Nat) : Option (Slice U64) → Prop
  | none => True
  | some ports => ports.length = count ∧ ∀ word ∈ ports.val, FiniteWord word

def residual (faces : List (circuit.Face × Int)) (ports : Option (Slice U64)) : CellValues :=
  fun cell => -portValue ports cell + originalOutflow faces cell

private theorem port_bound (ports : Option (Slice U64)) (count : Nat) (valid : ValidPorts count ports) :
    ∀ cell, (-portValue ports cell).natAbs ≤ faceUnitBound := by
  intro cell
  rw [Int.natAbs_neg]
  cases ports with
  | none => simp [portValue]
  | some ports =>
    cases read : ports.val[cell]? with
    | none => simp [portValue, read]
    | some word =>
      have finite := valid.2 word (List.mem_of_getElem? read)
      have magnitude : (valueUnits word).natAbs ≤ faceUnitBound :=
        (finiteMagnitude word finite).le.trans
          (Nat.pow_le_pow_right (by decide) (by decide : 2098 ≤ 2099))
      simpa [portValue, read] using magnitude

private def resultFromScan : Option Usize → HeatResult
  | none => .Ok ()
  | some cell => .Err (.WitnessImbalance cell)

private def PortsSeeded (available : Usize → Bool) (cleared seeded : Rows) :
    Option (Slice U64) → Prop
  | none => cleared = seeded
  | some ports => subtract_ports available ports cleared = ok (.Ok (), seeded)

/-- An earlier allocation refusal stops the checker before imbalance
diagnosis. If replay completes, the report covers every original row. -/
inductive CheckReport (available : Usize → Bool) (count : Nat) (values : CellValues) :
    HeatResult → Rows → Prop
  | allocation (rows : Rows) (cell : Usize) (bound : cell.val < count)
      (refused : available cell = false) : CheckReport available count values (.Err .Allocation) rows
  | checked (rows : Rows) (found : Option Usize) (valid : RowsRepresent rows count values)
      (scan : Imbalance count values found) :
      CheckReport available count values (resultFromScan found) rows

theorem check_witness_port_refusal (available : Usize → Bool) (faces : Slice circuit.Face)
    (witness rows cleared after : Rows) (ports : Slice U64) (error : heat.HeatCertificateError)
    (clear : clear_outflow rows = ok cleared)
    (refused : subtract_ports available ports cleared = ok (.Err error, after)) :
    check_witness available faces witness (some ports) rows = ok (.Err error, after) := by
  simp [check_witness, clear, refused, branch, from_residual]

theorem check_witness_face_refusal (available : Usize → Bool) (faces : Slice circuit.Face)
    (witness rows cleared seeded after : Rows) (ports : Option (Slice U64))
    (error : heat.HeatCertificateError) (clear : clear_outflow rows = ok cleared)
    (seed : PortsSeeded available cleared seeded ports)
    (refused : scatter_faces available faces witness seeded = ok (.Err error, after)) :
    check_witness available faces witness ports rows = ok (.Err error, after) := by
  cases ports with
  | none =>
    change cleared = seeded at seed
    simp [check_witness, clear, seed, refused, branch, from_residual]
  | some words =>
    change subtract_ports available words cleared = ok (.Ok (), seeded) at seed
    simp [check_witness, clear, seed, refused, branch, from_residual]

/-- Under the circuit's shape and finite admitted input conditions, the
source checker either reports a refused reserve or returns a diagnosis of
the exact original residuals. Rescan control is independent of traversal. -/
theorem check_witness_execution (available : Usize → Bool) (faces : Slice circuit.Face)
    (witness rows : Rows) (count : Nat) (currents : Fin faces.length → Int)
    (inputs : FacesRepresent faces witness count currents) (ports : Option (Slice U64))
    (portsValid : ValidPorts count ports) (initial : CellValues) (rowsValid : RowsRepresent rows count initial) :
    ∃ status final, check_witness available faces witness ports rows = ok (status, final) ∧
      CheckReport available count (residual (pairedFaces faces currents) ports) status final := by
  obtain ⟨cleared, clear, reset⟩ := clear_execution rows count initial rowsValid
  have baseBound := port_bound ports count portsValid
  have complete (seeded : Rows) (seededValid : RowsRepresent seeded count (fun cell => -portValue ports cell))
      (seed : PortsSeeded available cleared seeded ports) :
      ∃ status final, check_witness available faces witness ports rows = ok (status, final) ∧
        CheckReport available count (residual (pairedFaces faces currents) ports) status final := by
    obtain ⟨status, replayed, scattered, report⟩ := scatter_faces_execution available faces witness seeded count
      currents inputs _ baseBound seededValid
    cases status with
    | Err error =>
      cases error <;> try exact False.elim report
      obtain ⟨cell, bound, unavailable⟩ := report
      exact ⟨.Err .Allocation, replayed, check_witness_face_refusal available faces witness rows cleared seeded
        replayed ports .Allocation clear seed scattered, .allocation _ _ bound unavailable⟩
    | Ok accepted =>
      cases accepted
      have exactRows : RowsRepresent replayed count (residual (pairedFaces faces currents) ports) := report
      obtain ⟨found, ran, diagnosis⟩ := first_imbalance_execution replayed count _ exactRows
      refine ⟨resultFromScan found, replayed, ?_, .checked replayed found exactRows diagnosis⟩
      cases ports with
      | none =>
        change cleared = seeded at seed
        cases found <;> simp [check_witness, clear, seed, scattered, branch, ran, resultFromScan]
      | some words =>
        change subtract_ports available words cleared = ok (.Ok (), seeded) at seed
        cases found <;> simp [check_witness, clear, seed, scattered, branch, ran, resultFromScan]
  cases ports with
  | none => exact complete cleared (by simpa [portValue] using reset) rfl
  | some words =>
    obtain ⟨same, finite⟩ := portsValid
    have resetSize : RowsRepresent cleared words.length (fun _ => 0) := same.symm ▸ reset
    obtain ⟨status, seeded, ran, report⟩ := subtract_ports_execution available words cleared resetSize finite
    rw [same] at report
    cases status with
    | Err error =>
      cases error <;> try exact False.elim report
      obtain ⟨cell, bound, unavailable⟩ := report
      exact ⟨.Err .Allocation, seeded, check_witness_port_refusal available faces witness rows cleared seeded words
        .Allocation clear ran, .allocation _ _ bound unavailable⟩
    | Ok unitValue =>
      cases unitValue
      exact complete seeded report ran

/-- The first out-of-range face retains its native incident cell label. A
failed earlier reservation takes precedence, and the final imbalance scan
begins only after every face passes the range guard. -/
theorem check_witness_first_range (available : Usize → Bool) (faces : Slice circuit.Face)
    (witness rows : Rows) (count : Nat) (currents : Fin faces.length → Int)
    (inputs : FacesShaped faces witness count currents) (bad : Fin faces.length)
    (earlier : ∀ face : Fin faces.length, face.val < bad.val →
      (currents face).natAbs < Max.WideNearest.overflowMidpoint)
    (overflow : Max.WideNearest.overflowMidpoint ≤ (currents bad).natAbs)
    (ports : Option (Slice U64)) (portsValid : ValidPorts count ports)
    (initial : CellValues) (rowsValid : RowsRepresent rows count initial) :
    ∃ status final, check_witness available faces witness ports rows = ok (status, final) ∧
      RangeReport available count faces.val[bad.val]
        (prefixValues faces currents (fun cell => -portValue ports cell) bad.val) status final := by
  obtain ⟨cleared, clear, reset⟩ := clear_execution rows count initial rowsValid
  have baseBound := port_bound ports count portsValid
  have replay (seeded : Rows) (seededValid : RowsRepresent seeded count (fun cell => -portValue ports cell))
      (seed : PortsSeeded available cleared seeded ports) :
      ∃ status final, check_witness available faces witness ports rows = ok (status, final) ∧
        RangeReport available count faces.val[bad.val]
          (prefixValues faces currents (fun cell => -portValue ports cell) bad.val) status final := by
    obtain ⟨status, replayed, scattered, report⟩ := scatter_faces_first_range available faces witness seeded count
      currents inputs bad earlier overflow _ baseBound seededValid
    cases report with
    | allocation _ cell bound unavailable =>
      exact ⟨.Err .Allocation, replayed, check_witness_face_refusal available faces witness rows cleared seeded
        replayed ports .Allocation clear seed scattered, .allocation _ _ bound unavailable⟩
    | range _ cell incident prior =>
      exact ⟨.Err (.WitnessRange cell), replayed, check_witness_face_refusal available faces witness rows cleared seeded
        replayed ports (.WitnessRange cell) clear seed scattered, .range _ _ incident prior⟩
  cases ports with
  | none => exact replay cleared (by simpa [portValue] using reset) rfl
  | some words =>
    obtain ⟨same, finite⟩ := portsValid
    have resetSize : RowsRepresent cleared words.length (fun _ => 0) := same.symm ▸ reset
    obtain ⟨status, seeded, ran, report⟩ := subtract_ports_execution available words cleared resetSize finite
    rw [same] at report
    cases status with
    | Err error =>
      cases error <;> try exact False.elim report
      obtain ⟨cell, bound, unavailable⟩ := report
      exact ⟨.Err .Allocation, seeded, check_witness_port_refusal available faces witness rows cleared seeded words
        .Allocation clear ran, .allocation _ _ bound unavailable⟩
    | Ok unitValue =>
      cases unitValue
      exact replay seeded report ran

/-- Success admits every exact face witness to finite binary64 rounding. -/
theorem check_witness_success_admits_faces (available : Usize → Bool) (faces : Slice circuit.Face)
    (witness rows final : Rows) (count : Nat) (currents : Fin faces.length → Int)
    (shaped : FacesShaped faces witness count currents) (ports : Option (Slice U64))
    (portsValid : ValidPorts count ports) (initial : CellValues) (rowsValid : RowsRepresent rows count initial)
    (accepted : check_witness available faces witness ports rows = ok (.Ok (), final)) :
    FacesRepresent faces witness count currents := by
  classical
  refine ⟨shaped, ?_⟩
  intro face
  by_contra! exceeds
  let outOfRange (index : Nat) : Prop := ∃ candidate : Fin faces.length,
    candidate.val = index ∧ Max.WideNearest.overflowMidpoint ≤ (currents candidate).natAbs
  have existsOverflow : ∃ index, outOfRange index := ⟨face.val, face, rfl, exceeds⟩
  obtain ⟨bad, first, overflow⟩ := Nat.find_spec existsOverflow
  have earlier (candidate : Fin faces.length) (precedes : candidate.val < bad.val) :
      (currents candidate).natAbs < Max.WideNearest.overflowMidpoint := by
    by_contra! tooLarge
    have bound := Nat.find_min' existsOverflow ⟨candidate, rfl, tooLarge⟩
    omega
  obtain ⟨status, _, ran, report⟩ := check_witness_first_range available faces witness rows count
    currents shaped bad earlier overflow ports portsValid initial rowsValid
  have same : status = .Ok () := congrArg Prod.fst (Result.ok.inj (ran.symm.trans accepted))
  cases report <;> cases same

/-- A successful captured check certifies every original equation, regardless
of the allocation outcomes associated with untouched reserves. -/
theorem check_witness_success (available : Usize → Bool) (faces : Slice circuit.Face)
    (witness rows final : Rows) (count : Nat) (currents : Fin faces.length → Int)
    (inputs : FacesRepresent faces witness count currents) (ports : Option (Slice U64))
    (portsValid : ValidPorts count ports) (initial : CellValues) (rowsValid : RowsRepresent rows count initial)
    (accepted : check_witness available faces witness ports rows = ok (.Ok (), final)) :
    ∀ cell, cell < count → originalOutflow (pairedFaces faces currents) cell = portValue ports cell := by
  obtain ⟨status, returned, ran, report⟩ :=
    check_witness_execution available faces witness rows count currents inputs ports portsValid initial rowsValid
  have agreement : status = .Ok () := congrArg Prod.fst (Result.ok.inj (ran.symm.trans accepted))
  cases report with
  | allocation => cases agreement
  | checked rows found valid diagnosis =>
    cases found with
    | some index => cases agreement
    | none =>
      intro cell bound
      have balanced := diagnosis cell bound
      dsimp [residual] at balanced
      omega

/-- With storage available, the native checker succeeds exactly when all
original rows agree with the prescribed ideal-port inflows. -/
theorem check_witness_iff (faces : Slice circuit.Face) (witness rows : Rows)
    (count : Nat) (currents : Fin faces.length → Int)
    (inputs : FacesRepresent faces witness count currents) (ports : Option (Slice U64))
    (portsValid : ValidPorts count ports) (initial : CellValues) (rowsValid : RowsRepresent rows count initial) :
    (∃ final, check_witness (fun _ => true) faces witness ports rows = ok (.Ok (), final)) ↔
      ∀ cell, cell < count → originalOutflow (pairedFaces faces currents) cell = portValue ports cell := by
  constructor
  · rintro ⟨final, ran⟩
    exact check_witness_success _ faces witness rows final count currents inputs ports portsValid initial rowsValid ran
  · intro exactRows
    obtain ⟨status, final, ran, report⟩ :=
      check_witness_execution (fun _ => true) faces witness rows count currents inputs ports portsValid initial rowsValid
    cases report with
    | allocation _ _ _ refused => cases refused
    | checked rows found valid diagnosis =>
      cases found with
      | none => exact ⟨final, ran⟩
      | some cell =>
        obtain ⟨bound, nonzero, _⟩ := diagnosis
        have matched := exactRows cell.val bound
        exact False.elim (nonzero (by simp [residual, matched]))

/-- A native imbalance error identifies the first original disagreeing row. -/
theorem check_witness_first_imbalance (available : Usize → Bool) (faces : Slice circuit.Face)
    (witness rows final : Rows) (count : Nat) (currents : Fin faces.length → Int)
    (inputs : FacesRepresent faces witness count currents) (ports : Option (Slice U64))
    (portsValid : ValidPorts count ports) (initial : CellValues) (rowsValid : RowsRepresent rows count initial)
    (cell : Usize)
    (rejected : check_witness available faces witness ports rows =
      ok (.Err (.WitnessImbalance cell), final)) :
    cell.val < count ∧ originalOutflow (pairedFaces faces currents) cell.val ≠ portValue ports cell.val ∧
      ∀ earlier, earlier < cell.val → originalOutflow (pairedFaces faces currents) earlier = portValue ports earlier := by
  obtain ⟨status, returned, ran, report⟩ :=
    check_witness_execution available faces witness rows count currents inputs ports portsValid initial rowsValid
  have agreement : status = .Err (.WitnessImbalance cell) := congrArg Prod.fst (Result.ok.inj (ran.symm.trans rejected))
  cases report with
  | allocation => cases agreement
  | checked rows found valid diagnosis =>
    cases found with
    | none => cases agreement
    | some index =>
      have same : index = cell := heat.HeatCertificateError.WitnessImbalance.inj
        (core.result.Result.Err.inj agreement)
      subst index
      obtain ⟨bound, nonzero, before⟩ := diagnosis
      refine ⟨bound, fun equal => nonzero (by simp [residual, equal]), ?_⟩
      intro earlier precedes
      have balanced := before earlier precedes
      dsimp [residual] at balanced
      omega

/-- On the original graph, successful native checking is equivalent to
feasibility of the represented witness currents in exact amperes. -/
theorem check_witness_iff_feasible {cells electrodes : Nat} (faces : Slice circuit.Face)
    (witness rows : Rows) (currents : Fin faces.length → Int) (inputs : FacesRepresent faces witness cells currents)
    (ports : Option (Slice U64)) (portsValid : ValidPorts cells ports)
    (initial : CellValues) (rowsValid : RowsRepresent rows cells initial)
    (model : Max.CurrentCertificate.Circuit cells electrodes faces.length)
    (tails : ∀ face : Fin faces.length, EndpointMatches faces.val[face.val].tail (model.tail face))
    (heads : ∀ face : Fin faces.length, EndpointMatches faces.val[face.val].head (model.head face))
    (samePorts : ∀ cell : Fin cells, model.portInflow cell = unitsToAmps (portValue ports cell.val)) :
    (∃ final, check_witness (fun _ => true) faces witness ports rows = ok (.Ok (), final)) ↔
      model.Feasible (fun face => unitsToAmps (currents face)) := by
  exact (check_witness_iff faces witness rows cells currents inputs ports portsValid initial rowsValid).trans
    (originalOutflow_guard_iff_feasible model (fun face : Fin faces.length => faces.val[face.val])
      currents (fun cell : Fin cells => portValue ports cell.val) tails heads samePorts)

end Max.Rescan

/-- info: 'Max.Rescan.check_witness_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.Rescan.check_witness_execution

/-- info: 'Max.Rescan.check_witness_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.Rescan.check_witness_success

/-- info: 'Max.Rescan.check_witness_first_imbalance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.Rescan.check_witness_first_imbalance

/-- info: 'Max.Rescan.check_witness_first_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.Rescan.check_witness_first_range

/-- info: 'Max.Rescan.check_witness_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.Rescan.check_witness_iff

/-- info: 'Max.Rescan.check_witness_iff_feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.Rescan.check_witness_iff_feasible

/-- info: 'Max.Rescan.word_expansion_prefixes_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.Rescan.word_expansion_prefixes_fit
