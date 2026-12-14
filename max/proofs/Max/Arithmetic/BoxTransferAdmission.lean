import Max.Arithmetic.BoxTransferAssembly

/-! Exact admission and refusal of the registered box transfer's knot grids. -/

namespace Max.BoxTransferAdmission

open Aeneas Aeneas.Std Result ControlFlow WP MaxBoxTransferSource
open MaxBoxTransferSource.transfer
open Max.BoxTransferAssembly (ValidGrid index_read successor tick tick_get)
open core.result.Result.Insts.CoreOpsTry (branch)
open core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible (from_residual)

set_option autoImplicit false

/-- The two outer endpoints of a registered axis must coincide. -/
def SameSupport (conductor field : Slice U16) : Prop :=
  tick conductor 0 = tick field 0 ∧
    tick conductor (conductor.length - 1) = tick field (field.length - 1)

private def OrderedFrom (grid : Slice U16) (first : Nat) : Prop :=
  ∀ i, first ≤ i → i + 1 < grid.length → tick grid i < tick grid (i + 1)

private noncomputable def scanOutcome (grid : Slice U16) (error : BoxTransferError) (first : Nat) :
    core.result.Result Usize BoxTransferError := by
  classical
  exact if OrderedFrom grid first then .Ok (Slice.len grid) else .Err error

private theorem read_tick (grid : Slice U16) (i : Usize) (bound : i.val < grid.length) :
    ∃ value : U16, Slice.index_usize grid i = ok value ∧ value.val = tick grid i.val :=
  ⟨grid.val[i.val], index_read grid i bound, tick_get grid i bound⟩

private theorem previous (i : Usize) (positive : 1 ≤ i.val) :
    ∃ value : Usize, i - 1#usize = ok value ∧ value.val = i.val - 1 := by
  have fits : (1#usize : Usize).val ≤ i.val := positive
  obtain ⟨value, ran, val, _⟩ := spec_imp_exists (Usize.sub_spec fits)
  exact ⟨value, ran, val⟩

private theorem ordered_step (grid : Slice U16) (i : Nat) (positive : 1 ≤ i)
    (rises : tick grid (i - 1) < tick grid i) :
    OrderedFrom grid (i - 1) ↔ OrderedFrom grid i := by
  constructor
  · intro ordered k later inside
    exact ordered k (by omega) inside
  · intro ordered k later inside
    by_cases prior : k < i
    · have index : k = i - 1 := by omega
      have succ : k + 1 = i := by omega
      rwa [succ, index]
    · exact ordered k (by omega) inside

private theorem validate_loop_execution (grid : Slice U16) (error : BoxTransferError)
    (index : Usize) (positive : 1 ≤ index.val) :
    validate_loop grid (Slice.len grid) error index =
      ok (scanOutcome grid error (index.val - 1)) := by
  classical
  by_cases active : index.val < grid.length
  · obtain ⟨prior, priorRun, priorVal⟩ := previous index positive
    have priorBound : prior.val < grid.length := by omega
    obtain ⟨left, leftRun, leftVal⟩ := read_tick grid prior priorBound
    obtain ⟨right, rightRun, rightVal⟩ := read_tick grid index active
    by_cases rises : tick grid (index.val - 1) < tick grid index.val
    · have ascending : left.val < right.val := by
        rwa [leftVal, rightVal, priorVal]
      obtain ⟨next, nextRun, nextVal⟩ := successor index active grid.length_ineq
      have step : validate_loop.body grid (Slice.len grid) error index = ok (cont next) := by
        simp [validate_loop.body, active, priorRun, leftRun, rightRun, ascending, nextRun]
      have ordered : OrderedFrom grid (index.val - 1) ↔
          OrderedFrom grid (next.val - 1) := by
        have atNext : next.val - 1 = index.val := by omega
        rw [atNext]
        exact ordered_step grid index.val positive rises
      have rest := validate_loop_execution grid error next (by omega)
      change loop _ index = _
      rw [loop.eq_1]
      rw [step]
      simpa only [validate_loop, scanOutcome, ordered] using rest
    · have descending : right.val ≤ left.val := by
        rw [rightVal, leftVal, priorVal]
        omega
      have notOrdered : ¬ OrderedFrom grid (index.val - 1) := by
        intro ordered
        have before : index.val - 1 + 1 = index.val := by omega
        apply rises
        simpa only [before] using ordered (index.val - 1) (Nat.le_refl _) (by omega)
      change loop _ index = _
      rw [loop.eq_1]
      simp [validate_loop.body, active, priorRun, leftRun, rightRun, descending, scanOutcome,
        notOrdered]
  · have ordered : OrderedFrom grid (index.val - 1) := by
      intro i lower inside
      omega
    change loop _ index = _
    rw [loop.eq_1]
    simp [validate_loop.body, active, scanOutcome, ordered]
termination_by grid.length - index.val
decreasing_by omega

private def knotError (conductor : Bool) (axis : circuit.Axis) : BoxTransferError :=
  if conductor then .ConductorKnots axis else .FieldKnots axis

/-- Length capacity takes precedence over the side-specific knot error. -/
noncomputable def validationOutcome (grid : Slice U16) (conductor : Bool) (axis : circuit.Axis) :
    core.result.Result Usize BoxTransferError := by
  classical
  exact if 64 < grid.length then .Err .Capacity
    else if ValidGrid grid then .Ok (Slice.len grid) else .Err (knotError conductor axis)

theorem validate_execution (grid : Slice U16) (conductor : Bool) (axis : circuit.Axis) :
    validate grid conductor axis = ok (validationOutcome grid conductor axis) := by
  classical
  have maximum : MAX_KNOTS.val = 64 := by rw [MAX_KNOTS.eq_1]; rfl
  have exceeds : MAX_KNOTS < Slice.len grid ↔ 64 < grid.length := by
    rw [UScalar.lt_equiv, maximum, Slice.len_val]
  have tooShort : Slice.len grid < (2#usize : Usize) ↔ grid.length < 2 := by
    rw [UScalar.lt_equiv]
    rfl
  by_cases exceedsCap : 64 < grid.length
  · simp [validate, validationOutcome, exceeds, exceedsCap]
  have chooseError :
      (if conductor then ok (.ConductorKnots axis) else ok (.FieldKnots axis)) =
        ok (knotError conductor axis) := by
    cases conductor <;> rfl
  by_cases short : grid.length < 2
  · have invalid : ¬ ValidGrid grid := fun valid => (Nat.not_le_of_gt short) valid.size.1
    simp [validate, validationOutcome, exceeds, exceedsCap, tooShort, short, invalid, chooseError]
  · have order : OrderedFrom grid 0 ↔ ValidGrid grid := by
      constructor
      · intro ordered
        exact ⟨⟨by omega, by omega⟩, fun i inside => ordered i (Nat.zero_le _) inside⟩
      · intro valid i _ inside
        exact valid.ordered i inside
    have ran := validate_loop_execution grid (knotError conductor axis) 1#usize (by decide)
    change validate_loop grid (Slice.len grid) (knotError conductor axis) 1#usize =
      ok (scanOutcome grid (knotError conductor axis) 0) at ran
    simp [validate, validationOutcome, exceeds, exceedsCap, tooShort, short, chooseError, ran,
      scanOutcome, order]

private theorem validation_success {grid : Slice U16} {conductor : Bool} {axis : circuit.Axis}
    {length : Usize} (run : validationOutcome grid conductor axis = .Ok length) :
    ValidGrid grid ∧ length = Slice.len grid := by
  classical
  by_cases valid : ValidGrid grid
  · have fits : ¬ 64 < grid.length := Nat.not_lt_of_ge valid.size.2
    exact ⟨valid, by simpa [validationOutcome, fits, valid] using run.symm⟩
  · by_cases tooLarge : 64 < grid.length
    · simp [validationOutcome, tooLarge] at run
    · simp [validationOutcome, tooLarge, valid] at run

theorem validate_success_iff (grid : Slice U16) (conductor : Bool) (axis : circuit.Axis) :
    validate grid conductor axis = ok (.Ok (Slice.len grid)) ↔ ValidGrid grid := by
  classical
  rw [validate_execution]
  constructor
  · intro run
    exact (validation_success (Result.ok.inj run)).1
  · intro valid
    simp [validationOutcome, Nat.not_lt_of_ge valid.size.2, valid]

/-- Conductor validation precedes field validation and both precede support. -/
noncomputable def admissionOutcome (conductor field : Slice U16) (axis : circuit.Axis) :
    core.result.Result (Usize × Usize) BoxTransferError := by
  classical
  exact match validationOutcome conductor true axis with
  | .Err error => .Err error
  | .Ok c =>
    match validationOutcome field false axis with
    | .Err error => .Err error
    | .Ok f =>
      if SameSupport conductor field then .Ok (c, f) else .Err (.Support axis)

theorem admit_axis_execution (conductor field : Slice U16) (axis : circuit.Axis) :
    admit_axis conductor field axis = ok (admissionOutcome conductor field axis) := by
  classical
  cases cResult : validationOutcome conductor true axis with
  | Err error =>
    simp [admit_axis, validate_execution, admissionOutcome, cResult, branch, from_residual]
  | Ok c =>
    cases fResult : validationOutcome field false axis with
    | Err error =>
      simp [admit_axis, validate_execution, admissionOutcome, cResult, fResult, branch, from_residual]
    | Ok f =>
      obtain ⟨cValid, rfl⟩ := validation_success cResult
      obtain ⟨fValid, rfl⟩ := validation_success fResult
      obtain ⟨cStart, cStartRun, cStartVal⟩ := read_tick conductor 0#usize (by
        change 0 < conductor.length
        have minimum := cValid.size.1
        omega)
      obtain ⟨fStart, fStartRun, fStartVal⟩ := read_tick field 0#usize (by
        change 0 < field.length
        have minimum := fValid.size.1
        omega)
      change cStart.val = tick conductor 0 at cStartVal
      change fStart.val = tick field 0 at fStartVal
      by_cases atStart : tick conductor 0 = tick field 0
      · have startEq : cStart.val = fStart.val := cStartVal.trans (atStart.trans fStartVal.symm)
        obtain ⟨cEndIndex, cIndex, cIndexVal⟩ := previous (Slice.len conductor) (by
          rw [Slice.len_val]
          have minimum := cValid.size.1
          omega)
        obtain ⟨fEndIndex, fIndex, fIndexVal⟩ := previous (Slice.len field) (by
          rw [Slice.len_val]
          have minimum := fValid.size.1
          omega)
        rw [Slice.len_val] at cIndexVal fIndexVal
        obtain ⟨cEnd, cEndRun, cEndVal⟩ := read_tick conductor cEndIndex (by
          have minimum := cValid.size.1
          omega)
        obtain ⟨fEnd, fEndRun, fEndVal⟩ := read_tick field fEndIndex (by
          have minimum := fValid.size.1
          omega)
        rw [cIndexVal] at cEndVal
        rw [fIndexVal] at fEndVal
        simp [admit_axis, validate_execution, admissionOutcome, cResult, fResult, branch,
          cStartRun, fStartRun, startEq, cIndex, fIndex, cEndRun, fEndRun,
          cEndVal, fEndVal, SameSupport, atStart]
        split <;> simp_all
      · have startNe : cStart.val ≠ fStart.val :=
          fun eq => atStart (cStartVal.symm.trans (eq.trans fStartVal))
        simp [admit_axis, validate_execution, admissionOutcome, cResult, fResult, branch,
          cStartRun, fStartRun, startNe, SameSupport, atStart]

theorem admit_axis_success_iff (conductor field : Slice U16) (axis : circuit.Axis) :
    admit_axis conductor field axis = ok (.Ok (Slice.len conductor, Slice.len field)) ↔
      ValidGrid conductor ∧ ValidGrid field ∧ SameSupport conductor field := by
  classical
  rw [admit_axis_execution]
  constructor
  · intro run
    have result := Result.ok.inj run
    cases cResult : validationOutcome conductor true axis with
    | Err error => simp [admissionOutcome, cResult] at result
    | Ok c =>
      cases fResult : validationOutcome field false axis with
      | Err error => simp [admissionOutcome, cResult, fResult] at result
      | Ok f =>
        have cValid := (validation_success cResult).1
        have fValid := (validation_success fResult).1
        refine ⟨cValid, fValid, ?_⟩
        by_contra missing
        simp [admissionOutcome, cResult, fResult, missing] at result
  · rintro ⟨cValid, fValid, support⟩
    simp [admissionOutcome, validationOutcome, Nat.not_lt_of_ge cValid.size.2,
      Nat.not_lt_of_ge fValid.size.2, cValid, fValid, support]

theorem admit_axis_success {conductor field : Slice U16} (axis : circuit.Axis)
    (cValid : ValidGrid conductor) (fValid : ValidGrid field) (support : SameSupport conductor field) :
    admit_axis conductor field axis = ok (.Ok (Slice.len conductor, Slice.len field)) :=
  (admit_axis_success_iff conductor field axis).mpr ⟨cValid, fValid, support⟩

end Max.BoxTransferAdmission

/-- info: 'Max.BoxTransferAdmission.validate_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxTransferAdmission.validate_execution

/-- info: 'Max.BoxTransferAdmission.admit_axis_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxTransferAdmission.admit_axis_execution
