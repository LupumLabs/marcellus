import Max.Arithmetic.BoxTransferMatchingKnots

/-! Admission and the complete construction report for an actual native success. -/

namespace Max.BoxTransferConstructor

open Aeneas Aeneas.Std Result MaxBoxTransferSource
open MaxBoxTransferSource.transfer
open Max.BoxTransferAdmission Max.BoxTransferAssembly Max.BoxTransferEntities Max.BoxTransferWidth
open core.result.Result.Insts.CoreOpsTry (branch)

set_option autoImplicit false

/-- The constructor checks the total number of face-edge pairs before computing
the denominator or allocating any tables or registrations. -/
theorem width_capacity_refusal (allocation : ConstructorAllocations) (x y z : AxisInput)
    (xAdmitted : Admitted x) (yAdmitted : Admitted y) (zAdmitted : Admitted z)
    (excess : 262144 < boxCount (conductorSizes x y z) true * boxCount (fieldSizes x y z) false) :
    widthRun allocation x y z = ok (.Err .Capacity) := by
  have xRun := admit_axis_success .X xAdmitted.conductor xAdmitted.field xAdmitted.support
  have yRun := admit_axis_success .Y yAdmitted.conductor yAdmitted.field yAdmitted.support
  have zRun := admit_axis_success .Z zAdmitted.conductor zAdmitted.field zAdmitted.support
  have cSizes : Array.make 3#usize [Slice.len x.conductor, Slice.len y.conductor, Slice.len z.conductor] =
      conductorSizes x y z := rfl
  have fSizes : Array.make 3#usize [Slice.len x.field, Slice.len y.field, Slice.len z.field] =
      fieldSizes x y z := rfl
  obtain ⟨faceCount, faceRun, faceVal⟩ := entity_count_execution (conductorSizes x y z) true
    (valid_conductor_sizes x y z xAdmitted yAdmitted zAdmitted)
  obtain ⟨edgeCount, edgeRun, edgeVal⟩ := entity_count_execution (fieldSizes x y z) false
    (valid_field_sizes x y z xAdmitted yAdmitted zAdmitted)
  simp only [widthRun, BoxTransfer.width_scaled, xRun, yRun, zRun,
    branch, bind_tc_ok]
  simp [cSizes, fSizes, faceRun, edgeRun, lift]
  cases pairRun : Usize.checked_mul faceCount edgeCount with
  | none => rfl
  | some pairs =>
    have product := Usize.checked_mul_bv_spec faceCount edgeCount
    rw [pairRun] at product
    obtain ⟨limit, limitRun, limitVal⟩ := max_pairs_execution
    have above : limit.val < pairs.val := by
      rw [limitVal, product.2.1, faceVal, edgeVal]
      exact excess
    simp only [limitRun, bind_tc_ok, above, if_true]

private theorem valid_of_validation_success {grid : Slice U16} {conductor : Bool}
    {direction : circuit.Axis} {length : Usize}
    (report : validationOutcome grid conductor direction = .Ok length) : ValidGrid grid := by
  classical
  by_contra invalid
  by_cases oversized : 64 < grid.length
  · simp [validationOutcome, oversized] at report
  · simp [validationOutcome, oversized, invalid] at report

private theorem admission_or_refusal (data : AxisInput) (direction : circuit.Axis) :
    Admitted data ∨ ∃ error, admissionOutcome data.conductor data.field direction = .Err error := by
  classical
  cases cRun : validationOutcome data.conductor true direction with
  | Err error =>
    exact Or.inr ⟨error, by simp [admissionOutcome, cRun]⟩
  | Ok _ =>
    cases fRun : validationOutcome data.field false direction with
    | Err error =>
      exact Or.inr ⟨error, by simp [admissionOutcome, cRun, fRun]⟩
    | Ok _ =>
      by_cases support : SameSupport data.conductor data.field
      · exact Or.inl ⟨valid_of_validation_success cRun, valid_of_validation_success fRun, support⟩
      · exact Or.inr ⟨.Support direction, by simp [admissionOutcome, cRun, fRun, support]⟩

private theorem refusal_excludes_success {α ε : Type} {run : Result (core.result.Result α ε)}
    {value : α} {error : ε}
    (accepted : run = ok (.Ok value)) (refused : run = ok (.Err error)) : False := by
  rw [refused] at accepted
  cases accepted

private theorem validation_ne_denominator (g : Slice U16) (c : Bool) (d : circuit.Axis) :
    validationOutcome g c d ≠ .Err .Denominator := by
  classical
  unfold validationOutcome
  split
  · intro h; cases h
  · split
    · intro h; cases h
    · cases c <;> intro h <;> cases h

private theorem admission_ne_denominator (a : AxisInput) (d : circuit.Axis) :
    admissionOutcome a.conductor a.field d ≠ .Err .Denominator := by
  classical
  unfold admissionOutcome
  cases c : validationOutcome a.conductor true d with
  | Err e =>
    intro h
    cases h
    exact validation_ne_denominator _ _ _ c
  | Ok _ =>
    cases f : validationOutcome a.field false d with
    | Err e =>
      intro h
      cases h
      exact validation_ne_denominator _ _ _ f
    | Ok _ =>
      by_cases hs : SameSupport a.conductor a.field <;> simp [hs]

/-- Every width-based success, raw numerator scale, or non-denominator error is forwarded. -/
theorem new_forwards_width (allocation : ConstructorAllocations) (x y z : AxisInput)
    {r : core.result.Result BoxTransfer BoxTransferError} (ran : widthRun allocation x y z = ok r)
    (ordinary : r ≠ .Err .Denominator) :
    BoxTransfer.new allocation (conductorAxes x y z) (fieldAxes x y z) = ok r := by
  obtain ⟨cx, cy, cz, fx, fy, fz⟩ := axis_reads x y z
  change BoxTransfer.width_scaled allocation x.conductor y.conductor z.conductor x.field y.field z.field =
    ok r at ran
  simp only [BoxTransfer.new, cx, cy, cz, fx, fy, fz, bind_tc_ok, ran]
  cases r with
  | Ok _ => rfl
  | Err e => cases e <;> first | rfl | exact (ordinary rfl).elim

private theorem new_on_denominator (allocation : ConstructorAllocations) (x y z : AxisInput)
    (raw : widthRun allocation x y z = ok (.Err .Denominator)) :
    BoxTransfer.new allocation (conductorAxes x y z) (fieldAxes x y z) =
      (if Matching x y z then BoxTransfer.matching_grid allocation (Slice.len x.conductor)
        (Slice.len y.conductor) (Slice.len z.conductor) else ok (.Err .Denominator)) := by
  classical
  obtain ⟨cx, cy, cz, fx, fy, fz⟩ := axis_reads x y z
  change BoxTransfer.width_scaled allocation x.conductor y.conductor z.conductor x.field y.field z.field =
    ok (.Err .Denominator) at raw
  simp only [BoxTransfer.new, cx, cy, cz, fx, fy, fz, bind_tc_ok, raw,
    same_knots_execution]
  by_cases xm : x.conductor = x.field <;> by_cases ym : y.conductor = y.field <;>
    by_cases zm : z.conductor = z.field <;> simp [Matching, xm, ym, zm]

/-- Invalid knot lists fail in the same axis and side order. -/
theorem new_admission_refusal (allocation : ConstructorAllocations) (x y z : AxisInput)
    (error : BoxTransferError)
    (refusal : admissionOutcome x.conductor x.field .X = .Err error ∨
      (Admitted x ∧ admissionOutcome y.conductor y.field .Y = .Err error) ∨
      (Admitted x ∧ Admitted y ∧ admissionOutcome z.conductor z.field .Z = .Err error)) :
    BoxTransfer.new allocation (conductorAxes x y z) (fieldAxes x y z) = ok (.Err error) := by
  apply new_forwards_width allocation x y z (width_admission_refusal allocation x y z error refusal)
  intro h
  cases h
  rcases refusal with hx | ⟨_, hy⟩ | ⟨_, _, hz⟩
  · exact admission_ne_denominator _ _ hx
  · exact admission_ne_denominator _ _ hy
  · exact admission_ne_denominator _ _ hz

theorem new_capacity_refusal (allocation : ConstructorAllocations) (x y z : AxisInput)
    (hx : Admitted x) (hy : Admitted y) (hz : Admitted z)
    (excess : 262144 < boxCount (conductorSizes x y z) true * boxCount (fieldSizes x y z) false) :
    BoxTransfer.new allocation (conductorAxes x y z) (fieldAxes x y z) = ok (.Err .Capacity) :=
  new_forwards_width allocation x y z (width_capacity_refusal allocation x y z hx hy hz excess)
    (by intro h; cases h)

/-- Differing registered knot lists preserve the width-based denominator refusal. -/
theorem new_denominator_refusal (allocation : ConstructorAllocations) (x y z : AxisInput)
    (hx : Admitted x) (hy : Admitted y) (hz : Admitted z)
    (overflow : U64.max < x.scale * y.scale * z.scale)
    (cap : boxCount (conductorSizes x y z) true * boxCount (fieldSizes x y z) false ≤ 262144)
    (different : ¬ Matching x y z) :
    BoxTransfer.new allocation (conductorAxes x y z) (fieldAxes x y z) = ok (.Err .Denominator) := by
  rw [new_on_denominator allocation x y z (width_denominator_refusal allocation x y z hx hy hz overflow cap),
    if_neg different]

/-- A matching overflow has exactly the same allocation outcomes, registrations,
tables and output as the width constructor on unit ticks. -/
theorem new_reduced_run (allocation : ConstructorAllocations) (x y z : AxisInput)
    (hx : Admitted x) (hy : Admitted y) (hz : Admitted z)
    (overflow : U64.max < x.scale * y.scale * z.scale)
    (cap : boxCount (conductorSizes x y z) true * boxCount (fieldSizes x y z) false ≤ 262144)
    (matching : Matching x y z) :
    BoxTransfer.new allocation (conductorAxes x y z) (fieldAxes x y z) =
      widthRun allocation (canonicalAxis x) (canonicalAxis y) (canonicalAxis z) := by
  rw [new_on_denominator allocation x y z (width_denominator_refusal allocation x y z hx hy hz overflow cap),
    if_pos matching, matching_grid_execution allocation x y z hx hy hz]

theorem canonical_sizes (x y z : AxisInput) (hx : Admitted x) (hy : Admitted y)
    (hz : Admitted z) (matching : Matching x y z) :
    conductorSizes (canonicalAxis x) (canonicalAxis y) (canonicalAxis z) = conductorSizes x y z ∧
    fieldSizes (canonicalAxis x) (canonicalAxis y) (canonicalAxis z) = fieldSizes x y z := by
  have len (a : AxisInput) (h : Admitted a) :
      Slice.len (unitGrid (Slice.len a.conductor)) = Slice.len a.conductor :=
    UScalar.eq_of_val_eq (unit_length _ h.conductor.size.2)
  rcases matching with ⟨xm, ym, zm⟩
  have c : conductorSizes (canonicalAxis x) (canonicalAxis y) (canonicalAxis z) = conductorSizes x y z := by
    simp only [conductorSizes, canonicalAxis, len x hx, len y hy, len z hz]
  refine ⟨c, ?_⟩
  change conductorSizes (canonicalAxis x) (canonicalAxis y) (canonicalAxis z) = fieldSizes x y z
  rw [c]
  simp only [conductorSizes, fieldSizes, xm, ym, zm]

/-- When the raw scale fits, success and failure both retain the width path's exact result. -/
theorem new_execution (allocation : ConstructorAllocations) (x y z : AxisInput)
    (hx : Admitted x) (hy : Admitted y) (hz : Admitted z) (fits : x.scale * y.scale * z.scale ≤ U64.max)
    (cap : boxCount (conductorSizes x y z) true * boxCount (fieldSizes x y z) false ≤ 262144) :
    ∃ result, BoxTransfer.new allocation (conductorAxes x y z) (fieldAxes x y z) = ok result ∧
      match result with
      | .Ok self => Construction x y z self
      | .Err error => error = .Allocation ∧ ¬ AllocationsAvailable allocation := by
  obtain ⟨r, raw, h⟩ := width_execution allocation x y z hx hy hz fits cap
  refine ⟨r, new_forwards_width allocation x y z raw ?_, h⟩
  intro e
  cases e
  cases h.1

theorem new_execution_available (allocation : ConstructorAllocations) (x y z : AxisInput)
    (hx : Admitted x) (hy : Admitted y) (hz : Admitted z) (fits : x.scale * y.scale * z.scale ≤ U64.max)
    (cap : boxCount (conductorSizes x y z) true * boxCount (fieldSizes x y z) false ≤ 262144)
    (available : AllocationsAvailable allocation) :
    ∃ self, BoxTransfer.new allocation (conductorAxes x y z) (fieldAxes x y z) = ok (.Ok self) ∧
      Construction x y z self := by
  obtain ⟨s, run, reg⟩ := width_execution_available allocation x y z hx hy hz fits cap available
  exact ⟨s, new_forwards_width allocation x y z run (by intro h; cases h), reg⟩

theorem new_reduced_execution (allocation : ConstructorAllocations) (x y z : AxisInput)
    (hx : Admitted x) (hy : Admitted y) (hz : Admitted z) (overflow : U64.max < x.scale * y.scale * z.scale)
    (cap : boxCount (conductorSizes x y z) true * boxCount (fieldSizes x y z) false ≤ 262144)
    (matching : Matching x y z) :
    ∃ result, BoxTransfer.new allocation (conductorAxes x y z) (fieldAxes x y z) = ok result ∧
      match result with
      | .Ok self => Construction (canonicalAxis x) (canonicalAxis y) (canonicalAxis z) self ∧
          self.denominator.val = 8
      | .Err error => error = .Allocation ∧ ¬ AllocationsAvailable allocation := by
  obtain ⟨cs, fs⟩ := canonical_sizes x y z hx hy hz matching
  have scale : (canonicalAxis x).scale * (canonicalAxis y).scale * (canonicalAxis z).scale = 8 := by
    rw [canonical_scale _ hx, canonical_scale _ hy, canonical_scale _ hz]
  obtain ⟨r, run, h⟩ := width_execution allocation _ _ _ (canonical_admitted _ hx)
    (canonical_admitted _ hy) (canonical_admitted _ hz) (scale ▸ (by rw [U64.max_eq]; decide))
    (by rwa [cs, fs])
  refine ⟨r,(new_reduced_run allocation x y z hx hy hz overflow cap matching).trans run, ?_⟩
  cases r with
  | Err _ => exact h
  | Ok self => exact ⟨h, (Construction.denominator h).trans scale⟩

theorem new_reduced_available (allocation : ConstructorAllocations) (x y z : AxisInput)
    (hx : Admitted x) (hy : Admitted y) (hz : Admitted z) (overflow : U64.max < x.scale * y.scale * z.scale)
    (cap : boxCount (conductorSizes x y z) true * boxCount (fieldSizes x y z) false ≤ 262144)
    (matching : Matching x y z) (available : AllocationsAvailable allocation) :
    ∃ self, BoxTransfer.new allocation (conductorAxes x y z) (fieldAxes x y z) = ok (.Ok self) ∧
      Construction (canonicalAxis x) (canonicalAxis y) (canonicalAxis z) self ∧ self.denominator.val = 8 := by
  obtain ⟨r, run, h⟩ := new_reduced_execution allocation x y z hx hy hz overflow cap matching
  cases r with
  | Ok self => exact ⟨self, run, h⟩
  | Err _ => exact (h.2 available).elim

private theorem admitted_of_success (allocation : ConstructorAllocations) (x y z : AxisInput)
    (self : BoxTransfer)
    (ran : BoxTransfer.new allocation (conductorAxes x y z) (fieldAxes x y z) = ok (.Ok self)) :
    Admitted x ∧ Admitted y ∧ Admitted z := by
  have xAdmitted : Admitted x := by
    rcases admission_or_refusal x .X with admitted | ⟨error, refused⟩
    · exact admitted
    · exact (refusal_excludes_success ran
        (new_admission_refusal allocation x y z error (Or.inl refused))).elim
  have yAdmitted : Admitted y := by
    rcases admission_or_refusal y .Y with admitted | ⟨error, refused⟩
    · exact admitted
    · exact (refusal_excludes_success ran
        (new_admission_refusal allocation x y z error (Or.inr (Or.inl ⟨xAdmitted, refused⟩)))).elim
  have zAdmitted : Admitted z := by
    rcases admission_or_refusal z .Z with admitted | ⟨error, refused⟩
    · exact admitted
    · exact (refusal_excludes_success ran
        (new_admission_refusal allocation x y z error (Or.inr (Or.inr ⟨xAdmitted, yAdmitted, refused⟩)))).elim
  exact ⟨xAdmitted, yAdmitted, zAdmitted⟩

theorem Construction.face_count {x y z : AxisInput} {self : BoxTransfer}
    (construction : Construction x y z self) :
    self.faces.val.length = boxCount (conductorSizes x y z) true := by
  simpa only [List.length_map, boxOrder_length] using
    congrArg List.length (Construction.facesOrdered construction)

theorem Construction.edge_count {x y z : AxisInput} {self : BoxTransfer}
    (construction : Construction x y z self) :
    self.edges.val.length = boxCount (fieldSizes x y z) false := by
  simpa only [List.length_map, boxOrder_length] using
    congrArg List.length (Construction.edgesOrdered construction)

/-- Every public success has admitted grids and passed the pair cap.
A large raw scale requires equality of all three registered knot pairs. -/
theorem new_conditions (allocation : ConstructorAllocations) (x y z : AxisInput) (self : BoxTransfer)
    (ran : BoxTransfer.new allocation (conductorAxes x y z) (fieldAxes x y z) = ok (.Ok self)) :
    Admitted x ∧ Admitted y ∧ Admitted z ∧
      boxCount (conductorSizes x y z) true * boxCount (fieldSizes x y z) false ≤ 262144 ∧
      (x.scale * y.scale * z.scale ≤ U64.max ∨ Matching x y z) := by
  obtain ⟨hx, hy, hz⟩ := admitted_of_success allocation x y z self ran
  have cap : boxCount (conductorSizes x y z) true * boxCount (fieldSizes x y z) false ≤ 262144 := by
    by_contra! excess
    exact refusal_excludes_success ran (new_capacity_refusal allocation x y z hx hy hz excess)
  refine ⟨hx, hy, hz, cap, ?_⟩
  by_cases fits : x.scale * y.scale * z.scale ≤ U64.max
  · exact Or.inl fits
  · right
    by_contra different
    exact refusal_excludes_success ran
      (new_denominator_refusal allocation x y z hx hy hz (Nat.lt_of_not_ge fits) cap different)

/-- For a representable raw scale, public success retains the original width multiples and tables. -/
theorem construction_of_new (allocation : ConstructorAllocations) (x y z : AxisInput) (self : BoxTransfer)
    (ran : BoxTransfer.new allocation (conductorAxes x y z) (fieldAxes x y z) = ok (.Ok self))
    (fits : x.scale * y.scale * z.scale ≤ U64.max) : Construction x y z self := by
  obtain ⟨hx, hy, hz, cap, _⟩ := new_conditions allocation x y z self ran
  obtain ⟨result, execution, construction⟩ := new_execution allocation x y z hx hy hz fits cap
  have actual : result = .Ok self := Result.ok.inj (execution.symm.trans ran)
  rw [actual] at construction
  exact construction

/-- The raw scale selects exactly one of the two public representations on success. -/
theorem construction_cases (allocation : ConstructorAllocations) (x y z : AxisInput) (self : BoxTransfer)
    (ran : BoxTransfer.new allocation (conductorAxes x y z) (fieldAxes x y z) = ok (.Ok self)) :
    (x.scale * y.scale * z.scale ≤ U64.max ∧ Construction x y z self) ∨
    (U64.max < x.scale * y.scale * z.scale ∧ Matching x y z ∧
      Construction (canonicalAxis x) (canonicalAxis y) (canonicalAxis z) self ∧
      self.denominator.val = 8) := by
  by_cases fits : x.scale * y.scale * z.scale ≤ U64.max
  · exact Or.inl ⟨fits, construction_of_new allocation x y z self ran fits⟩
  obtain ⟨hx, hy, hz, cap, either⟩ := new_conditions allocation x y z self ran
  have matching := either.resolve_left fits
  have overflow := Nat.lt_of_not_ge fits
  obtain ⟨r, run, registered⟩ := new_reduced_execution allocation x y z hx hy hz overflow cap matching
  have actual : r = .Ok self := Result.ok.inj (run.symm.trans ran)
  rw [actual] at registered
  exact Or.inr ⟨overflow, matching, registered⟩

/-- Successful instances on either path supply both action prerequisites. -/
theorem new_success (allocation : ConstructorAllocations) (x y z : AxisInput) (self : BoxTransfer)
    (ran : BoxTransfer.new allocation (conductorAxes x y z) (fieldAxes x y z) = ok (.Ok self)) :
    Constructed self := by
  rcases construction_cases allocation x y z self ran with ⟨_, raw⟩ | ⟨_, _, reduced, _⟩
  · exact Construction.toConstructed raw
  · exact Construction.toConstructed reduced

theorem new_denominator_positive (allocation : ConstructorAllocations) (x y z : AxisInput) (self : BoxTransfer)
    (ran : BoxTransfer.new allocation (conductorAxes x y z) (fieldAxes x y z) = ok (.Ok self)) :
    0 < self.denominator.val := by
  rcases construction_cases allocation x y z self ran with ⟨_, raw⟩ | ⟨_, _, _, eight⟩
  · obtain ⟨hx, hy, hz, _, _⟩ := new_conditions allocation x y z self ran
    have positive (a : AxisInput) (h : Admitted a) : 0 < a.scale :=
      Nat.mul_pos (Nat.mul_pos (by decide) (widthLCM_positive _ h.conductor.ordered))
        (widthLCM_positive _ h.field.ordered)
    rw [Construction.denominator raw]
    exact Nat.mul_pos (Nat.mul_pos (positive x hx) (positive y hy)) (positive z hz)
  · omega

end Max.BoxTransferConstructor

/-- info: 'Max.BoxTransferConstructor.new_forwards_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxTransferConstructor.new_forwards_width

/-- info: 'Max.BoxTransferConstructor.new_denominator_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxTransferConstructor.new_denominator_refusal

/-- info: 'Max.BoxTransferConstructor.new_reduced_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxTransferConstructor.new_reduced_run

/-- info: 'Max.BoxTransferConstructor.new_reduced_available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxTransferConstructor.new_reduced_available

/-- info: 'Max.BoxTransferConstructor.construction_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxTransferConstructor.construction_cases

/-- info: 'Max.BoxTransferConstructor.new_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxTransferConstructor.new_success
