import Max.Arithmetic.BoxTransferAdmission
import Max.Arithmetic.BoxTransferWidth
import Max.Arithmetic.BoxTransferRegistrations

/-! Raw grid admission, checked scales, and table forwarding for the native constructor. -/

namespace Max.BoxTransferConstructor

open Aeneas Aeneas.Std Result WP MaxBoxTransferSource
open MaxBoxTransferSource.transfer Max.BoxTransferAdmission Max.BoxTransferAssembly
open Max.BoxTransferGeometry Max.BoxTransferWidth Max.BoxTransferEntities
open Max.BoxTransferRegistrations Max.RegisteredBoxTransfer
open core.result.Result.Insts.CoreOpsTry (branch)
open core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible (from_residual)

set_option autoImplicit false

structure AxisInput where
  conductor : Slice U16
  field : Slice U16

def AxisInput.scale (data : AxisInput) : Nat :=
  axisScale (widthLCM data.conductor) (widthLCM data.field)

/-- Both knot grids are valid and describe the same support. -/
structure Admitted (data : AxisInput) : Prop where
  conductor : ValidGrid data.conductor
  field : ValidGrid data.field
  support : SameSupport data.conductor data.field

/-- The represented multiples are the least common multiples of the adjacent widths. -/
structure AxisWidths (data : AxisInput) (conductor field : U64) : Prop where
  conductorLCM : conductor.val = widthLCM data.conductor
  fieldLCM : field.val = widthLCM data.field
  conductorScale : GridScale data.conductor conductor
  fieldScale : GridScale data.field field

/-- A returned table was assembled at the least common widths of its input grids. -/
def AxisAssembledAtLCM (data : AxisInput) (table : AxisMeasures) : Prop :=
  ∃ c f : U64, AxisWidths data c f ∧ AxisAssembled table data.conductor data.field c f

private theorem scale_positive {data : AxisInput} (admitted : Admitted data) : 0 < data.scale :=
  Nat.mul_pos (Nat.mul_pos (by decide) (widthLCM_positive _ admitted.conductor.ordered))
    (widthLCM_positive _ admitted.field.ordered)

private theorem checked_mul64 (x y : U64) (fits : x.val * y.val ≤ U64.max) :
    ∃ out : U64, U64.checked_mul x y = some out ∧ out.val = x.val * y.val := by
  obtain ⟨out, ran, value⟩ := spec_imp_exists (U64.mul_spec fits)
  refine ⟨out, ?_, value⟩
  change Option.ofResult (x * y) = some out
  rw [ran]
  rfl

private theorem checked_mul64_overflow (x y : U64) (overflow : U64.max < x.val * y.val) :
    U64.checked_mul x y = none := by
  have spec := U64.checked_mul_bv_spec x y
  cases run : U64.checked_mul x y with
  | none => rfl
  | some out =>
    rw [run] at spec
    exact (Nat.not_lt_of_ge spec.1 overflow).elim

/-- A representable exact scale registers the two native least width multiples. -/
theorem register_scale_execution (data : AxisInput)
    (cValid : ValidGrid data.conductor) (fValid : ValidGrid data.field)
    (fits : data.scale ≤ U64.max) :
    ∃ c f scale : U64, register_scale data.conductor data.field =
      ok (.Ok (c, f, scale)) ∧ scale.val = data.scale ∧ AxisWidths data c f := by
  have posC := widthLCM_positive data.conductor cValid.ordered
  have posF := widthLCM_positive data.field fValid.ordered
  have twiceFits : 2 * widthLCM data.conductor ≤ U64.max :=
    (Nat.le_mul_of_pos_right _ posF).trans fits
  have cFits : widthLCM data.conductor ≤ U64.max :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans twiceFits
  have fFits : widthLCM data.field ≤ U64.max :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide : 0 < 2) posC)).trans fits
  obtain ⟨c, cRun, cVal, cScale⟩ := common_width_fits data.conductor cValid cFits
  obtain ⟨f, fRun, fVal, fScale⟩ := common_width_fits data.field fValid fFits
  have twiceEq : c.val * (2#u64 : U64).val = 2 * widthLCM data.conductor := by
    change c.val * 2 = _
    rw [cVal, Nat.mul_comm]
  obtain ⟨twice, twiceRun, twiceVal⟩ := checked_mul64 c 2#u64 (twiceEq ▸ twiceFits)
  have scaleEq : twice.val * f.val = data.scale := by
    rw [twiceVal, twiceEq, fVal]
    rfl
  obtain ⟨scale, scaleRun, scaleVal⟩ := checked_mul64 twice f (scaleEq ▸ fits)
  exact ⟨c, f, scale, by simp [register_scale, cRun, fRun, lift, twiceRun, scaleRun],
    scaleVal.trans scaleEq, ⟨cVal, fVal, cScale, fScale⟩⟩

private theorem register_scale_overflow (data : AxisInput)
    (cValid : ValidGrid data.conductor) (fValid : ValidGrid data.field)
    (overflow : U64.max < data.scale) :
    register_scale data.conductor data.field = ok (.Err .Denominator) := by
  by_cases cOverflow : U64.max < widthLCM data.conductor
  · have cRun := common_width_overflow data.conductor cValid cOverflow
    simp [register_scale, cRun]
  obtain ⟨c, cRun, cVal, _⟩ :=
    common_width_fits data.conductor cValid (Nat.le_of_not_gt cOverflow)
  by_cases fOverflow : U64.max < widthLCM data.field
  · have fRun := common_width_overflow data.field fValid fOverflow
    simp [register_scale, cRun, fRun]
  obtain ⟨f, fRun, fVal, _⟩ :=
    common_width_fits data.field fValid (Nat.le_of_not_gt fOverflow)
  by_cases twiceOverflow : U64.max < c.val * (2#u64 : U64).val
  · simp [register_scale, cRun, fRun, lift, checked_mul64_overflow c 2#u64 twiceOverflow]
  obtain ⟨twice, twiceRun, twiceVal⟩ := checked_mul64 c 2#u64 (Nat.le_of_not_gt twiceOverflow)
  have scaleEq : twice.val * f.val = data.scale := by
    rw [twiceVal, cVal, fVal]
    change (widthLCM data.conductor * 2) * widthLCM data.field =
      (2 * widthLCM data.conductor) * widthLCM data.field
    rw [Nat.mul_comm (widthLCM data.conductor) 2]
  simp [register_scale, cRun, fRun, lift, twiceRun, checked_mul64_overflow twice f (scaleEq ▸ overflow)]

/-- On valid grids, the native scale registration refuses exactly the unrepresentable scales. -/
theorem register_scale_denominator_iff (data : AxisInput)
    (cValid : ValidGrid data.conductor) (fValid : ValidGrid data.field) :
    register_scale data.conductor data.field = ok (.Err .Denominator) ↔ U64.max < data.scale := by
  constructor
  · intro refused
    by_contra! fits
    obtain ⟨_, _, _, ran, _, _⟩ := register_scale_execution data cValid fValid fits
    rw [ran] at refused
    cases refused
  · exact register_scale_overflow data cValid fValid

def conductorAxes (x y z : AxisInput) : Std.Array (Slice U16) 3#usize :=
  Array.make 3#usize [x.conductor, y.conductor, z.conductor]

def fieldAxes (x y z : AxisInput) : Std.Array (Slice U16) 3#usize :=
  Array.make 3#usize [x.field, y.field, z.field]

def conductorSizes (x y z : AxisInput) : Std.Array Usize 3#usize :=
  Array.make 3#usize [Slice.len x.conductor, Slice.len y.conductor, Slice.len z.conductor]

def fieldSizes (x y z : AxisInput) : Std.Array Usize 3#usize :=
  Array.make 3#usize [Slice.len x.field, Slice.len y.field, Slice.len z.field]

/-- The axis inputs in Cartesian order. -/
abbrev axisInput (x y z : AxisInput) : Dimension → AxisInput := ![x, y, z]

theorem valid_conductor_sizes (x y z : AxisInput)
    (hx : Admitted x) (hy : Admitted y) (hz : Admitted z) : ValidSizes (conductorSizes x y z) := by
  intro d
  fin_cases d <;> first | exact hx.conductor.size | exact hy.conductor.size | exact hz.conductor.size

theorem valid_field_sizes (x y z : AxisInput)
    (hx : Admitted x) (hy : Admitted y) (hz : Admitted z) : ValidSizes (fieldSizes x y z) := by
  intro d
  fin_cases d <;> first | exact hx.field.size | exact hy.field.size | exact hz.field.size

/-- The returned native instance satisfies the arithmetic conditions for both actions. -/
structure Constructed (self : BoxTransfer) : Prop where
  registered : Registered self.measures (alloc.vec.Vec.deref self.faces) (alloc.vec.Vec.deref self.edges)
  faceCapacity : (alloc.vec.Vec.deref self.faces).length ≤ 2 ^ 18
  edgeCapacity : (alloc.vec.Vec.deref self.edges).length ≤ 2 ^ 18

/-- Complete registration and table information from a successful native constructor. -/
structure Construction (x y z : AxisInput) (self : BoxTransfer) : Prop extends Constructed self where
  facesOrdered : self.faces.val.map entityIndex = boxOrder (conductorSizes x y z) true
  edgesOrdered : self.edges.val.map entityIndex = boxOrder (fieldSizes x y z) false
  assembled : ∀ d : Dimension, AxisAssembledAtLCM (axisInput x y z d) (slot self.measures d)
  denominator : self.denominator.val = x.scale * y.scale * z.scale

/-- Each native allocation attempted by the constructor can succeed. -/
structure AllocationsAvailable (allocation : ConstructorAllocations) : Prop where
  tables : ∀ a, allocation.tables a = (true, true)
  faces : allocation.faces = true
  edges : allocation.edges = true

theorem axis_reads (x y z : AxisInput) :
    Array.index_usize (conductorAxes x y z) 0#usize = ok x.conductor ∧
    Array.index_usize (conductorAxes x y z) 1#usize = ok y.conductor ∧
    Array.index_usize (conductorAxes x y z) 2#usize = ok z.conductor ∧
    Array.index_usize (fieldAxes x y z) 0#usize = ok x.field ∧
    Array.index_usize (fieldAxes x y z) 1#usize = ok y.field ∧
    Array.index_usize (fieldAxes x y z) 2#usize = ok z.field :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The original registration before the matching-grid fallback. -/
abbrev widthRun (allocation : ConstructorAllocations) (x y z : AxisInput) :=
  BoxTransfer.width_scaled allocation x.conductor y.conductor z.conductor x.field y.field z.field

/-- The first rejected axis determines the constructor's result before any count or allocation. -/
theorem width_admission_refusal (allocation : ConstructorAllocations)
    (x y z : AxisInput) (error : BoxTransferError)
    (refusal : admissionOutcome x.conductor x.field .X = .Err error ∨
      (Admitted x ∧ admissionOutcome y.conductor y.field .Y = .Err error) ∨
      (Admitted x ∧ Admitted y ∧ admissionOutcome z.conductor z.field .Z = .Err error)) :
    widthRun allocation x y z = ok (.Err error) := by
  rcases refusal with refusedX | ⟨validX, refusedY⟩ | ⟨validX, validY, refusedZ⟩
  · simp [widthRun, BoxTransfer.width_scaled,
      admit_axis_execution x.conductor x.field .X, refusedX, branch, from_residual]
  · have xRun := admit_axis_success .X validX.conductor validX.field validX.support
    simp [widthRun, BoxTransfer.width_scaled, xRun,
      admit_axis_execution y.conductor y.field .Y, refusedY, branch, from_residual]
  · have xRun := admit_axis_success .X validX.conductor validX.field validX.support
    have yRun := admit_axis_success .Y validY.conductor validY.field validY.support
    simp [widthRun, BoxTransfer.width_scaled, xRun, yRun,
      admit_axis_execution z.conductor z.field .Z, refusedZ, branch, from_residual]

private theorem checked_mul_size (x y : Usize) (fits : x.val * y.val ≤ Usize.max) :
    ∃ out : Usize, Usize.checked_mul x y = some out ∧ out.val = x.val * y.val := by
  obtain ⟨out, ran, value⟩ := spec_imp_exists (Usize.mul_spec fits)
  refine ⟨out, ?_, value⟩
  change Option.ofResult (x * y) = some out
  rw [ran]
  rfl

theorem max_pairs_execution : ∃ bound : Usize, MAX_PAIRS = ok bound ∧ bound.val = 262144 := by
  have bits : Usize.numBits = 32 ∨ Usize.numBits = 64 := by
    rw [Usize.numBits]
    exact System.Platform.numBits_eq
  have shiftFits : (18#i32 : I32).val < System.Platform.numBits := by
    change (18 : Int) < (System.Platform.numBits : Int)
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have size : 262144 < Usize.size := by
    rw [Usize.size]
    rcases bits with h | h <;> rw [h] <;> decide
  obtain ⟨bound, ran, value, _⟩ := spec_imp_exists
    (Usize.ShiftLeft_IScalar_spec 1#usize 18#i32 (by decide) shiftFits)
  refine ⟨bound, by rw [MAX_PAIRS.eq_1]; exact ran, ?_⟩
  rw [value]
  change 262144 % Usize.size = 262144
  exact Nat.mod_eq_of_lt size

private theorem accepted_pair_cap (faceCount edgeCount : Usize)
    (cap : faceCount.val * edgeCount.val ≤ 262144) :
    ∃ pairs limit : Usize,
      Usize.checked_mul faceCount edgeCount = some pairs ∧ MAX_PAIRS = ok limit ∧
      pairs.val ≤ limit.val := by
  obtain ⟨limit, limitRun, limitVal⟩ := max_pairs_execution
  have withinLimit : faceCount.val * edgeCount.val ≤ limit.val := limitVal ▸ cap
  have limitFits : limit.val ≤ Usize.max := by scalar_tac
  obtain ⟨pairs, pairRun, pairVal⟩ :=
    checked_mul_size faceCount edgeCount (withinLimit.trans limitFits)
  exact ⟨pairs, limit, pairRun, limitRun, pairVal ▸ withinLimit⟩

/-- A combined denominator above the word limit is refused before table or
registration allocation, for any allocation outcomes. -/
theorem width_denominator_refusal (allocation : ConstructorAllocations) (x y z : AxisInput)
    (xAdmitted : Admitted x) (yAdmitted : Admitted y) (zAdmitted : Admitted z)
    (overflow : U64.max < x.scale * y.scale * z.scale)
    (pairCap : boxCount (conductorSizes x y z) true * boxCount (fieldSizes x y z) false ≤ 262144) :
    widthRun allocation x y z =
      ok (.Err .Denominator) := by
  have xShape := admit_axis_success .X xAdmitted.conductor xAdmitted.field xAdmitted.support
  have yShape := admit_axis_success .Y yAdmitted.conductor yAdmitted.field yAdmitted.support
  have zShape := admit_axis_success .Z zAdmitted.conductor zAdmitted.field zAdmitted.support
  obtain ⟨faceCount, faceCountRun, faceCountVal⟩ := entity_count_execution (conductorSizes x y z)
    true (valid_conductor_sizes x y z xAdmitted yAdmitted zAdmitted)
  obtain ⟨edgeCount, edgeCountRun, edgeCountVal⟩ := entity_count_execution (fieldSizes x y z)
    false (valid_field_sizes x y z xAdmitted yAdmitted zAdmitted)
  have countCap : faceCount.val * edgeCount.val ≤ 262144 := by
    rw [faceCountVal, edgeCountVal]
    exact pairCap
  obtain ⟨pairs, limit, pairRun, limitRun, noRefusal⟩ := accepted_pair_cap faceCount edgeCount countCap
  have underCap : ¬ limit.val < pairs.val := Nat.not_lt_of_ge noRefusal
  simp only [widthRun, BoxTransfer.width_scaled, xShape, yShape, zShape,
    bind_tc_ok, branch]
  simp [← show conductorSizes x y z = Array.make 3#usize [Slice.len x.conductor,
           Slice.len y.conductor, Slice.len z.conductor] from rfl,
    ← show fieldSizes x y z = Array.make 3#usize [Slice.len x.field,
           Slice.len y.field, Slice.len z.field] from rfl,
    faceCountRun, edgeCountRun, pairRun, limitRun, lift]
  rw [if_neg underCap]
  by_cases xOverflow : U64.max < x.scale
  · have xRun := register_scale_overflow x xAdmitted.conductor xAdmitted.field xOverflow
    simp [xRun, from_residual]
  obtain ⟨_, _, dx, xRun, dxVal, _⟩ := register_scale_execution x xAdmitted.conductor
    xAdmitted.field (Nat.le_of_not_gt xOverflow)
  simp [xRun]
  by_cases yOverflow : U64.max < y.scale
  · have yRun := register_scale_overflow y yAdmitted.conductor yAdmitted.field yOverflow
    simp [yRun, from_residual]
  obtain ⟨_, _, dy, yRun, dyVal, _⟩ := register_scale_execution y yAdmitted.conductor
    yAdmitted.field (Nat.le_of_not_gt yOverflow)
  simp [yRun]
  by_cases zOverflow : U64.max < z.scale
  · have zRun := register_scale_overflow z zAdmitted.conductor zAdmitted.field zOverflow
    simp [zRun, from_residual]
  obtain ⟨_, _, dz, zRun, dzVal, _⟩ := register_scale_execution z zAdmitted.conductor
    zAdmitted.field (Nat.le_of_not_gt zOverflow)
  simp [zRun]
  by_cases xyOverflow : U64.max < x.scale * y.scale
  · have xyRun := checked_mul64_overflow dx dy (by rwa [dxVal, dyVal])
    simp [xyRun]
  obtain ⟨dxy, xyRun, dxyVal⟩ :=
    checked_mul64 dx dy (by rw [dxVal, dyVal]; exact Nat.le_of_not_gt xyOverflow)
  have divisorRun := checked_mul64_overflow dxy dz (by rwa [dxyVal, dxVal, dyVal, dzVal])
  simp [xyRun, divisorRun]

private theorem construction (x y z : AxisInput)
    (xAdmitted : Admitted x) (yAdmitted : Admitted y) (zAdmitted : Admitted z)
    {cx fx cy fy cz fz : U64}
    (widthsX : AxisWidths x cx fx) (widthsY : AxisWidths y cy fy) (widthsZ : AxisWidths z cz fz)
    {tableX tableY tableZ : AxisMeasures}
    (assembledX : AxisAssembled tableX x.conductor x.field cx fx)
    (assembledY : AxisAssembled tableY y.conductor y.field cy fy)
    (assembledZ : AxisAssembled tableZ z.conductor z.field cz fz)
    {faces edges : alloc.vec.Vec BoxIndex}
    (faceOrder : faces.val.map entityIndex = boxOrder (conductorSizes x y z) true)
    (edgeOrder : edges.val.map entityIndex = boxOrder (fieldSizes x y z) false)
    (faceLength : faces.length = boxCount (conductorSizes x y z) true)
    (edgeLength : edges.length = boxCount (fieldSizes x y z) false)
    {divisor : U64} (divisorExact : divisor.val = x.scale * y.scale * z.scale)
    (denominator : x.scale * y.scale * z.scale ≤ U64.max)
    (pairCap : boxCount (conductorSizes x y z) true * boxCount (fieldSizes x y z) false ≤ 262144) :
    Construction x y z ⟨faces, edges, Array.make 3#usize [tableX, tableY, tableZ], divisor⟩ := by
  let conductor (d : Dimension) := (axisInput x y z d).conductor
  let field (d : Dimension) := (axisInput x y z d).field
  let cMultiples : Dimension → U64 := ![cx, cy, cz]
  let fMultiples : Dimension → U64 := ![fx, fy, fz]
  let tables := Array.make 3#usize [tableX, tableY, tableZ]
  have cLength (d : Dimension) : (slot (conductorSizes x y z) d).val = (conductor d).length := by
    fin_cases d <;> rfl
  have fLength (d : Dimension) : (slot (fieldSizes x y z) d).val = (field d).length := by
    fin_cases d <;> rfl
  have fSize (d : Dimension) : 2 ≤ (field d).length := by
    fin_cases d <;> first | exact xAdmitted.field.size.1 | exact yAdmitted.field.size.1 |
      exact zAdmitted.field.size.1
  have tableSpec (d : Dimension) :
      AxisAssembled (slot tables d) (conductor d) (field d) (cMultiples d) (fMultiples d) := by
    fin_cases d <;> first | exact assembledX | exact assembledY | exact assembledZ
  have scaleExact (d : Dimension) :
      axisScale (cMultiples d).val (fMultiples d).val = (axisInput x y z d).scale := by
    fin_cases d
    · exact congrArg₂ axisScale widthsX.conductorLCM widthsX.fieldLCM
    · exact congrArg₂ axisScale widthsY.conductorLCM widthsY.fieldLCM
    · exact congrArg₂ axisScale widthsZ.conductorLCM widthsZ.fieldLCM
  have positive (d : Dimension) : 0 < axisScale (cMultiples d).val (fMultiples d).val := by
    rw [scaleExact]
    fin_cases d <;> first | exact scale_positive xAdmitted | exact scale_positive yAdmitted |
      exact scale_positive zAdmitted
  have fits : tensorScale (fun d => axisScale (cMultiples d).val (fMultiples d).val) ≤ U64.max := by
    simp only [tensorScale, scaleExact]
    change x.scale * y.scale * z.scale ≤ U64.max
    exact denominator
  have registered := registered_from_assembled tables conductor field cMultiples fMultiples
    (alloc.vec.Vec.deref faces) (alloc.vec.Vec.deref edges) tableSpec fSize positive fits
    (fun face faceMember edge edgeMember aligned =>
      pair_bounds conductor field (conductorSizes x y z) (fieldSizes x y z) cLength fLength face edge
        (in_bounds faces.val (conductorSizes x y z) true faceOrder face faceMember)
        (in_bounds edges.val (fieldSizes x y z) false edgeOrder edge edgeMember) aligned)
  have positiveFaces := boxCount_positive (conductorSizes x y z) true
    (valid_conductor_sizes x y z xAdmitted yAdmitted zAdmitted)
  have positiveEdges := boxCount_positive (fieldSizes x y z) false
    (valid_field_sizes x y z xAdmitted yAdmitted zAdmitted)
  have capFaces : faces.length ≤ 2 ^ 18 := by
    rw [faceLength]
    exact (Nat.le_mul_of_pos_right _ positiveEdges).trans pairCap
  have capEdges : edges.length ≤ 2 ^ 18 := by
    rw [edgeLength]
    exact (Nat.le_mul_of_pos_left _ positiveFaces).trans pairCap
  refine ⟨⟨registered, capFaces, capEdges⟩, faceOrder, edgeOrder, ?_, divisorExact⟩
  intro d
  fin_cases d
  · exact ⟨cx, fx, widthsX, assembledX⟩
  · exact ⟨cy, fy, widthsY, assembledY⟩
  · exact ⟨cz, fz, widthsZ, assembledZ⟩

private theorem measure_axis (allocation : Bool × Bool) (data : AxisInput)
    {c f : U64} (widths : AxisWidths data c f) (fits : data.scale ≤ U64.max) :
    ∃ result, measures allocation data.conductor data.field c f = ok result ∧
    match result with
    | .Ok table => AxisAssembled table data.conductor data.field c f
    | .Err error => error = .Allocation ∧ allocation ≠ (true, true) := by
  apply measures_execution allocation data.conductor data.field c f
    widths.conductorScale widths.fieldScale
  rw [widths.conductorLCM, widths.fieldLCM]
  exact fits

private theorem register_boxes (allocate : Bool) (knots : Array Usize 3#usize) (face : Bool)
    (count : Usize) (valid : ValidSizes knots) (exactCount : count.val = boxCount knots face) :
    ∃ result, registrations allocate knots face count = ok result ∧
    match result with
    | .Ok entries => entries.val.map entityIndex = boxOrder knots face ∧ entries.length = count.val
    | .Err error => error = .Allocation ∧ allocate = false := by
  cases allocate
  · exact ⟨.Err .Allocation, registrations_allocation knots face count, rfl, rfl⟩
  · obtain ⟨entries, run, order, length⟩ := registrations_execution knots face count valid exactCount
    exact ⟨.Ok entries, run, order, length⟩

/-- On valid grids within the pair cap and denominator range, the constructor
either returns its registered tables and lists or reports an allocation refusal. -/
theorem width_execution (allocation : ConstructorAllocations) (x y z : AxisInput)
    (xAdmitted : Admitted x) (yAdmitted : Admitted y) (zAdmitted : Admitted z)
    (denominator : x.scale * y.scale * z.scale ≤ U64.max)
    (pairCap : boxCount (conductorSizes x y z) true * boxCount (fieldSizes x y z) false ≤ 262144) :
    ∃ result, widthRun allocation x y z = ok result ∧
      match result with
      | .Ok self => Construction x y z self
      | .Err error => error = .Allocation ∧ ¬ AllocationsAvailable allocation := by
  have posX := scale_positive xAdmitted
  have posY := scale_positive yAdmitted
  have posZ := scale_positive zAdmitted
  have xyFits := (Nat.le_mul_of_pos_right (x.scale * y.scale) posZ).trans denominator
  have xFits := (Nat.le_mul_of_pos_right x.scale posY).trans xyFits
  have yFits := (Nat.le_mul_of_pos_left y.scale posX).trans xyFits
  have zFits := (Nat.le_mul_of_pos_left z.scale (Nat.mul_pos posX posY)).trans denominator
  have xShape := admit_axis_success .X xAdmitted.conductor xAdmitted.field xAdmitted.support
  have yShape := admit_axis_success .Y yAdmitted.conductor yAdmitted.field yAdmitted.support
  have zShape := admit_axis_success .Z zAdmitted.conductor zAdmitted.field zAdmitted.support
  have validC := valid_conductor_sizes x y z xAdmitted yAdmitted zAdmitted
  have validF := valid_field_sizes x y z xAdmitted yAdmitted zAdmitted
  obtain ⟨faceCount, faceCountRun, faceCountVal⟩ :=
    entity_count_execution (conductorSizes x y z) true validC
  obtain ⟨edgeCount, edgeCountRun, edgeCountVal⟩ :=
    entity_count_execution (fieldSizes x y z) false validF
  have countCap : faceCount.val * edgeCount.val ≤ 262144 := by
    rw [faceCountVal, edgeCountVal]
    exact pairCap
  obtain ⟨pairs, limit, pairRun, limitRun, noRefusal⟩ := accepted_pair_cap faceCount edgeCount countCap
  have underCap : ¬ limit.val < pairs.val := Nat.not_lt_of_ge noRefusal
  obtain ⟨cx, fx, dx, scaleX, dxVal, widthsX⟩ :=
    register_scale_execution x xAdmitted.conductor xAdmitted.field xFits
  obtain ⟨cy, fy, dy, scaleY, dyVal, widthsY⟩ :=
    register_scale_execution y yAdmitted.conductor yAdmitted.field yFits
  obtain ⟨cz, fz, dz, scaleZ, dzVal, widthsZ⟩ :=
    register_scale_execution z zAdmitted.conductor zAdmitted.field zFits
  obtain ⟨dxy, productXY, dxyVal⟩ := checked_mul64 dx dy (by rwa [dxVal, dyVal])
  obtain ⟨divisor, productAll, divisorVal⟩ :=
    checked_mul64 dxy dz (by rwa [dxyVal, dxVal, dyVal, dzVal])
  obtain ⟨resultX, measureX, tableProofX⟩ := measure_axis (allocation.tables .X) x widthsX xFits
  obtain ⟨resultY, measureY, tableProofY⟩ := measure_axis (allocation.tables .Y) y widthsY yFits
  obtain ⟨resultZ, measureZ, tableProofZ⟩ := measure_axis (allocation.tables .Z) z widthsZ zFits
  obtain ⟨faceResult, faceRun, faceProof⟩ :=
    register_boxes allocation.faces (conductorSizes x y z) true faceCount validC faceCountVal
  obtain ⟨edgeResult, edgeRun, edgeProof⟩ :=
    register_boxes allocation.edges (fieldSizes x y z) false edgeCount validF edgeCountVal
  simp only [widthRun, BoxTransfer.width_scaled, xShape, yShape, zShape,
    bind_tc_ok, branch]
  simp [← show conductorSizes x y z = Array.make 3#usize [Slice.len x.conductor,
           Slice.len y.conductor, Slice.len z.conductor] from rfl,
    ← show fieldSizes x y z = Array.make 3#usize [Slice.len x.field,
           Slice.len y.field, Slice.len z.field] from rfl,
    faceCountRun, edgeCountRun, pairRun, limitRun, scaleX, scaleY, scaleZ, productXY, productAll,
    measureX, measureY, measureZ, faceRun, edgeRun, lift]
  rw [if_neg underCap]
  cases resultX with
  | Err failure =>
    obtain ⟨rfl, unavailable⟩ := tableProofX
    exact ⟨.Err .Allocation, by simp [from_residual], rfl, fun ready => unavailable (ready.tables .X)⟩
  | Ok tableX =>
    cases resultY with
    | Err failure =>
      obtain ⟨rfl, unavailable⟩ := tableProofY
      exact ⟨.Err .Allocation, by simp [from_residual], rfl, fun ready => unavailable (ready.tables .Y)⟩
    | Ok tableY =>
      cases resultZ with
      | Err failure =>
        obtain ⟨rfl, unavailable⟩ := tableProofZ
        exact ⟨.Err .Allocation, by simp [from_residual], rfl, fun ready => unavailable (ready.tables .Z)⟩
      | Ok tableZ =>
        cases faceResult with
        | Err failure =>
          obtain ⟨rfl, unavailable⟩ := faceProof
          exact ⟨.Err .Allocation, by simp [from_residual], rfl, fun ready =>
            Bool.noConfusion (ready.faces.symm.trans unavailable)⟩
        | Ok faces =>
          cases edgeResult with
          | Err failure =>
            obtain ⟨rfl, unavailable⟩ := edgeProof
            exact ⟨.Err .Allocation, by simp [from_residual], rfl, fun ready =>
              Bool.noConfusion (ready.edges.symm.trans unavailable)⟩
          | Ok edges =>
            let tables := Array.make 3#usize [tableX, tableY, tableZ]
            have divisorExact : divisor.val = x.scale * y.scale * z.scale := by
              rw [divisorVal, dxyVal, dxVal, dyVal, dzVal]
            exact ⟨.Ok ⟨faces, edges, tables, divisor⟩, rfl,
              construction x y z xAdmitted yAdmitted zAdmitted widthsX widthsY widthsZ
                tableProofX tableProofY tableProofZ faceProof.1 edgeProof.1
                (faceProof.2.trans faceCountVal) (edgeProof.2.trans edgeCountVal)
                divisorExact denominator pairCap⟩

/-- Successful allocation outcomes give a completed constructor result. -/
theorem width_execution_available (allocation : ConstructorAllocations) (x y z : AxisInput)
    (xAdmitted : Admitted x) (yAdmitted : Admitted y) (zAdmitted : Admitted z)
    (denominator : x.scale * y.scale * z.scale ≤ U64.max)
    (pairCap : boxCount (conductorSizes x y z) true * boxCount (fieldSizes x y z) false ≤ 262144)
    (available : AllocationsAvailable allocation) :
    ∃ self, widthRun allocation x y z = ok (.Ok self) ∧
      Construction x y z self := by
  obtain ⟨result, run, proof⟩ := width_execution allocation x y z xAdmitted yAdmitted zAdmitted
    denominator pairCap
  cases result with
  | Ok self => exact ⟨self, run, proof⟩
  | Err _ => exact (proof.2 available).elim

end Max.BoxTransferConstructor

/-- info: 'Max.BoxTransferConstructor.register_scale_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxTransferConstructor.register_scale_execution

/-- info: 'Max.BoxTransferConstructor.register_scale_denominator_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxTransferConstructor.register_scale_denominator_iff

/-- info: 'Max.BoxTransferConstructor.width_admission_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxTransferConstructor.width_admission_refusal

/-- info: 'Max.BoxTransferConstructor.width_denominator_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxTransferConstructor.width_denominator_refusal

/-- info: 'Max.BoxTransferConstructor.width_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxTransferConstructor.width_execution

/-- info: 'Max.BoxTransferConstructor.width_execution_available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Max.BoxTransferConstructor.width_execution_available
