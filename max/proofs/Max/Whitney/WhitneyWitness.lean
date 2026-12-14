import Max.Arithmetic.CheckedRefinementVerdictSchedule
import Max.Whitney.WhitneyWitnessDecode

/-! The public witness outcomes on registered Whitney patches. The allocator
supplies the outcome of each reached reservation in caller order. -/

namespace Max.WhitneyWitness

open Aeneas Aeneas.Std Result
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel
open MaxWhitneyVerdictSource
open MaxWhitneyVerdictSource.patch_curl.chain
open CheckedRefinement CheckedRefinementAdjoint CheckedRefinementVerdict CheckedRefinementWords WhitneyWitnessDecode

set_option autoImplicit false

abbrev ChainError := error.WhitneyPatchChainError
abbrev ChainResult := core.result.Result Unit ChainError
abbrev TreeResult := core.result.Result Unit patch_curl.tree.WhitneyPatchTreeError
abbrev GraphResult := core.result.Result Unit patch_curl.graph.WhitneyPatchGraphError

def primalResult : Option verdict.PrimalFailure → ChainResult
  | none => .Ok ()
  | some .Arithmetic => .Err (.ArithmeticOutOfRange .Primal)
  | some (.TraceMismatch seam edge) => .Err (.TraceMismatch seam edge)
  | some (.WorkMismatch row) => .Err (.WorkMismatch row)
  | some .ExceedsBudget => .Err .PrimalExceedsBudget

def adjointResult : Option verdict.AdjointFailure → ChainResult
  | none => .Ok ()
  | some .Arithmetic => .Err (.ArithmeticOutOfRange .Adjoint)
  | some (.PatchEquilibrium patch column) => .Err (.PatchEquilibrium patch column)
  | some .DoesNotExclude => .Err .AdjointDoesNotExclude

def treeResult : ChainResult → TreeResult
  | .Ok () => .Ok ()
  | .Err e => .Err (.Patches e)

def graphResult : ChainResult → GraphResult
  | .Ok () => .Ok ()
  | .Err e => .Err (.Patches e)

theorem tree_result_eq (out : ChainResult) : patch_curl.tree.witness_result out = ok (treeResult out) := by
  cases out with
  | Ok u => cases u; rfl
  | Err _ => rfl

theorem graph_result_eq (out : ChainResult) : patch_curl.graph.witness_result out = ok (graphResult out) := by
  cases out with
  | Ok u => cases u; rfl
  | Err _ => rfl

def rawMoments (moments : frozen_work.FrozenWorkCoordinates) : RawMoments :=
  ⟨moments.numerators, core.convert.num.FromU64U32.from moments.denominator.val⟩

def budgetNumerator (budget : curl_budget.SquaredCurlBudget) : I64 :=
  UScalar.hcast .I64 budget.numerator

def budgetDenominator (budget : curl_budget.SquaredCurlBudget) : U64 :=
  core.convert.num.FromU64U32.from budget.denominator.val

theorem target_eq (moments : frozen_work.FrozenWorkCoordinates) :
    witness.target moments = ok ⟨(rawMoments moments).numerators, (rawMoments moments).denominator⟩ := rfl

theorem budget_word_eq (budget : curl_budget.SquaredCurlBudget) :
    patch_curl.budget_word budget = Rational.from_word (budgetNumerator budget) (budgetDenominator budget) :=
  rfl

def fieldWidths (S : System) : Slice Usize := edgesOf (S.patches.map (·.gram.columns))

def reactionWidths (S : System) : Slice Usize := edgesOf (S.seams.map (·.edges.length))

def fieldKind : BlockMode → RowKind
  | .full => .full
  | .charts _ => .reduced

def fieldSlices (values : alloc.vec.Vec (alloc.vec.Vec Rational)) : List (Slice Rational) :=
  values.val.map alloc.vec.Vec.deref

/-- Continue only on the Rust success branch and pass through the exact error and allocation state. -/
def thenDecode {A α β : Type} (run : Result (core.result.Result α ChainError × A))
    (next : α → A → Result (core.result.Result β ChainError × A)) :
    Result (core.result.Result β ChainError × A) := do
  let (result, state) ← run
  match result with
  | .Ok value => next value state
  | .Err error => ok (.Err error, state)

def primalSpec {A : Type} (step : ReserveStep A) (state : A) (S : System) (mode : BlockMode)
    (budget : curl_budget.SquaredCurlBudget) (words : Slice (Slice ellipsoid_curl.RationalValue)) :
    Result (ChainResult × A) :=
  thenDecode (decodeRowsSpec step state words (fieldWidths S) (fieldKind mode)) fun fields next => do
    let bound ← Rational.from_word (budgetNumerator budget) (budgetDenominator budget)
    let failure ← primalSchedule S bound (fieldSlices fields)
    ok (primalResult failure, next)

def adjointSpec {A : Type} (step : ReserveStep A) (state : A) (S : System) (mode : BlockMode)
    (budget : curl_budget.SquaredCurlBudget) (fields : Slice (Slice ellipsoid_curl.RationalValue))
    (work : Slice ellipsoid_curl.RationalValue) (reactions : Slice (Slice ellipsoid_curl.RationalValue)) :
    Result (ChainResult × A) :=
  thenDecode (decodeRowsSpec step state fields (fieldWidths S) (fieldKind mode)) fun values s₁ =>
    thenDecode (decodeSpec step s₁ work S.target.len .WorkMultipliers) fun y s₂ =>
      thenDecode (decodeRowsSpec step s₂ reactions (reactionWidths S) .reactions) fun forces s₃ => do
        let bound ← Rational.from_word (budgetNumerator budget) (budgetDenominator budget)
        let failure ← adjointSchedule S bound (fieldSlices values) y.deref (fieldSlices forces)
        ok (adjointResult failure, s₃)

private theorem fieldsOf_slices (values : alloc.vec.Vec (alloc.vec.Vec Rational)) :
    fieldsOf (fieldSlices values) = values.deref := by
  apply Subtype.ext
  have fits : (fieldSlices values).length ≤ Usize.max := by
    simpa [fieldSlices] using values.property
  rw [fieldsOf_val fits]
  simp only [fieldSlices, List.map_map]
  change List.map id values.val = values.val
  exact List.map_id _

private theorem widths_zip {α : Type} (width : α → ℕ) (xs : List α) (ys : List (Slice Rational))
    (aligned : ys.map Slice.length = xs.map width) :
    ∀ row ∈ xs.zip ys, row.2.length = width row.1 := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at aligned
      simp only [List.zip_cons_cons, List.mem_cons]
      intro row m
      rcases m with rfl | rest
      · exact aligned.1
      · exact ih ys aligned.2 row rest

private theorem primal_shape_of_widths {S : System} {fields : List (Slice Rational)}
    (aligned : fields.map Slice.length = S.patches.map (·.gram.columns)) :
    primalShapes S fields = true := by
  have count := congrArg List.length aligned
  simp only [List.length_map] at count
  simpa only [primalShapes, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] using
    And.intro count (widths_zip (·.gram.columns) S.patches fields aligned)

private theorem adjoint_shape_of_widths {S : System} {fields : List (Slice Rational)}
    {y : Slice Rational} {reactions : List (Slice Rational)}
    (aligned : fields.map Slice.length = S.patches.map (·.gram.columns))
    (work : y.length = S.target.length)
    (forces : reactions.map Slice.length = S.seams.map (·.edges.length)) :
    witnessShapes S fields y reactions = true := by
  have count := congrArg List.length forces
  simp only [List.length_map] at count
  have field := primal_shape_of_widths aligned
  simp only [primalShapes, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at field
  simpa only [witnessShapes, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] using
    And.intro (And.intro (And.intro field work) count) (widths_zip (·.edges.length) S.seams reactions forces)


private def selectedRows (S : System) (mode : BlockMode) : witness.Rows :=
  match mode with
  | .full => .Full (patchesOf S .full)
  | .charts original => .Reduced (chartsOf S (.charts original))

private theorem selected_rows_eq {S : System} (hS : Registered S) (mode : BlockMode) :
    witness.fields (topologyOf S mode) (chartsOf S mode) = ok (selectedRows S mode) := by
  cases mode with
  | full => simp [witness.fields, selectedRows, topologyOf, chartsOf, core.slice.Slice.is_empty, sliceOf]
  | charts original =>
    have fits : (S.patches.map blockOf).length ≤ Usize.max := by simpa using patchBound hS
    simp [witness.fields, selectedRows, chartsOf, core.slice.Slice.is_empty, sliceOf_val fits,
      List.ne_nil_of_length_pos hS.patchCount.1]

private theorem field_widths_val {S : System} (hS : Registered S) :
    (fieldWidths S).val = S.patches.map (fun p => indexWord p.gram.columns) := by
  have fits : (S.patches.map (·.gram.columns)).length ≤ Usize.max := by simpa using patchBound hS
  rw [fieldWidths, edgesOf_val fits, List.map_map]
  rfl

private theorem field_rows_widths_eq {S : System} (hS : Registered S) (mode : BlockMode) :
    rowWidths (selectedRows S mode) = fieldWidths S := by
  apply Subtype.ext
  rw [field_widths_val hS]
  cases mode with
  | full =>
    rw [selectedRows, full_widths_val, patchesOf_val hS .full]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [patchOf, blockOf, matrixOf]
  | charts original =>
    have fits : (S.patches.map blockOf).length ≤ Usize.max := by simpa using patchBound hS
    simp [selectedRows, chartsOf, sliceOf_val fits, blockOf, matrixOf, List.map_map, Function.comp_def]

private theorem field_rows_kind_eq (S : System) (mode : BlockMode) :
    rowKind (selectedRows S mode) = fieldKind mode := by
  cases mode <;> rfl

private theorem seam_width_bound {S : System} (hS : Registered S) {s : CheckedRefinementAdjoint.Seam}
    (mem : s ∈ S.seams) :
    s.edges.length ≤ UScalar.cMax .Usize := by
  obtain ⟨j, found⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨ordered, hi⟩ := hS.seamEndpoints j s found
  have lo := ordered.trans hi
  rw [hS.seamEdges j s _ _ found (List.getElem?_eq_getElem lo) (List.getElem?_eq_getElem hi)]
  exact (List.length_filter_le _ _).trans ((hS.width (List.getElem_mem lo)).trans (by decide))

private theorem reaction_widths_val {S : System} (hS : Registered S) :
    (reactionWidths S).val = S.seams.map (fun s => indexWord s.edges.length) := by
  have fits : (S.seams.map (·.edges.length)).length ≤ Usize.max := by simpa using seamBound hS
  rw [reactionWidths, edgesOf_val fits, List.map_map]
  rfl

private theorem reaction_rows_widths_eq {S : System} (hS : Registered S) :
    rowWidths (.Reactions (seamsOf S)) = reactionWidths S := by
  apply Subtype.ext
  rw [reaction_widths_val hS, WhitneyWitnessDecode.reaction_widths_val, seamsOf_val hS, List.map_map]
  apply List.map_congr_left
  intro s mem
  apply UScalar.eq_of_val_eq
  have bound := seam_width_bound hS mem
  have fits := pointerBound _ bound
  change (seamOf s).edges.len.val = _
  rw [show (seamOf s).edges.len.val = (edgesOf s.edges).val.length by simp [seamOf, asVec]]
  rw [edgesOf_val fits, List.length_map, indexWord_val bound]

private theorem decoded_field_widths {S : System} (hS : Registered S) :
    (fieldWidths S).val.map UScalar.val = S.patches.map (·.gram.columns) := by
  rw [field_widths_val hS, List.map_map]
  exact List.map_congr_left fun p mem => indexWord_val (hS.shaped.width p mem)

private theorem decoded_reaction_widths {S : System} (hS : Registered S) :
    (reactionWidths S).val.map UScalar.val = S.seams.map (·.edges.length) := by
  rw [reaction_widths_val hS, List.map_map]
  exact List.map_congr_left fun s mem => indexWord_val (seam_width_bound hS mem)

private theorem budget_word_total (budget : curl_budget.SquaredCurlBudget) :
    ∃ bound, Rational.from_word (budgetNumerator budget) (budgetDenominator budget) = ok bound ∧
      BudgetWord bound := by
  have unsigned : budget.numerator.val < 2 ^ 32 := budget.numerator.bv.isLt
  have cast : (budgetNumerator budget).val = (budget.numerator.val : Int) := by
    apply UScalar.hcast_inBounds_spec .I64
    norm_num [IScalar.max, IScalarTy.numBits, I64.max_eq]
    omega
  have reads : (budgetDenominator budget).val = budget.denominator.val.val :=
    core.convert.num.FromU64U32.from_val_eq _
  have positive : 0 < (budgetDenominator budget).val := by
    rw [reads]
    by_contra! zero
    exact budget.denominator.property (UScalar.eq_of_val_eq (by simpa using zero))
  have small : budget.denominator.val.val < 2 ^ 32 := budget.denominator.val.bv.isLt
  obtain ⟨bound, run, -⟩ := from_word_spec (n := budgetNumerator budget) positive
  exact ⟨bound, run, ⟨_, _, by rw [cast]; omega, by rw [cast]; omega, positive,
    by rw [reads]; omega, run⟩⟩


private theorem target_count {S : System} {moments : frozen_work.FrozenWorkCoordinates}
    (encoded : (rawMoments moments).Encodes S.target) : moments.numerators.len = S.target.len :=
  UScalar.eq_of_val_eq (by simpa [rawMoments] using encoded.count)

private theorem primal_shape {A : Type} {step : ReserveStep A} {state next : A} {S : System}
    (hS : Registered S) {words : Slice (Slice PublicWord)} {mode : BlockMode}
    {values : alloc.vec.Vec (alloc.vec.Vec Rational)}
    (run : decodeRowsSpec step state words (fieldWidths S) (fieldKind mode) = ok (.Ok values, next)) :
    primalShapes S (fieldSlices values) = true := by
  apply primal_shape_of_widths
  simpa [fieldSlices, List.map_map, Function.comp_def, alloc.vec.Vec.deref, Slice.length] using
    (decodeRowsSpec_ok run).1.trans (decoded_field_widths hS)

private theorem adjoint_shape {A : Type} {step : ReserveStep A} {state s₁ s₂ s₃ : A} {S : System}
    (hS : Registered S) {fields : Slice (Slice PublicWord)} {mode : BlockMode}
    {work : Slice PublicWord} {reactions : Slice (Slice PublicWord)}
    {values forces : alloc.vec.Vec (alloc.vec.Vec Rational)} {y : alloc.vec.Vec Rational}
    (fieldRun : decodeRowsSpec step state fields (fieldWidths S) (fieldKind mode) = ok (.Ok values, s₁))
    (workRun : decodeSpec step s₁ work S.target.len .WorkMultipliers = ok (.Ok y, s₂))
    (reactionRun : decodeRowsSpec step s₂ reactions (reactionWidths S) .reactions = ok (.Ok forces, s₃)) :
    witnessShapes S (fieldSlices values) y.deref (fieldSlices forces) = true := by
  apply adjoint_shape_of_widths
  · simpa [fieldSlices, List.map_map, Function.comp_def, alloc.vec.Vec.deref, Slice.length] using
      (decodeRowsSpec_ok fieldRun).1.trans (decoded_field_widths hS)
  · simpa [alloc.vec.Vec.deref, Slice.length] using (decodeSpec_ok workRun).1
  · simpa [fieldSlices, List.map_map, Function.comp_def, alloc.vec.Vec.deref, Slice.length] using
      (decodeRowsSpec_ok reactionRun).1.trans (decoded_reaction_widths hS)


/-- The extracted public chain result with exact first-failure payloads and allocator state. -/
theorem primal_eq_schedule {A : Type} (step : ReserveStep A) (state : A) {S : System}
    (hS : Registered S) (mode : BlockMode) (moments : frozen_work.FrozenWorkCoordinates)
    (encoded : (rawMoments moments).Encodes S.target) (budget : curl_budget.SquaredCurlBudget)
    (words : Slice (Slice PublicWord)) :
    witness.primal (allocator step) borrowedRows state (topologyOf S mode) (chartsOf S mode) moments budget words =
      primalSpec step state S mode budget words := by
  unfold witness.primal primalSpec
  simp only [selected_rows_eq hS mode, bind_tc_ok, decode_rows_eq, field_rows_widths_eq hS mode,
    field_rows_kind_eq]
  unfold thenDecode
  apply (bind_eq_iff ..).mpr
  rintro ⟨out, next⟩ fieldRun
  cases out with
  | Err _ => rfl
  | Ok values =>
    have shape := primal_shape hS fieldRun
    obtain ⟨bound, boundRun, -⟩ := budget_word_total budget
    have verdictRun :
        verdict.primal_failure values.deref (topologyOf S mode) (chartsOf S mode)
          ⟨(rawMoments moments).numerators, (rawMoments moments).denominator⟩ bound =
          primalSchedule S bound (fieldSlices values) := by
      rw [← fieldsOf_slices]
      exact primalKernel_eq_schedule (budget := bound) hS encoded shape mode
    -- Reduce the extracted product and Result matches on the reached branch.
    conv_lhs => whnf
    conv_rhs => whnf
    simp only [budget_word_eq, boundRun]
    erw [verdictRun]
    apply (bind_eq_iff ..).mpr
    intro failure _
    cases failure with
    | none => rfl
    | some f => cases f <;> rfl

/-- The extracted adjoint uses field, work and reaction decoding in that order. -/
theorem adjoint_eq_schedule {A : Type} (step : ReserveStep A) (state : A) {S : System}
    (hS : Registered S) (mode : BlockMode) (moments : frozen_work.FrozenWorkCoordinates)
    (encoded : (rawMoments moments).Encodes S.target) (budget : curl_budget.SquaredCurlBudget)
    (fields : Slice (Slice PublicWord)) (work : Slice PublicWord) (reactions : Slice (Slice PublicWord)) :
    witness.adjoint (allocator step) borrowedRows state (topologyOf S mode) (chartsOf S mode)
      moments budget fields work reactions = adjointSpec step state S mode budget fields work reactions := by
  unfold witness.adjoint adjointSpec
  have seams : (topologyOf S mode).seams.deref = seamsOf S := rfl
  have reactionKind : rowKind (.Reactions (seamsOf S)) = .reactions := rfl
  simp only [selected_rows_eq hS mode, bind_tc_ok, decode_rows_eq, field_rows_widths_eq hS mode,
    field_rows_kind_eq, target_count encoded, decode_eq, seams, reaction_rows_widths_eq hS, reactionKind]
  unfold thenDecode
  apply (bind_eq_iff ..).mpr
  rintro ⟨fieldOut, s₁⟩ fieldRun
  cases fieldOut with
  | Err _ => rfl
  | Ok values =>
    conv_lhs => whnf
    conv_rhs => whnf
    apply (bind_eq_iff ..).mpr
    rintro ⟨workOut, s₂⟩ workRun
    cases workOut with
    | Err _ => rfl
    | Ok y =>
      conv_lhs => whnf
      conv_rhs => whnf
      apply (bind_eq_iff ..).mpr
      rintro ⟨reactionOut, s₃⟩ reactionRun
      cases reactionOut with
      | Err _ => rfl
      | Ok forces =>
        have shape := adjoint_shape hS fieldRun workRun reactionRun
        obtain ⟨bound, boundRun, -⟩ := budget_word_total budget
        have verdictRun :
            verdict.adjoint_failure values.deref (topologyOf S mode) (chartsOf S mode)
              ⟨(rawMoments moments).numerators, (rawMoments moments).denominator⟩ y.deref
              forces.deref bound = adjointSchedule S bound (fieldSlices values) y.deref (fieldSlices forces) := by
          rw [← fieldsOf_slices values, ← fieldsOf_slices forces]
          exact adjointKernel_eq_schedule (budget := bound) hS encoded shape mode
        conv_lhs => whnf
        conv_rhs => whnf
        simp only [budget_word_eq, boundRun]
        erw [verdictRun]
        apply (bind_eq_iff ..).mpr
        intro failure _
        cases failure with
        | none => rfl
        | some f => cases f <;> rfl

def projectPublic {A E : Type} (project : ChainResult → Result (core.result.Result Unit E))
    (run : Result (ChainResult × A)) : Result (core.result.Result Unit E × A) := do
  let (out, next) ← run
  let wrapped ← project out
  ok (wrapped, next)

/-- Tree projection preserves the precise nested payload of any checker outcome. -/
theorem tree_projection_eq {A : Type} (run : Result (ChainResult × A)) :
    projectPublic patch_curl.tree.witness_result run =
      (do let (out, next) ← run; ok (treeResult out, next)) := by
  simp [projectPublic, tree_result_eq]

/-- Graph projection preserves the precise nested payload of any checker outcome. -/
theorem graph_projection_eq {A : Type} (run : Result (ChainResult × A)) :
    projectPublic patch_curl.graph.witness_result run =
      (do let (out, next) ← run; ok (graphResult out, next)) := by
  simp [projectPublic, graph_result_eq]

private theorem wire_fields {values : alloc.vec.Vec (alloc.vec.Vec Rational)}
    (wire : ∀ v ∈ values.val, ∀ w ∈ v.val, WireWord w) :
    ∀ u ∈ fieldSlices values, ∀ w ∈ u.val, WireWord w := by
  intro u hu w hw
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
  exact wire v hv w hw

private theorem typed_total {ε : Type} {run : Result (Option ε)} {P : Prop}
    {arithmetic : ε} {rejected : ε → Prop}
    (h : (run = ok none ∧ P) ∨ (∃ e, run = ok (some e) ∧ rejected e ∧ ¬P) ∨ run = ok (some arithmetic)) :
    ∃ o, run = ok o := by
  rcases h with ⟨rfl, _⟩ | ⟨e, rfl, _, _⟩ | rfl <;> exact ⟨_, rfl⟩

/-- Every primal execution on registered inputs gives a public result, including resource refusal. -/
theorem primal_total {A : Type} (step : ReserveStep A) (state : A) {S : System}
    (hS : Registered S) (mode : BlockMode) (moments : frozen_work.FrozenWorkCoordinates)
    (encoded : (rawMoments moments).Encodes S.target) (budget : curl_budget.SquaredCurlBudget)
    (words : Slice (Slice PublicWord)) :
    ∃ out next, witness.primal (allocator step) borrowedRows state (topologyOf S mode)
      (chartsOf S mode) moments budget words = ok (out, next) := by
  rw [primal_eq_schedule step state hS mode moments encoded]
  obtain ⟨out, next, fieldRun⟩ := decodeRowsSpec_total step state words (fieldWidths S) (fieldKind mode)
  cases out with
  | Err e => exact ⟨.Err e, next, by simp [primalSpec, thenDecode, fieldRun]⟩
  | Ok values =>
    have shape := primal_shape hS fieldRun
    have wire := wire_fields (decodeRowsSpec_ok fieldRun).2.2
    obtain ⟨bound, boundRun, boundWire⟩ := budget_word_total budget
    have cases := primalKernel_outcomes hS encoded wire boundWire shape mode
    rw [primalKernel_eq_schedule hS encoded shape mode] at cases
    obtain ⟨o, verdictRun⟩ := typed_total cases
    exact ⟨primalResult o, next, by simp [primalSpec, thenDecode, fieldRun, boundRun, verdictRun]⟩

/-- Every adjoint execution on registered inputs gives a public result, including resource refusal. -/
theorem adjoint_total {A : Type} (step : ReserveStep A) (state : A) {S : System}
    (hS : Registered S) (mode : BlockMode) (moments : frozen_work.FrozenWorkCoordinates)
    (encoded : (rawMoments moments).Encodes S.target) (budget : curl_budget.SquaredCurlBudget)
    (fields : Slice (Slice PublicWord)) (work : Slice PublicWord) (reactions : Slice (Slice PublicWord)) :
    ∃ out next, witness.adjoint (allocator step) borrowedRows state (topologyOf S mode) (chartsOf S mode)
      moments budget fields work reactions = ok (out, next) := by
  rw [adjoint_eq_schedule step state hS mode moments encoded]
  obtain ⟨out, s₁, fieldRun⟩ := decodeRowsSpec_total step state fields (fieldWidths S) (fieldKind mode)
  cases out with
  | Err e => exact ⟨.Err e, s₁, by simp [adjointSpec, thenDecode, fieldRun]⟩
  | Ok values =>
    obtain ⟨out, s₂, workRun⟩ := decodeSpec_total step s₁ work S.target.len .WorkMultipliers
    cases out with
    | Err e => exact ⟨.Err e, s₂, by simp [adjointSpec, thenDecode, fieldRun, workRun]⟩
    | Ok y =>
      obtain ⟨out, s₃, reactionRun⟩ := decodeRowsSpec_total step s₂ reactions (reactionWidths S) .reactions
      cases out with
      | Err e => exact ⟨.Err e, s₃, by simp [adjointSpec, thenDecode, fieldRun, workRun, reactionRun]⟩
      | Ok forces =>
        have shape := adjoint_shape hS fieldRun workRun reactionRun
        obtain ⟨bound, boundRun, boundWire⟩ := budget_word_total budget
        have wire : Decoded (fieldSlices values) y.deref (fieldSlices forces) bound :=
          ⟨wire_fields (decodeRowsSpec_ok fieldRun).2.2, (decodeSpec_ok workRun).2.2,
            wire_fields (decodeRowsSpec_ok reactionRun).2.2, boundWire⟩
        have cases := adjointKernel_outcomes hS encoded wire shape mode
        rw [adjointKernel_eq_schedule hS encoded shape mode] at cases
        obtain ⟨o, verdictRun⟩ := typed_total cases
        exact ⟨adjointResult o, s₃, by simp [adjointSpec, thenDecode, fieldRun, workRun, reactionRun,
          boundRun, verdictRun]⟩

end Max.WhitneyWitness

/-- info: 'Max.WhitneyWitness.primal_eq_schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyWitness.primal_eq_schedule

/-- info: 'Max.WhitneyWitness.adjoint_eq_schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyWitness.adjoint_eq_schedule

/-- info: 'Max.WhitneyWitness.tree_projection_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyWitness.tree_projection_eq

/-- info: 'Max.WhitneyWitness.graph_projection_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyWitness.graph_projection_eq

/-- info: 'Max.WhitneyWitness.primal_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyWitness.primal_total

/-- info: 'Max.WhitneyWitness.adjoint_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.WhitneyWitness.adjoint_total
