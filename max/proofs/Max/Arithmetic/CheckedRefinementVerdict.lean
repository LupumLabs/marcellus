import Max.Arithmetic.CheckedRefinementVerdictTrace
import Max.Arithmetic.CheckedRefinementVerdictStage
import Max.Arithmetic.CheckedRefinementVerdictTail

/-! Word-level primal and adjoint verdicts of the source-extracted Rust arithmetic and control
flow. Registration, witness shape checks, witness decoding, and allocation precede the
extracted boundary. Theorems consume the original receipt numerator words and common
denominator through `RawMoments.Encodes`. -/

namespace Max.CheckedRefinementVerdict

open Aeneas Aeneas.Std Result
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel
open MaxWhitneyVerdictSource.patch_curl.chain
open CheckedRefinement CheckedRefinementAdjoint

set_option autoImplicit false

/-- Source-order decomposition of the actual typed primal outcome, including its first
failing stage. -/
theorem primalKernel_stages (S : System) (budget : Rational) (fields : List (Slice Rational))
    (raw : RawMoments) (mode : BlockMode) :
    let f := fieldsOf fields
    let p := patchesOf S mode
    let c := chartsOf S mode
    primalKernel S budget fields raw mode = onPass (verdict.trace_stage f p c (seamsOf S)) fun _ =>
      onPass (verdict.work_stage f p c raw.numerators raw.denominator) fun _ => verdict.primal_tail f p c budget := by
  dsimp only
  unfold primalKernel verdict.primal_failure
  change (do let o ← verdict.trace_stage (fieldsOf fields) (patchesOf S mode) (chartsOf S mode) (seamsOf S)
             match o with
             | none => do let k ← verdict.work_stage (fieldsOf fields) (patchesOf S mode) (chartsOf S mode) raw.numerators raw.denominator
                          match k with
                          | none => verdict.primal_tail (fieldsOf fields) (patchesOf S mode) (chartsOf S mode) budget
                          | some _ => ok k
             | some _ => ok o) = _
  cases verdict.trace_stage (fieldsOf fields) (patchesOf S mode) (chartsOf S mode) (seamsOf S) with
  | fail | div => rfl
  | ok o => cases o with
    | some e => rfl
    | none =>
      simp only [onPass, bind_tc_ok]
      cases verdict.work_stage (fieldsOf fields) (patchesOf S mode) (chartsOf S mode) raw.numerators raw.denominator with
      | fail | div => rfl
      | ok o => cases o <;> rfl

theorem primalVerdict_eq {S : System} {budget : Rational} {fields : List (Slice Rational)}
    {raw : RawMoments} (hS : Registered S) (receipt : raw.Encodes S.target) (mode : BlockMode := .full) :
    primalVerdict S budget fields raw mode = primalStages S budget fields := by
  unfold primalVerdict primalStages
  split
  · rename_i shape
    obtain ⟨fs, _, count⟩ := primal_shapes_of shape
    have tr := trace_stage_eq hS shape mode
    have work := project_work_stage hS fields count fs mode raw receipt
    have tail := project_primal_tail hS fields count mode budget
    unfold projectPrimal at tr work tail
    rw [primalKernel_stages, projectPrimal, project_onPass _ primalCode_terminal,
      project_onPass _ primalCode_terminal, tr, work, tail]
  · rfl

section Primal

variable {S : System} {budget : Rational} {fields : List (Slice Rational)} {raw : RawMoments}

theorem primalVerdict_decides (hS : Registered S) (receipt : raw.Encodes S.target)
    (hf : ∀ u ∈ fields, ∀ w ∈ u.val, WireWord w) (hb : BudgetWord budget) (mode : BlockMode := .full) :
    Decides (primalVerdict S budget fields raw mode) (primalShapes S fields = true ∧ Admits S budget fields) := by
  rw [primalVerdict_eq hS receipt mode]
  exact primalStages_decides hS hf hb

theorem primalVerdict_sound (hS : Registered S) (receipt : raw.Encodes S.target)
    (hf : ∀ u ∈ fields, ∀ w ∈ u.val, WireWord w) (hb : BudgetWord budget) {mode : BlockMode}
    (run : primalVerdict S budget fields raw mode = ok (some true)) : Admits S budget fields :=
  (accepted (primalVerdict_decides hS receipt hf hb mode).sound run).2

theorem primalVerdict_total (hS : Registered S) (receipt : raw.Encodes S.target)
    (hf : ∀ u ∈ fields, ∀ w ∈ u.val, WireWord w) (hb : BudgetWord budget) (mode : BlockMode := .full) :
    Total (primalVerdict S budget fields raw mode) := by
  rw [primalVerdict_eq hS receipt mode]
  exact primalStages_total hS hf hb

theorem primalVerdict_trichotomy (hS : Registered S) (receipt : raw.Encodes S.target)
    (hf : ∀ u ∈ fields, ∀ w ∈ u.val, WireWord w) (hb : BudgetWord budget) (mode : BlockMode := .full) :
    primalVerdict S budget fields raw mode = ok (some true) ∨ primalVerdict S budget fields raw mode = ok (some false) ∨
    primalVerdict S budget fields raw mode = ok none := (primalVerdict_total hS receipt hf hb mode).cases

theorem primalVerdict_no_flip (hS : Registered S) (receipt : raw.Encodes S.target)
    (hf : ∀ u ∈ fields, ∀ w ∈ u.val, WireWord w) (hb : BudgetWord budget) {c : Checked Bool}
    (hc : Decides c (primalShapes S fields = true ∧ Admits S budget fields)) (mode : BlockMode := .full) :
    ¬ (primalVerdict S budget fields raw mode = ok (some true) ∧ c = ok (some false)) ∧
      ¬ (c = ok (some true) ∧ primalVerdict S budget fields raw mode = ok (some false)) :=
  ⟨no_flip (primalVerdict_decides hS receipt hf hb mode) hc, no_flip hc (primalVerdict_decides hS receipt hf hb mode)⟩

end Primal

/-- The extracted adjoint stops at the first failing patch before computing its threshold. -/
theorem adjointKernel_stages (S : System) (budget : Rational) (fields : List (Slice Rational))
    (y : Slice Rational) (reactions : List (Slice Rational)) (raw : RawMoments) (mode : BlockMode) :
    let f := fieldsOf fields
    let c := chartsOf S mode
    adjointKernel S budget fields y reactions raw mode =
      onPass (verdict.adjoint_stage f (topologyOf S mode) c y (fieldsOf reactions)) fun _ =>
        verdict.adjoint_tail f (patchesOf S mode) c raw.numerators raw.denominator y budget := by
  dsimp only
  unfold adjointKernel verdict.adjoint_failure
  cases verdict.adjoint_stage (fieldsOf fields) (topologyOf S mode) (chartsOf S mode) y (fieldsOf reactions) with
  | fail | div => rfl
  | ok o => cases o <;> rfl

theorem adjointVerdict_eq {S : System} {budget : Rational} {fields : List (Slice Rational)}
    {y : Slice Rational} {reactions : List (Slice Rational)} {raw : RawMoments}
    (hS : Registered S) (receipt : raw.Encodes S.target) (mode : BlockMode := .full) :
    adjointVerdict S budget fields y reactions raw mode = adjointStages S budget fields y reactions := by
  unfold adjointVerdict adjointStages
  split
  · rename_i shape
    have count := (counts_of shape).1
    have hy := (shapes_of shape).2.2
    have stage := project_adjoint_stage hS shape mode
    have tail := project_adjoint_tail hS fields count mode raw receipt y hy budget
    unfold projectAdjoint at stage tail
    rw [adjointKernel_stages, projectAdjoint, project_onPass _ adjointCode_terminal, stage, tail]
  · rfl

section Adjoint

variable {S : System} {budget : Rational} {fields : List (Slice Rational)} {y : Slice Rational}
    {reactions : List (Slice Rational)} {raw : RawMoments}

theorem adjointVerdict_decides (hS : Registered S) (receipt : raw.Encodes S.target)
    (hd : Decoded fields y reactions budget) (mode : BlockMode := .full) :
    Decides (adjointVerdict S budget fields y reactions raw mode)
      (witnessShapes S fields y reactions = true ∧ Excludes S budget fields y reactions) := by
  rw [adjointVerdict_eq hS receipt mode]
  exact adjointStages_decides hS hd

theorem adjointVerdict_sound (hS : Registered S) (receipt : raw.Encodes S.target)
    (hd : Decoded fields y reactions budget) {mode : BlockMode}
    (run : adjointVerdict S budget fields y reactions raw mode = ok (some true)) :
    Excludes S budget fields y reactions := (accepted (adjointVerdict_decides hS receipt hd mode).sound run).2

theorem adjointVerdict_total (hS : Registered S) (receipt : raw.Encodes S.target)
    (hd : Decoded fields y reactions budget) (mode : BlockMode := .full) :
    Total (adjointVerdict S budget fields y reactions raw mode) := by
  rw [adjointVerdict_eq hS receipt mode]
  exact adjointStages_total hS hd

theorem adjointVerdict_trichotomy (hS : Registered S) (receipt : raw.Encodes S.target)
    (hd : Decoded fields y reactions budget) (mode : BlockMode := .full) :
    adjointVerdict S budget fields y reactions raw mode = ok (some true) ∨
    adjointVerdict S budget fields y reactions raw mode = ok (some false) ∨
    adjointVerdict S budget fields y reactions raw mode = ok none := (adjointVerdict_total hS receipt hd mode).cases

theorem adjointVerdict_no_flip (hS : Registered S) (receipt : raw.Encodes S.target)
    (hd : Decoded fields y reactions budget) {c : Checked Bool}
    (hc : Decides c (witnessShapes S fields y reactions = true ∧ Excludes S budget fields y reactions))
    (mode : BlockMode := .full) :
    ¬ (adjointVerdict S budget fields y reactions raw mode = ok (some true) ∧ c = ok (some false)) ∧
      ¬ (c = ok (some true) ∧ adjointVerdict S budget fields y reactions raw mode = ok (some false)) :=
  ⟨no_flip (adjointVerdict_decides hS receipt hd mode) hc, no_flip hc (adjointVerdict_decides hS receipt hd mode)⟩

end Adjoint

/-- The raw enum distinguishes a successful computation, a particular rejecting failure,
and the unique checked arithmetic refusal. -/
private theorem typed_outcomes {ε : Type} (code : ε → Option Bool) (arithmetic : ε)
    (kind : ∀ e, e = arithmetic ∨ code e = some false) (run : Result (Option ε)) (P : Prop)
    (decides : Decides (project code run) P) (total : Total (project code run)) :
    (run = ok none ∧ P) ∨ (∃ e, run = ok (some e) ∧ code e = some false ∧ ¬P) ∨ run = ok (some arithmetic) := by
  obtain ⟨out, evaluated⟩ := total
  cases run with
  | fail | div => cases evaluated
  | ok o => cases o with
    | none => exact Or.inl ⟨rfl, (decides true rfl).mp rfl⟩
    | some e =>
      rcases kind e with rfl | rejection
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl ⟨e, rfl, rejection, rejected decides (congrArg ok rejection)⟩)

theorem primalKernel_outcomes {S : System} {budget : Rational} {fields : List (Slice Rational)}
    {raw : RawMoments} (hS : Registered S) (receipt : raw.Encodes S.target)
    (hf : ∀ u ∈ fields, ∀ w ∈ u.val, WireWord w) (hb : BudgetWord budget)
    (shape : primalShapes S fields = true) (mode : BlockMode := .full) :
    let run := primalKernel S budget fields raw mode
    (run = ok none ∧ Admits S budget fields) ∨
      (∃ e, run = ok (some e) ∧ primalCode e = some false ∧ ¬Admits S budget fields) ∨ run = ok (some .Arithmetic) := by
  have d := primalVerdict_decides hS receipt hf hb mode
  have t := primalVerdict_total hS receipt hf hb mode
  simp only [primalVerdict, shape, if_true, true_and] at d t
  exact typed_outcomes primalCode .Arithmetic (fun e => by cases e <;> simp [primalCode]) _ _ d t

theorem adjointKernel_outcomes {S : System} {budget : Rational} {fields : List (Slice Rational)}
    {y : Slice Rational} {reactions : List (Slice Rational)} {raw : RawMoments}
    (hS : Registered S) (receipt : raw.Encodes S.target) (hd : Decoded fields y reactions budget)
    (shape : witnessShapes S fields y reactions = true) (mode : BlockMode := .full) :
    let run := adjointKernel S budget fields y reactions raw mode
    (run = ok none ∧ Excludes S budget fields y reactions) ∨
      (∃ e, run = ok (some e) ∧ adjointCode e = some false ∧ ¬Excludes S budget fields y reactions) ∨
      run = ok (some .Arithmetic) := by
  have d := adjointVerdict_decides hS receipt hd mode
  have t := adjointVerdict_total hS receipt hd mode
  simp only [adjointVerdict, shape, if_true, true_and] at d t
  exact typed_outcomes adjointCode .Arithmetic (fun e => by cases e <;> simp [adjointCode]) _ _ d t

end Max.CheckedRefinementVerdict

/-- info: 'Max.CheckedRefinementVerdict.primalVerdict_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementVerdict.primalVerdict_eq

/-- info: 'Max.CheckedRefinementVerdict.primalVerdict_decides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementVerdict.primalVerdict_decides

/-- info: 'Max.CheckedRefinementVerdict.primalVerdict_no_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementVerdict.primalVerdict_no_flip

/-- info: 'Max.CheckedRefinementVerdict.primalVerdict_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementVerdict.primalVerdict_total

/-- info: 'Max.CheckedRefinementVerdict.adjointVerdict_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementVerdict.adjointVerdict_eq

/-- info: 'Max.CheckedRefinementVerdict.adjointVerdict_decides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementVerdict.adjointVerdict_decides

/-- info: 'Max.CheckedRefinementVerdict.adjointVerdict_no_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementVerdict.adjointVerdict_no_flip

/-- info: 'Max.CheckedRefinementVerdict.adjointVerdict_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementVerdict.adjointVerdict_total

/-- info: 'Max.CheckedRefinementVerdict.primalKernel_outcomes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementVerdict.primalKernel_outcomes

/-- info: 'Max.CheckedRefinementVerdict.adjointKernel_outcomes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementVerdict.adjointKernel_outcomes
