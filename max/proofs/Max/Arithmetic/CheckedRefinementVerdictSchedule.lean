import Max.Arithmetic.CheckedRefinementVerdict

/-! Typed first-failure schedules for the extracted kernels on decoded witnesses. -/

namespace Max.CheckedRefinementVerdict

open Aeneas Aeneas.Std Result
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel
open MaxWhitneyVerdictSource.patch_curl.chain
open CheckedRefinement CheckedRefinementAdjoint

set_option autoImplicit false

/-- Scan seams and their edges, then work rows, and finally check the energy budget. -/
def primalSchedule (S : System) (budget : Rational) (fields : List (Slice Rational)) :
    Result (Option verdict.PrimalFailure) :=
  onPass (firstFailure (seamCheck S fields) (List.range S.seams.length)) fun _ =>
    onPass (firstFailure (workCheck S fields) (List.range S.target.length)) fun _ =>
      checkedFailure .Arithmetic .ExceedsBudget (primalTail S budget fields)

/-- Scan patches and their columns before testing the strict adjoint threshold. -/
def adjointSchedule (S : System) (budget : Rational) (fields : List (Slice Rational))
    (y : Slice Rational) (reactions : List (Slice Rational)) : Result (Option verdict.AdjointFailure) :=
  onPass (firstFailure (patchCheck S fields y reactions) (List.range fields.length)) fun _ =>
    checkedFailure .Arithmetic .DoesNotExclude (adjointTail S budget fields y)

private theorem checkedFailure_bindC {α ε : Type} (arithmetic rejection : ε)
    (r : Checked α) (next : α → Checked Bool) :
    checkedFailure arithmetic rejection (bindC r next) =
      afterWord arithmetic r (fun x => checkedFailure arithmetic rejection (next x)) := by
  cases r with
  | fail | div => rfl
  | ok o => cases o <;> rfl

private theorem checkedFailure_branch {ε : Type} (arithmetic rejection : ε) (r : Checked Bool) :
    checkedFailure arithmetic rejection r = (do
      let o ← r
      match o with
      | none => ok (some arithmetic)
      | some pass => if pass then ok none else ok (some rejection)) := by
  cases r with
  | fail | div => rfl
  | ok o => cases o with
    | none => rfl
    | some b => cases b <;> rfl

private theorem primal_tail_eq {S : System} (hS : Registered S) (fields : List (Slice Rational))
    (count : fields.length = S.patches.length) (mode : BlockMode) (budget : Rational) :
    verdict.primal_tail (fieldsOf fields) (patchesOf S mode) (chartsOf S mode) budget =
      checkedFailure .Arithmetic .ExceedsBudget (primalTail S budget fields) := by
  simp only [verdict.primal_tail, total_energy_eq hS fields count mode, primalTail, checkedFailure_bindC]
  simp only [afterWord, checkedFailure_branch]
  rw [bind_eq_iff]
  intro o _
  cases o with
  | none => rfl
  | some energy =>
    rw [bind_eq_iff]
    intro answer _
    cases answer <;> rfl

private theorem adjoint_tail_eq {S : System} (hS : Registered S) (fields : List (Slice Rational))
    (count : fields.length = S.patches.length) (mode : BlockMode) (raw : RawMoments)
    (receipt : raw.Encodes S.target) (y : Slice Rational) (hy : y.length = S.target.length) (budget : Rational) :
    verdict.adjoint_tail (fieldsOf fields) (patchesOf S mode) (chartsOf S mode)
      raw.numerators raw.denominator y budget =
      checkedFailure .Arithmetic .DoesNotExclude (adjointTail S budget fields y) := by
  have moments := adjoint_moments_eq raw S.target y receipt hS.target.1 hy
  simp only [verdict.adjoint_tail, total_energy_eq hS fields count mode, adjointTail, checkedFailure_bindC]
  simp only [afterWord, checkedFailure_branch]
  rw [bind_eq_iff]
  intro o _
  cases o with
  | none => rfl
  | some energy =>
    simp only []
    rw [← bind_assoc_eq, moments, bind_tc_ok]
    rw [bind_eq_iff]
    intro pairing _
    cases pairing with
    | none => rfl
    | some pairing =>
      rw [bind_eq_iff]
      intro threshold _
      cases threshold with
      | none => rfl
      | some threshold =>
        rw [bind_eq_iff]
        intro answer _
        cases answer <;> rfl

/-- Exact typed primal result in source order under the decoded field shapes. -/
theorem primalKernel_eq_schedule {S : System} {budget : Rational} {fields : List (Slice Rational)}
    {raw : RawMoments} (hS : Registered S) (receipt : raw.Encodes S.target)
    (shape : primalShapes S fields = true) (mode : BlockMode := .full) :
    primalKernel S budget fields raw mode = primalSchedule S budget fields := by
  obtain ⟨shapes, _, count⟩ := primal_shapes_of shape
  rw [primalKernel_stages, trace_stage_eq_scan hS shape mode, work_stage_eq hS fields count shapes mode raw receipt,
    primal_tail_eq hS fields count mode budget, primalSchedule]

/-- Exact typed adjoint result in source order under the decoded witness shapes. -/
theorem adjointKernel_eq_schedule {S : System} {budget : Rational} {fields : List (Slice Rational)}
    {y : Slice Rational} {reactions : List (Slice Rational)} {raw : RawMoments}
    (hS : Registered S) (receipt : raw.Encodes S.target)
    (shape : witnessShapes S fields y reactions = true) (mode : BlockMode := .full) :
    adjointKernel S budget fields y reactions raw mode = adjointSchedule S budget fields y reactions := by
  rw [adjointKernel_stages, adjoint_stage_eq_scan hS shape mode,
    adjoint_tail_eq hS fields (counts_of shape).1 mode raw receipt y (shapes_of shape).2.2 budget, adjointSchedule]

end Max.CheckedRefinementVerdict

/-- info: 'Max.CheckedRefinementVerdict.primalKernel_eq_schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementVerdict.primalKernel_eq_schedule

/-- info: 'Max.CheckedRefinementVerdict.adjointKernel_eq_schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.CheckedRefinementVerdict.adjointKernel_eq_schedule
