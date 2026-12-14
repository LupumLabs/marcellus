import Max.Arithmetic.CheckedRefinementVerdictPatch

/-! The outer adjoint scan over patches, preserving the outcome and indices of the first
failed equilibrium. -/

namespace Max.CheckedRefinementVerdict

open Aeneas Aeneas.Std Result ControlFlow
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel
open MaxWhitneyVerdictSource.patch_curl.chain
open CheckedRefinement CheckedRefinementAdjoint

set_option autoImplicit false

theorem adjoint_stage_eq_scan {S : System} (hS : Registered S) {fields : List (Slice Rational)}
    {y : Slice Rational} {reactions : List (Slice Rational)} (shape : witnessShapes S fields y reactions = true)
    (mode : BlockMode) :
    verdict.adjoint_stage (fieldsOf fields) (topologyOf S mode) (chartsOf S mode) y (fieldsOf reactions) =
      firstFailure (patchCheck S fields y reactions) (List.range fields.length) := by
  let body := verdict.adjoint_stage_loop.body (fieldsOf fields) (topologyOf S mode) (chartsOf S mode) y (fieldsOf reactions)
  have count := (counts_of shape).1
  have fits : fields.length ≤ Usize.max := count ▸ patchBound hS
  have len : (fieldsOf fields).len.val = fields.length := by rw [Slice.len_val, fieldsOf_len fits]
  apply scanSuffix (List.range fields.length) (patchCheck S fields y reactions) body _ _ 0#usize (by simp)
  · intro i endAt
    simp [body, verdict.adjoint_stage_loop.body, UScalar.lt_equiv, len, endAt]
  · intro i inside
    have hf : i.val < fields.length := by simpa using inside
    have hp : i.val < S.patches.length := hf.trans_eq count
    obtain ⟨j, next, hj⟩ := nextIndex i hf fits
    refine ⟨j, hj, ?_⟩
    have step := patch_equilibrium_eq hS shape i hf mode
    simp only [body, verdict.adjoint_stage_loop.body, UScalar.lt_equiv, len, hf, if_true,
      show (topologyOf S mode).patches.deref = patchesOf S mode by rfl, block_at_eq hS mode i hp,
      bind_tc_ok, fieldsOf_read fits i hf, deref_asVec, step, next, List.getElem_range]
    cases patchCheck S fields y reactions i.val with
    | fail | div => rfl
    | ok o => cases o <;> rfl

theorem project_adjoint_stage {S : System} (hS : Registered S) {fields : List (Slice Rational)}
    {y : Slice Rational} {reactions : List (Slice Rational)} (shape : witnessShapes S fields y reactions = true)
    (mode : BlockMode) :
    projectAdjoint (verdict.adjoint_stage (fieldsOf fields) (topologyOf S mode) (chartsOf S mode) y (fieldsOf reactions)) =
      equilibria S fields y reactions := by
  rw [adjoint_stage_eq_scan hS shape mode, projectAdjoint, project_firstFailure _ adjointCode_terminal]
  apply allC_congr
  intro p _
  exact project_patchCheck ..

end Max.CheckedRefinementVerdict
