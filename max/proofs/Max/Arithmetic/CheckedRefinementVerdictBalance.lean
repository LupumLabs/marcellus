import Max.Arithmetic.CheckedRefinementVerdictInputs

/-! Each equilibrium test retains its patch and column indices, including under a checked
arithmetic refusal earlier in the scan. -/

namespace Max.CheckedRefinementVerdict

open Aeneas Aeneas.Std Result ControlFlow
open MaxEllipsoidCurlSource.ellipsoid_curl.kernel
open MaxWhitneyVerdictSource.patch_curl.chain
open CheckedRefinement CheckedRefinementAdjoint

set_option autoImplicit false

theorem column_check_eq {S : System} (hS : Registered S) (P : Patch) (mem : P ∈ S.patches)
    (u y force : Slice Rational) (hu : u.length = P.gram.columns) (hy : y.length = S.target.length)
    (hf : force.length = P.traceEdges.length) (c : Usize) (hi : c.val < u.length) :
    verdict.column_check (blockOf P) u y force c = columnCheck P u y force c.val := by
  have width := hS.shaped.width P mem
  have hw := hS.work P mem
  have ht := hS.trace P mem
  have wc := hw.2.1.le.trans width
  have tc := ht.2.1.le.trans width
  have ci := hi.le.trans (hu.le.trans width)
  have wr := hw.1.le.trans (hS.target.1.trans (by decide : 64 ≤ UScalar.cMax .Usize))
  obtain ⟨p, found⟩ := List.mem_iff_getElem?.mp mem
  have tr := ht.1.le.trans ((hS.traceWidth found).trans (by decide : 64 ≤ UScalar.cMax .Usize))
  have bound : c.val * P.gram.columns + P.gram.columns ≤ P.gram.entries.length := by
    rw [← Nat.succ_mul, (hS.gram P mem).2.2]
    exact Nat.mul_le_mul_right _ (hi.trans_eq hu)
  simp only [verdict.column_check, blockOf, row_action_eq P.gram c u width hu bound,
    column_action_eq P.work c y wc wr ci (hy.trans hw.1.symm),
    column_action_eq P.trace c force tc tr ci (hf.trans ht.1.symm), columnCheck, bindC]
  cases rowAction P.gram c.val u with
  | fail | div => rfl
  | ok o => cases o with
    | none => rfl
    | some action =>
      simp only [bind_tc_ok]
      cases columnAction P.work c.val y with
      | fail | div => rfl
      | ok o => cases o with
        | none => rfl
        | some w =>
          simp only [bind_tc_ok]
          cases columnAction P.trace c.val force with
          | fail | div => rfl
          | ok o => cases o <;> rfl

def checkColumn (P : Patch) (u y force : Slice Rational) (patch : Usize) (c : ℕ) :=
  checkedFailure verdict.AdjointFailure.Arithmetic (.PatchEquilibrium patch (indexWord c)) (columnCheck P u y force c)

theorem equilibrium_eq {S : System} (hS : Registered S) (P : Patch) (mem : P ∈ S.patches)
    (u y force : Slice Rational) (hu : u.length = P.gram.columns) (hy : y.length = S.target.length)
    (hf : force.length = P.traceEdges.length) (p : Usize) :
    verdict.equilibrium (blockOf P) u p y force = firstFailure (checkColumn P u y force p) (List.range u.length) := by
  let body := verdict.equilibrium_loop.body (blockOf P) u p y force
  apply scanSuffix (List.range u.length) (checkColumn P u y force p) body _ _ 0#usize (by simp)
  · intro i hi
    have stop : ¬ i < u.len := by change ¬ i.val < _; simp [hi]
    simp only [body, verdict.equilibrium_loop.body, if_neg stop]
  · intro i hi
    rw [List.length_range] at hi
    have test : i < u.len := by change i.val < _; rwa [Slice.len_val]
    obtain ⟨j, next, hv⟩ := nextIndex i hi u.property
    refine ⟨j, hv, ?_⟩
    have idx := word_of_index (i := i) (hi.le.trans (hu.le.trans (hS.shaped.width P mem)))
    simp only [body, verdict.equilibrium_loop.body, if_pos test, next, bind_tc_ok, List.getElem_range,
      column_check_eq hS P mem u y force hu hy hf i hi, checkColumn, idx, checkedFailure]
    cases columnCheck P u y force i.val with
    | fail | div => rfl
    | ok o => cases o with
      | none => rfl
      | some b => cases b <;> rfl

theorem project_equilibrium {S : System} (hS : Registered S) (P : Patch) (mem : P ∈ S.patches)
    (u y force : Slice Rational) (hu : u.length = P.gram.columns) (hy : y.length = S.target.length)
    (hf : force.length = P.traceEdges.length) (p : Usize) :
    projectAdjoint (verdict.equilibrium (blockOf P) u p y force) = equilibrium P u y force := by
  rw [equilibrium_eq hS P mem u y force hu hy hf p, projectAdjoint, project_firstFailure _ adjointCode_terminal]
  apply allC_congr
  intro c _
  exact project_checkedFailure adjointCode .Arithmetic (.PatchEquilibrium p (indexWord c)) rfl rfl _

/-- The proof-side normal form retaining the exact equilibrium mismatch, which the projected
word specification represents by `false`. -/
def patchCheck (S : System) (fields : List (Slice Rational)) (y : Slice Rational)
    (reactions : List (Slice Rational)) (p : ℕ) : Result (Option verdict.AdjointFailure) :=
  match S.patches[p]?, fields[p]? with
  | some P, some u => afterWord .Arithmetic (forceVector S reactions p P) fun force =>
      firstFailure (checkColumn P u y force (indexWord p)) (List.range u.length)
  | _, _ => fail .arrayOutOfBounds

theorem project_patchCheck (S : System) (fields : List (Slice Rational)) (y : Slice Rational)
    (reactions : List (Slice Rational)) (p : ℕ) :
    projectAdjoint (patchCheck S fields y reactions p) = patchStage S fields y reactions p := by
  unfold patchCheck patchStage lookupC
  cases S.patches[p]? with
  | none => rfl
  | some P => cases fields[p]? with
    | none => rfl
    | some u =>
      simp only [bindC, ret, bind_tc_ok]
      unfold projectAdjoint
      rw [project_afterWord adjointCode .Arithmetic rfl]
      apply congrArg (bindC (forceVector S reactions p P))
      funext force
      rw [project_firstFailure _ adjointCode_terminal]
      apply allC_congr
      intro c _
      exact project_checkedFailure adjointCode .Arithmetic (.PatchEquilibrium (indexWord p) (indexWord c)) rfl rfl _

end Max.CheckedRefinementVerdict
