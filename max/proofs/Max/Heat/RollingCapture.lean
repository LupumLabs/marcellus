import Max.Generated.RollingSource
import Max.Heat.RollingSchedule

/-!
# Aeneas refinement of the rolling schedule verifier

The loop compares the remaining slice with `accepts`. Its invariant `h ≤ m` ensures
the remaining budget exceeds both heights before the mixed exit is checked.
-/

namespace Max.RollingCapture

open Aeneas Aeneas.Std Result WP
open MaxRollingSource.rolling
open Max.HarmonicLiftRolling

set_option autoImplicit false

private theorem unroll (blocks : Slice U32) (m h k : U32) (i : Usize) :
    verify_from_loop m h k blocks i = (do
      let v ← verify_from_loop.body blocks m h k i
      match v with
      | .done r => ok r
      | .cont (m', h', k', j) => verify_from_loop m' h' k' blocks j) := by
  rw [verify_from_loop, loop.eq_1]
  simp only
  cases verify_from_loop.body blocks m h k i with
  | ok flow => cases flow <;> rfl
  | _ => rfl

/-- The widened factors in the mixed exit test still fit in 32 bits, so both
products are exact in 64 bits. -/
private theorem pair_products (x m : U32) (pos : 0 < x.val) :
    let e := core.convert.num.FromU64U32.from x
    let outer := core.convert.num.FromU64U32.from m
    ∃ a p q : U64, e - 1#u64 = ok a ∧ e * a = ok p ∧ 2#u64 * outer = ok q ∧
      p.val = x.val * (x.val - 1) ∧ q.val = 2 * m.val := by
  intro e outer
  have ev : e.val = x.val := core.convert.num.FromU64U32.from_val_eq _
  have mv : outer.val = m.val := core.convert.num.FromU64U32.from_val_eq _
  obtain ⟨a, sub, av, -⟩ := spec_imp_exists
    (U64.sub_spec (x := e) (y := 1#u64) (by scalar_tac))
  have bound : e.val * a.val ≤ U64.max := by
    have small : e.val ≤ U32.max := by scalar_tac
    exact le_trans (Nat.mul_le_mul small (by scalar_tac : a.val ≤ U32.max)) (by scalar_tac)
  obtain ⟨p, mul, pv⟩ := spec_imp_exists (U64.mul_spec bound)
  obtain ⟨q, double, qv⟩ := spec_imp_exists
    (U64.mul_spec (x := 2#u64) (y := outer) (by scalar_tac))
  exact ⟨a, p, q, sub, mul, double, by rw [pv, av, ev]; rfl, by rw [qv, mv]; rfl⟩

/-- From any checkpoint with ordered heights, the loop decides the unprocessed
suffix and returns a Rust result even if a proposed width or budget is invalid. -/
private theorem verify_from_loop_spec (blocks : Slice U32) (m h k : U32) (i : Usize)
    (le : h.val ≤ m.val) :
    ∃ r, verify_from_loop m h k blocks i = ok r ∧
      (r = core.result.Result.Ok () ↔
        accepts m.val h.val k.val ((blocks.val.drop i.val).map UScalar.val) = true) := by
  rw [unroll]
  by_cases more : i.val < blocks.length
  · obtain ⟨c, read, cv⟩ := spec_imp_exists (Slice.index_usize_spec blocks i more)
    rw [List.drop_eq_getElem_cons more, List.map_cons, ← cv, accepts]
    simp only [verify_from_loop.body, UScalar.lt_equiv, Slice.len_val, more, if_true, read,
      bind_tc_ok, UScalar.eq_equiv, show (0#u32).val = 0 from rfl, gt_iff_lt, ge_iff_le,
      UScalar.le_equiv, Bool.and_eq_true, decide_eq_true_eq]
    split
    · exact ⟨_, rfl, by simp; omega⟩
    split
    · exact ⟨_, rfl, by simp; omega⟩
    split
    · exact ⟨_, rfl, by simp; omega⟩
    -- The check c < k leaves space for both the width and the checkpoint.
    obtain ⟨cost, add, costVal⟩ := spec_imp_exists
      (U32.add_spec (x := c) (y := 1#u32) (by scalar_tac))
    obtain ⟨r, sub, rVal, -⟩ := spec_imp_exists
      (U32.sub_spec (x := k) (y := cost) (by scalar_tac))
    have rv : r.val = k.val - c.val - 1 := by rw [rVal, costVal, Nat.sub_sub]; rfl
    simp only [add, sub, bind_tc_ok]
    split
    · exact ⟨_, rfl, by simp; omega⟩
    -- Here h ≤ m < r, hence the extra budget has a predecessor.
    obtain ⟨x, extra, xv, -⟩ := spec_imp_exists
      (U32.sub_spec (x := r) (y := h) (by omega))
    obtain ⟨a, p, q, pred, mul, double, pv, qv⟩ := pair_products x m (by omega)
    simp only [extra, lift, bind_tc_ok, pred, mul, double, pv, qv, xv, rv]
    split
    · exact ⟨_, rfl, by simp; omega⟩
    obtain ⟨h', shrink, hv, -⟩ := spec_imp_exists
      (U32.sub_spec (x := h) (y := c) (by omega))
    have incBound : i.val + (1#usize).val ≤ Usize.max := le_trans more blocks.property
    obtain ⟨j, inc, jv⟩ := spec_imp_exists (Usize.add_spec incBound)
    obtain ⟨out, run, iffOk⟩ := verify_from_loop_spec blocks h h' r j (by omega)
    simp only [shrink, inc, bind_tc_ok]
    refine ⟨out, run, ?_⟩
    rw [iffOk, hv, rv, jv]
    exact (and_iff_right (by omega)).symm
  · rw [List.drop_of_length_le (not_lt.mp more), List.map_nil, accepts]
    simp only [verify_from_loop.body, UScalar.lt_equiv, Slice.len_val, more, if_false,
      bne_iff_ne, ne_eq, UScalar.eq_equiv, show (0#u32).val = 0 from rfl, decide_eq_true_eq]
    split
    · exact ⟨_, rfl, by simp; omega⟩
    split
    · obtain ⟨cost, add, val⟩ := spec_imp_exists (U64.add_spec
        (x := core.convert.num.FromU64U32.from m) (y := 2#u64) (by
          rw [core.convert.num.FromU64U32.from_val_eq]; scalar_tac))
      simp only [lift, bind_tc_ok, add, val, core.convert.num.FromU64U32.from_val_eq,
        show (2#u64).val = 2 from rfl]
      split <;> exact ⟨_, rfl, by simp; omega⟩
    · exact ⟨_, rfl, by simp; omega⟩
termination_by blocks.length - i.val
decreasing_by simp at jv; omega

/-- Every call to the Rust verifier terminates without a runtime error. Its inner
result is successful exactly for schedules accepted by the natural-number model. -/
theorem verify_rolling_schedule_spec (digits budget : U32) (blocks : Slice U32) :
    ∃ r, verify_rolling_schedule digits budget blocks = ok r ∧
      (r = core.result.Result.Ok () ↔
        accepts digits.val digits.val budget.val (blocks.val.map UScalar.val) = true) := by
  exact verify_from_loop_spec blocks digits digits budget 0#usize le_rfl

/-- A successful replay certifies the rolling schedule budget. -/
theorem fits_of_verified {digits budget : U32} {blocks : Slice U32}
    (run : verify_rolling_schedule digits budget blocks = ok (core.result.Result.Ok ())) :
    Fits digits.val digits.val budget.val := by
  obtain ⟨r, hr, iffOk⟩ := verify_rolling_schedule_spec digits budget blocks
  exact fits_of_accepts le_rfl (iffOk.mp (Result.ok.inj (hr.symm.trans run)))

/-- Each width consumes at least one digit, so both the entries
and the length of an accepted list fit in the initial height. -/
private theorem encode {m h k : ℕ} {cs : List ℕ} (ok : accepts m h k cs = true)
    (size : h ≤ U32.max) :
    ∃ ws : List U32, ws.length ≤ h ∧ ws.map UScalar.val = cs := by
  induction cs generalizing m h k with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons c cs ih =>
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨pos, le, _⟩, tail⟩ := ok
    obtain ⟨ws, len, eq⟩ := ih tail (by omega)
    let width := U32.ofNat c (by scalar_tac)
    refine ⟨width :: ws, by rw [List.length_cons]; omega, ?_⟩
    simp [width, eq]

/-- Preserve the actual widths, including the planner's tie choices. -/
theorem verified_of_accepts {digits budget : U32} {cs : List ℕ}
    (okList : accepts digits.val digits.val budget.val cs = true) :
    ∃ blocks : Slice U32, blocks.val.map UScalar.val = cs ∧
      verify_rolling_schedule digits budget blocks = ok (core.result.Result.Ok ()) := by
  obtain ⟨ws, len, eq⟩ := encode okList (by scalar_tac)
  let blocks : Slice U32 := ⟨ws, len.trans (by scalar_tac)⟩
  obtain ⟨_, run, iffOk⟩ := verify_rolling_schedule_spec digits budget blocks
  exact ⟨blocks, eq, run.trans (congrArg _ (iffOk.mpr (eq.symm ▸ okList)))⟩

/-- Existence of an accepted Rust certificate is equivalent to the
finite rolling rules for every representable length and budget. -/
theorem certificate_iff (digits budget : U32) :
    (∃ blocks, verify_rolling_schedule digits budget blocks = ok (core.result.Result.Ok ())) ↔
      Fits digits.val digits.val budget.val := by
  constructor
  · rintro ⟨_, run⟩
    exact fits_of_verified run
  intro fit
  obtain ⟨_, okList⟩ := fit.accepted
  obtain ⟨blocks, _, run⟩ := verified_of_accepts (digits := digits) (budget := budget) okList
  exact ⟨blocks, run⟩

end Max.RollingCapture
