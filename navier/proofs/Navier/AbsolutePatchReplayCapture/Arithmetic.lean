import Navier.AbsolutePatchReplayCapture.Funs

/-! Exact arithmetic and contiguous term selection in the emitted replay. -/

namespace Navier.AbsolutePatchReplayCapture

open Aeneas Aeneas.Std Result WP ControlFlow NavierAbsolutePatchReplayCapture
open replay (ReplayTerm ReplayGroup)

/-- The half-open window of source terms at a single dense key. -/
def termWindow (terms : List ReplayTerm) (start stop : Nat) : List ReplayTerm :=
  (terms.drop start).take (stop - start)

def coefficientSum (terms : List ReplayTerm) : Int :=
  (terms.map (fun term => term.coefficient.val)).sum

def lowerProduct (group : ReplayGroup) (terms : List ReplayTerm) : Int :=
  min (coefficientSum terms * group.lower.val) (coefficientSum terms * group.upper.val)

def upperProduct (group : ReplayGroup) (terms : List ReplayTerm) : Int :=
  max (coefficientSum terms * group.lower.val) (coefficientSum terms * group.upper.val)

private theorem checked_add_value {x y z : I128} (called : I128.checked_add x y = some z) :
    z.val = x.val + y.val := by
  change core.num.checked_add_IScalar x y = some z at called
  have spec := I128.checked_add_bv_spec x y
  rw [called] at spec
  exact spec.2.2.1

private theorem checked_mul_value {x y z : I128} (called : I128.checked_mul x y = some z) :
    z.val = x.val * y.val := by
  change core.num.checked_mul_IScalar x y = some z at called
  have spec := I128.checked_mul_bv_spec x y
  rw [called] at spec
  exact spec.2.2.1

theorem next_index {index bound : Usize} (within : index < bound) :
    ∃ next, index + 1#usize = ok next ∧ next.val = index.val + 1 := by
  have less := (UScalar.lt_equiv index bound).1 within
  have cap := bound.hmax
  exact spec_imp_exists (UScalar.add_spec (x := index) (y := 1#usize) (by scalar_tac))

private theorem window_next (terms : List ReplayTerm) {start index : Nat}
    (start_le : start ≤ index) (inside : index < terms.length) :
    termWindow terms start (index + 1) = termWindow terms start index ++ [terms[index]] := by
  simp [termWindow, show index + 1 - start = (index - start) + 1 by omega,
    List.take_add_one, List.getElem?_drop, show start + (index - start) = index by omega,
    List.getElem?_eq_getElem inside]

private def GroupSum (terms : List ReplayTerm) (key start stop : Nat) (out : Option I128) : Prop :=
  match out with
  | none => True
  | some coefficient =>
      let window := termWindow terms start stop
      (∀ t ∈ window, t.key.val = key) ∧ coefficient.val = coefficientSum window

private theorem group_sum_spec (terms : Slice ReplayTerm) (key start stop : Usize)
    (start_le : start.val ≤ stop.val) (stop_le : stop.val ≤ terms.val.length) :
    replay.sum_group terms key start stop ⦃ out => GroupSum terms.val key.val start.val stop.val out ⦄ := by
  unfold replay.sum_group replay.sum_group_loop
  apply loop.spec_decr_nat
    (measure := fun state : Option I128 × Usize => stop.val - state.2.val)
    (inv := fun state : Option I128 × Usize =>
      start.val ≤ state.2.val ∧ state.2.val ≤ stop.val ∧
      GroupSum terms.val key.val start.val state.2.val state.1)
  · rintro ⟨sum, index⟩ ⟨at_start, at_stop, exactSum⟩
    dsimp only at at_start at_stop exactSum
    by_cases running : index < stop
    · obtain ⟨next, advanced, nextVal⟩ := next_index running
      have less := (UScalar.lt_equiv index stop).1 running
      have next_le : next.val ≤ stop.val := by omega
      have next_start : start.val ≤ next.val := by omega
      have decreased : stop.val - next.val < stop.val - index.val := by omega
      cases sum with
      | none =>
        simpa only [replay.sum_group_loop.body, if_pos running, bind_tc_ok, advanced, spec_ok] using
          (show (start.val ≤ next.val ∧ next.val ≤ stop.val ∧
              GroupSum terms.val key.val start.val next.val none) ∧
              stop.val - next.val < stop.val - index.val from
            ⟨⟨next_start, next_le, trivial⟩, decreased⟩)
      | some sum =>
        have inside : index.val < terms.val.length := less.trans_le stop_le
        obtain ⟨term, read, termVal⟩ := spec_imp_exists (Slice.index_usize_spec terms index inside)
        have window : termWindow terms.val start.val next.val =
            termWindow terms.val start.val index.val ++ [term] := by
          rw [nextVal, window_next terms.val at_start inside, termVal]
        by_cases same : term.key = key
        · have added : replay.add_term sum key term = ok (I128.checked_add sum term.coefficient) := by
            simp [replay.add_term, same]
          simp only [replay.sum_group_loop.body, if_pos running, read, bind_tc_ok, added, advanced, spec_ok]
          refine ⟨⟨next_start, next_le, ?_⟩, decreased⟩
          cases addition : I128.checked_add sum term.coefficient with
          | none => trivial
          | some updated =>
            obtain ⟨keys, value⟩ := exactSum
            change (∀ t ∈ termWindow terms.val start.val next.val, t.key.val = key.val) ∧
              updated.val = coefficientSum (termWindow terms.val start.val next.val)
            rw [window]
            refine ⟨?_, ?_⟩
            · intro t member
              rcases List.mem_append.mp member with before | last
              · exact keys t before
              · rw [List.mem_singleton.mp last, same]
            · simp only [checked_add_value addition, value, coefficientSum, List.map_append,
                List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
        · have refused : replay.add_term sum key term = ok none := by
            simp [replay.add_term, (UScalar.eq_equiv term.key key).not.1 same]
          simp only [replay.sum_group_loop.body, if_pos running, read, bind_tc_ok, refused, advanced, spec_ok]
          exact ⟨⟨next_start, next_le, trivial⟩, decreased⟩
    · have at_end : index.val = stop.val := by
        have := (UScalar.lt_equiv index stop).not.1 running
        omega
      simpa only [replay.sum_group_loop.body, if_neg running, spec_ok, at_end] using exactSum
  · simp [GroupSum, termWindow, coefficientSum, start_le]

theorem sum_group_accepted {terms : Slice ReplayTerm} {key start stop : Usize} {coefficient : I128}
    (start_le : start.val ≤ stop.val) (stop_le : stop.val ≤ terms.val.length)
    (called : replay.sum_group terms key start stop = ok (some coefficient)) :
    let window := termWindow terms.val start.val stop.val
    (∀ t ∈ window, t.key.val = key.val) ∧ coefficient.val = coefficientSum window := by
  have spec := group_sum_spec terms key start stop start_le stop_le
  rw [called, spec_ok] at spec
  exact spec

theorem add_interval_accepted {total output : I128 × I128} {coefficient lower upper : I128}
    (ordered : lower.val ≤ upper.val)
    (called : replay.add_interval total coefficient lower upper = ok (some output)) :
    output.1.val = total.1.val + min (coefficient.val * lower.val) (coefficient.val * upper.val) ∧
    output.2.val = total.2.val + max (coefficient.val * lower.val) (coefficient.val * upper.val) := by
  cases leftCall : I128.checked_mul coefficient lower with
  | none => simp [replay.add_interval, lift, leftCall] at called
  | some left =>
    cases rightCall : I128.checked_mul coefficient upper with
    | none => simp [replay.add_interval, lift, leftCall, rightCall] at called
    | some right =>
      have pairChoice :
          (if coefficient < 0#i128 then ok (right, left) else ok (left, right)) =
            ok (if coefficient < 0#i128 then right else left,
                if coefficient < 0#i128 then left else right) := by
        split <;> simp_all
      simp only [replay.add_interval, lift, leftCall, rightCall, bind_tc_ok, pairChoice] at called
      let lo := if coefficient < 0#i128 then right else left
      let hi := if coefficient < 0#i128 then left else right
      change (match I128.checked_add total.1 lo with
        | none => ok none
        | some nextLo => match I128.checked_add total.2 hi with
          | none => ok none
          | some nextHi => ok (some (nextLo, nextHi))) = ok (some output) at called
      cases lowCall : I128.checked_add total.1 lo with
      | none => simp [lowCall] at called
      | some nextLo =>
        cases highCall : I128.checked_add total.2 hi with
        | none => simp [lowCall, highCall] at called
        | some nextHi =>
          simp only [lowCall, highCall, Result.ok.injEq, Option.some.injEq] at called
          subst output
          dsimp only
          rw [checked_add_value lowCall, checked_add_value highCall]
          by_cases negative : coefficient < 0#i128
          · have sign := (IScalar.lt_equiv coefficient 0#i128).1 negative
            have reverse : coefficient.val * upper.val ≤ coefficient.val * lower.val :=
              mul_le_mul_of_nonpos_left ordered (by simpa using sign.le)
            simp [lo, hi, negative, checked_mul_value leftCall, checked_mul_value rightCall,
              min_eq_right reverse, max_eq_left reverse]
          · have sign := (IScalar.lt_equiv coefficient 0#i128).not.1 negative
            have direct : coefficient.val * lower.val ≤ coefficient.val * upper.val :=
              mul_le_mul_of_nonneg_left ordered (by simpa using le_of_not_gt sign)
            simp [lo, hi, negative, checked_mul_value leftCall, checked_mul_value rightCall,
              min_eq_left direct, max_eq_right direct]

end Navier.AbsolutePatchReplayCapture
