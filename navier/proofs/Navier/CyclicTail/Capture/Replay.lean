import Navier.CheckedLoop
import Navier.CyclicTail.Scan
import Navier.CyclicTail.Capture.Funs

/-!
Recover the integer certificate from the captured Rust gate. A successful
checked operation gives its exact natural-number value. The search needs
only a valid upper endpoint or the initial sentinel. Adding all six costs
before the budget check excludes that sentinel on every accepted row.
-/

namespace Navier.CyclicTail

open Aeneas Aeneas.Std Result ControlFlow
open Navier.CheckedLoop
open NavierCyclicTailCapture hom_poly.cyclic hom_poly.kernel

set_option autoImplicit false
set_option warningAsError true

/-- Both checked addition and multiplication reduce to `tryMk`. -/
private theorem checked_step {n : ℕ} {rest : U128 → Result Bool}
    (run : (UScalar.tryMk .U128 n >>= rest) = ok true) :
    ∃ v, v.val = n ∧ rest v = ok true := by
  obtain ⟨v, h, run⟩ := bind_ok_of_ok run
  exact ⟨v, unsigned h, run⟩

private theorem fits_sound {x w y z cap : U128}
    (run : fits x w y z cap = ok true) : Fits x.val w.val y.val z.val cap.val := by
  unfold fits at run
  repeat obtain ⟨_, _, run⟩ := checked_step run
  split at run
  · rename_i upper
    repeat obtain ⟨_, _, run⟩ := checked_step run
    simp only [Result.ok.injEq, decide_eq_true_eq] at run
    simp only [UScalar.le_equiv, *] at upper run
    exact ⟨upper, run⟩
  · cases run

private theorem div_val {x y out : U128} (run : x / y = ok out) :
    out.val = x.val / y.val := by
  change UScalar.div x y = ok out at run
  unfold UScalar.div at run
  split at run
  · cases Result.ok.inj run
    rfl
  · cases run

private theorem rem_val {x y out : U128} (run : x % y = ok out) :
    out.val = x.val % y.val := by
  change UScalar.rem x y = ok out at run
  unfold UScalar.rem at run
  split at run
  · cases Result.ok.inj run
    rfl
  · cases run

private theorem sub_val {x y out : U128} (run : x - y = ok out) :
    out.val = x.val - y.val := by
  have h := UScalar.sub_equiv x y
  rw [run] at h
  rw [h.2.1, Nat.add_sub_cancel]

/-- Only a successful test replaces the upper endpoint. -/
private theorem search_sound {x w y z cap : U128}
    (run : search x w y z = ok cap) :
    cap.val = 10001 ∨ Fits x.val w.val y.val z.val cap.val := by
  unfold search search_loop at run
  refine loop_of_ok run (fun s => s.1.val ≤ s.2.val ∧
    (s.2.val = 10001 ∨ Fits x.val w.val y.val z.val s.2.val)) ?_ ?_
  · exact ⟨by decide, .inl rfl⟩
  rintro ⟨lo, hi⟩ ⟨ordered, upper⟩ flow call
  dsimp only at ordered upper call
  by_cases more : lo < hi
  · simp only [search_loop.body, if_pos more] at call
    obtain ⟨sum, add, call⟩ := bind_ok_of_ok call
    obtain ⟨mid, half, call⟩ := bind_ok_of_ok call
    obtain ⟨passed, checked, call⟩ := bind_ok_of_ok call
    have hsum : sum.val = lo.val + hi.val := unsigned add
    have hmid : mid.val = sum.val / 2 := div_val half
    have hlt : lo.val < hi.val := more
    cases passed with
    | true =>
      cases Result.ok.inj call
      exact ⟨by dsimp; omega, .inr (fits_sound checked)⟩
    | false =>
      simp only [Bool.false_eq_true, if_false] at call
      obtain ⟨next, inc, call⟩ := bind_ok_of_ok call
      have hnext : next.val = mid.val + 1 := unsigned inc
      cases Result.ok.inj call
      exact ⟨by dsimp; omega, upper⟩
  · simp only [search_loop.body, if_neg more, Result.ok.injEq] at call
    subst flow
    intro same
    have heq : lo.val = hi.val := le_antisymm ordered (le_of_not_gt more)
    rw [← same, heq]
    exact upper

/-- The row budget keeps every individual edge below the rejecting sentinel. -/
private theorem edge_sound {x w y z cap : U128}
    (run : edge x w y z = ok cap) (small : cap.val ≤ 10000) :
    Covers x.val w.val y.val z.val cap.val := by
  unfold edge at run
  split_ifs at run <;> try exact .inr ((search_sound run).resolve_left (by omega))
  · rename_i hx hy hz
    exact .inl ⟨.inl hx, hy, hz⟩
  · rename_i _ hw hy hz
    exact .inl ⟨.inr hw, hy, hz⟩

private theorem pair_sound {x y z cost : U128}
    (run : pair x y z = ok cost) (small : cost.val ≤ 10000) :
    PairBound x.val y.val z.val cost.val := by
  unfold pair at run
  obtain ⟨w, hw, run⟩ := bind_ok_of_ok run
  obtain ⟨lo, hlo, run⟩ := bind_ok_of_ok run
  obtain ⟨v, hv, run⟩ := bind_ok_of_ok run
  obtain ⟨hi, hhi, run⟩ := bind_ok_of_ok run
  have total : cost.val = lo.val + hi.val := unsigned run
  have hw' : w.val = inward x.val := by
    unfold inward
    split at hw
    · rename_i hx
      cases Result.ok.inj hw
      have zero : x.val = 0 := (UScalar.eq_equiv _ _).mp hx
      rw [if_pos zero]
      rfl
    · rename_i hx
      have nz : x.val ≠ 0 := (UScalar.eq_equiv _ _).not.mp hx
      rw [if_neg nz]
      exact sub_val hw
  have hv' : v.val = x.val + 1 := unsigned hv
  refine ⟨lo.val, hi.val, ?_, ?_, total.symm⟩
  · rw [← hw']
    exact edge_sound hlo (by omega)
  · rw [← hv']
    exact edge_sound hhi (by omega)

private theorem row_sound {x y z p q pq r row budget : U128}
    (hp : pair x y z = ok p) (hq : pair y z x = ok q) (hpq : p + q = ok pq)
    (hr : pair z x y = ok r) (hrow : pq + r = ok row)
    (bound : row.val ≤ budget.val) (small : budget.val ≤ 10000) :
    RowBound x.val y.val z.val budget.val := by
  have h1 : pq.val = p.val + q.val := unsigned hpq
  have h2 : row.val = pq.val + r.val := unsigned hrow
  exact ⟨p.val, q.val, r.val, pair_sound hp (by omega), pair_sound hq (by omega),
    pair_sound hr (by omega), by omega⟩

/-- The cursor is the first unverified base-seven index. -/
private theorem rows_sound {budget : U128} (small : budget.val ≤ 10000)
    (run : check_cyclic_tail_floor_loop budget 0#u128 = ok HomStatus.Ok) :
    Near budget.val := by
  unfold check_cyclic_tail_floor_loop at run
  refine loop_of_ok run (fun cursor => ∀ i, i < cursor.val →
    RowBound (i / 49) (i / 7 % 7) (i % 7) budget.val) ?_ ?_
  · simp
  intro cursor prior flow call
  by_cases more : cursor < 343#u128
  · simp only [check_cyclic_tail_floor_loop.body, if_pos more] at call
    obtain ⟨x, hx, call⟩ := bind_ok_of_ok call
    obtain ⟨i, hi, call⟩ := bind_ok_of_ok call
    obtain ⟨y, hy, call⟩ := bind_ok_of_ok call
    obtain ⟨z, hz, call⟩ := bind_ok_of_ok call
    obtain ⟨p, hp, call⟩ := bind_ok_of_ok call
    obtain ⟨q, hq, call⟩ := bind_ok_of_ok call
    obtain ⟨pq, hpq, call⟩ := bind_ok_of_ok call
    obtain ⟨r, hr, call⟩ := bind_ok_of_ok call
    obtain ⟨row, hrow, call⟩ := bind_ok_of_ok call
    by_cases excess : row > budget
    · rw [if_pos excess] at call
      cases Result.ok.inj call
      intro h
      cases h
    rw [if_neg excess] at call
    obtain ⟨next, step, call⟩ := bind_ok_of_ok call
    have inc : next.val = cursor.val + 1 := unsigned step
    cases Result.ok.inj call
    intro j hj
    by_cases earlier : j < cursor.val
    · exact prior j earlier
    have here := row_sound hp hq hpq hr hrow (le_of_not_gt excess) small
    rw [div_val hx, rem_val hy, rem_val hz, div_val hi] at here
    rw [show j = cursor.val by omega]
    exact here
  · simp only [check_cyclic_tail_floor_loop.body, if_neg more, Result.ok.injEq] at call
    subst flow
    intro _ x y z hx hy hz
    have complete : 343 ≤ cursor.val := le_of_not_gt more
    let index := 49 * x + 7 * y + z
    have row := prior index (by omega)
    rw [show index / 49 = x by omega, show index / 7 % 7 = y by omega,
      show index % 7 = z by omega] at row
    exact row

/-- An accepted floor is positive, satisfies the far-field cutoff and leaves
enough budget for all 343 near rows up to coordinate reflections. -/
theorem check_cyclic_tail_floor_sound (floor : U16)
    (ok : check_cyclic_tail_floor floor = Result.ok HomStatus.Ok) :
    0 < floor.val ∧ floor.val ≤ 5000 ∧ Near (10000 - floor.val) := by
  simp only [check_cyclic_tail_floor, lift, bind_tc_ok] at ok
  split_ifs at ok <;> try cases ok
  rename_i nz _ near
  obtain ⟨budget, sub, run⟩ := bind_ok_of_ok ok
  have val : budget.val = 10000 - (UScalar.cast .U128 floor).val := sub_val sub
  rw [U16.cast_U128_val_eq] at val
  have positive : floor.val ≠ 0 := (UScalar.eq_equiv _ _).not.mp nz
  refine ⟨Nat.pos_of_ne_zero positive, le_of_not_gt near, ?_⟩
  rw [← val]
  exact rows_sound (by omega) run

end Navier.CyclicTail

/-- info: 'Navier.CyclicTail.check_cyclic_tail_floor_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.check_cyclic_tail_floor_sound
