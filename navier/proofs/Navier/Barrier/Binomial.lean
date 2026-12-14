import Navier.BarrierSource.Funs
import Mathlib.Data.Nat.Choose.Basic

/-! Native binomial normalization on the admitted Bernstein degrees. -/

open Aeneas Aeneas.Std Result WP NavierBarrierSource

namespace Navier.SourceProofs.Barrier.Binomial

theorem choose_bound (n k : ℕ) (degree : n ≤ 12) : n.choose k ≤ 924 := by
  calc
    n.choose k ≤ (12 : ℕ).choose k := Nat.choose_le_choose k degree
    _ ≤ (12 : ℕ).choose (12 / 2) := Nat.choose_le_middle k 12
    _ = 924 := by decide

private theorem quotient (n i : ℕ) :
    ((n.choose i : ℤ) * (n - i : ℕ)).tdiv (i + 1 : ℕ) = n.choose (i + 1) := by
  apply Int.tdiv_eq_of_eq_mul_left (by positivity)
  exact_mod_cast (Nat.choose_succ_right_eq n i).symm

private theorem update (n i : Std.Usize) (value : Std.I64)
    (degree : n.val ≤ 12) (inside : i.val < n.val)
    (prior : value.val = n.val.choose i.val) :
    (do
      let difference ← n - i
      let factor ← lift (UScalar.hcast .I64 difference)
      let product ← value * factor
      let successor ← i + 1#usize
      let divisor ← lift (UScalar.hcast .I64 successor)
      product / divisor) ⦃ result => result.val = n.val.choose (i.val + 1) ⦄ := by
  obtain ⟨difference, sub_eq, sub_value, _⟩ := spec_imp_exists
    (Std.Usize.sub_spec (x := n) (y := i) (by omega))
  obtain ⟨factor, cast_factor, factor_value⟩ := spec_imp_exists
    (UScalar.hcast_inBounds_spec .I64 difference (by scalar_tac))
  have bounded := choose_bound n.val i.val degree
  have nonnegative : 0 ≤ value.val * factor.val := by
    rw [prior, factor_value]
    positivity
  have product_bound : value.val * factor.val ≤ 11088 := by
    rw [prior, factor_value, sub_value]
    have hc : (n.val.choose i.val : ℤ) ≤ 924 := by exact_mod_cast bounded
    have hd : ((n.val - i.val : ℕ) : ℤ) ≤ 12 := by omega
    nlinarith [Int.natCast_nonneg (n.val.choose i.val), Int.natCast_nonneg (n.val - i.val)]
  obtain ⟨product, mul_eq, product_value⟩ := spec_imp_exists
    (Std.I64.mul_spec (x := value) (y := factor) (by scalar_tac) (by scalar_tac))
  obtain ⟨successor, add_eq, successor_value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  obtain ⟨divisor, cast_divisor, divisor_value⟩ := spec_imp_exists
    (UScalar.hcast_inBounds_spec .I64 successor (by scalar_tac))
  obtain ⟨result, div_eq, result_value⟩ := Std.IScalar.div_spec
    (x := product) (y := divisor) (by scalar_tac) (by scalar_tac)
  simp only [sub_eq, bind_tc_ok, cast_factor, mul_eq, add_eq, cast_divisor, div_eq, spec_ok]
  rw [result_value, product_value, prior, factor_value, sub_value, divisor_value]
  have hs : successor.val = i.val + 1 := by scalar_tac
  rw [hs]
  exact quotient n.val i.val

theorem loop_spec (n k : Std.Usize) (degree : n.val ≤ 12) (index : k.val ≤ n.val) :
    barrier.polynomial.choose_loop ⟨0#usize, k⟩ n 1#i64
      ⦃ result => result.val = n.val.choose k.val ⦄ := by
  unfold barrier.polynomial.choose_loop
  apply loop.spec_decr_nat
    (measure := fun (iter, _) => k.val - iter.start.val)
    (inv := fun (iter, value) => iter.end = k ∧ iter.start.val ≤ k.val ∧
      value.val = n.val.choose iter.start.val)
    (post := fun (result : Std.I64) => result.val = (n.val.choose k.val : ℤ))
    (body := fun (iter, value) => barrier.polynomial.choose_loop.body n iter value)
    (x := ((⟨0#usize, k⟩ : core.ops.range.Range Std.Usize), 1#i64))
  · rintro ⟨iter, value⟩ ⟨end_eq, count, prior⟩
    dsimp only at end_eq count prior ⊢
    by_cases inside : iter.start.val < k.val
    · obtain ⟨⟨option, next⟩, advanced, option_eq, next_count, next_end⟩ := spec_imp_exists
        (core.iter.range.IteratorRange.next_Usize_some_spec iter (by simpa [end_eq] using inside))
      subst option
      obtain ⟨result, updated, result_value⟩ := spec_imp_exists
        (update n iter.start value degree (by omega) prior)
      unfold barrier.polynomial.choose_loop.body
      simp! only [advanced, bind_tc_ok]
      have appended := congrArg
        (fun (computation : Result Std.I64) => computation >>= fun result =>
          ok (ControlFlow.cont (next, result) : ControlFlow _ Std.I64)) updated
      simp only [bind_assoc_eq, bind_tc_ok] at appended
      rw [appended]
      simp only [spec_ok]
      exact ⟨⟨next_end.trans end_eq, by omega, by simpa only [next_count] using result_value⟩, by omega⟩
    · obtain ⟨⟨option, next⟩, finished, option_eq, next_eq⟩ := spec_imp_exists
        (core.iter.range.IteratorRange.next_Usize_none_spec iter (by rw [end_eq]; omega))
      subst option next
      have count_eq : iter.start.val = k.val := by omega
      simp! only [barrier.polynomial.choose_loop.body, finished, bind_tc_ok, spec_ok]
      simpa only [count_eq] using prior
  · simp

theorem choose_spec (n k : Std.Usize) (degree : n.val ≤ 12) (index : k.val ≤ n.val) :
    barrier.polynomial.choose n k ⦃ result => result.val = n.val.choose k.val ⦄ :=
  loop_spec n k degree index

theorem choose_positive (n k : Std.Usize) (degree : n.val ≤ 12) (index : k.val ≤ n.val) :
    ∃ result, barrier.polynomial.choose n k = ok result ∧
      result.val = n.val.choose k.val ∧ 0 < result.val ∧ result.val ≤ 924 := by
  obtain ⟨result, actual, exact_value⟩ := spec_imp_exists (choose_spec n k degree index)
  refine ⟨result, actual, exact_value, ?_, ?_⟩
  · rw [exact_value]; exact_mod_cast Nat.choose_pos index
  · rw [exact_value]; exact_mod_cast choose_bound n.val k.val degree

end Navier.SourceProofs.Barrier.Binomial

/-- info: 'Navier.SourceProofs.Barrier.Binomial.choose_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Binomial.choose_bound

/-- info: 'Navier.SourceProofs.Barrier.Binomial.loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Binomial.loop_spec

/-- info: 'Navier.SourceProofs.Barrier.Binomial.choose_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Binomial.choose_spec

/-- info: 'Navier.SourceProofs.Barrier.Binomial.choose_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Barrier.Binomial.choose_positive
