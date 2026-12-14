import Navier.Handoff.Search
import Navier.Handoff.Nearest
import Navier.Arithmetic.Subtract

/-! Total native nearest-even reconstruction with canonical signed cross-product receipts. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open reference.handoff.rounding

namespace Navier.SourceProofs.Handoff.Rounding

def Receipt (n d : Nat) (word : Std.U64) : Roundoff → Prop
  | .Exact => d * Word.magnitude word = n
  | .Increase value => 0 < denote value ∧ d * Word.magnitude word = n + denote value
  | .Decrease value => 0 < denote value ∧ d * Word.magnitude word + denote value = n

def Rounded (n d : Nat) (ceiling : Std.U64) (value : Std.U64 × Roundoff) : Prop :=
  value.1.val ≤ ceiling.val ∧ FiniteWord value.1 ∧ NearestEven n d value.1 ∧ Receipt n d value.1 value.2

private theorem bypass_greater {α : Type} {order : Ordering} (accepted : order ≠ .gt)
    {fallback body : Result α} {post : α → Prop} (checked : body ⦃ post ⦄) :
    (do
      let greater ← match order with | .lt => ok false | .eq => ok false | .gt => ok true
      if greater then fallback else body) ⦃ post ⦄ := by
  cases order with
  | lt => simpa only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte] using checked
  | eq => simpa only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte] using checked
  | gt => exact False.elim (accepted rfl)

theorem round_spec (numerator : reference.Register 66#usize)
    (denominator : reference.NonZeroRegister 33#usize) (ceiling : Std.U64)
    (finite : FiniteWord ceiling) (positive : 0 < denote denominator)
    (fits : denote numerator ≤ denote denominator * Word.magnitude ceiling) :
    round numerator denominator ceiling ⦃ returned => ∃ value, returned = some value ∧
      Rounded (denote numerator) (denote denominator) ceiling value ⦄ := by
  have ceiling_bound : ¬ceiling > MAX_FINITE := by
    unfold MAX_FINITE
    unfold FiniteWord at finite
    scalar_tac
  obtain ⟨zero, zero_call, zero_value⟩ := spec_imp_exists (is_zero_spec numerator)
  cases zero with
  | true =>
    have exact_zero : denote numerator = 0 := zero_value.mp rfl
    simp only [round, if_neg ceiling_bound, zero_call, bind_tc_ok, ↓reduceIte, spec_ok]
    refine ⟨(0#u64, .Exact), rfl, Nat.zero_le _, by unfold FiniteWord; decide, ?_, ?_⟩
    · apply nearest_exact _ _ _ (by unfold FiniteWord; decide) positive
      simp [exact_zero, Word.magnitude, Word.exponent, Word.fraction]
    · simp [Receipt, exact_zero, Word.magnitude, Word.exponent, Word.fraction]
  | false =>
    obtain ⟨result, limit_call, limit, limit_result, limit_value⟩ :=
      spec_imp_exists (scaled_spec denominator ceiling finite)
    subst result
    obtain ⟨order, compare_call, compared⟩ := spec_imp_exists (compare_spec numerator limit)
    change Ordered (denote numerator) (denote limit) order at compared
    rw [limit_value] at compared
    have limit_decision : order ≠ .gt := by
      intro same
      subst order
      exact Nat.not_lt_of_ge fits compared
    obtain ⟨result, floor_call, lower, floor_result, below_bound, below, above⟩ :=
      spec_imp_exists (floor_spec numerator denominator ceiling finite)
    subst result
    have lower_finite : FiniteWord lower := by unfold FiniteWord at *; omega
    obtain ⟨result, below_call, lower_value, below_result, below_value⟩ :=
      spec_imp_exists (scaled_spec denominator lower lower_finite)
    subst result
    obtain ⟨deficit, subtract_call, deficit_value⟩ := spec_imp_exists
      (subtract_exact numerator lower_value (by simpa only [below_value] using below))
    rw [below_value] at deficit_value
    obtain ⟨exact, exact_call, exact_value⟩ := spec_imp_exists (is_zero_spec deficit)
    unfold round
    simp! only [if_neg ceiling_bound, zero_call, bind_tc_ok, Bool.false_eq_true, ↓reduceIte,
      limit_call, compare_call, floor_call, below_call, clone_spec,
      subtract_call, exact_call]
    apply bypass_greater limit_decision
    cases exact with
    | true =>
      have arithmetic : denote denominator * Word.magnitude lower = denote numerator := by
        have := exact_value.mp rfl
        omega
      simp only [↓reduceIte, spec_ok]
      exact ⟨(lower, .Exact), rfl, below_bound, lower_finite,
        nearest_exact _ _ _ lower_finite positive arithmetic.symm, arithmetic⟩
    | false =>
      have deficit_positive : 0 < denote deficit := by
        by_contra empty
        have := exact_value.mpr (by omega)
        cases this
      have distinct : lower ≠ ceiling := by
        intro same
        rw [same] at deficit_value
        omega
      have strictly_below : lower.val < ceiling.val := by
        have different : lower.val ≠ ceiling.val := by intro same; apply distinct; scalar_tac
        omega
      obtain ⟨upper, advance, upper_value⟩ := spec_imp_exists
        (Std.U64.add_spec (x := lower) (y := 1#u64) (by scalar_tac))
      have adjacent : upper.val = lower.val + 1 := by scalar_tac
      have upper_bound : upper.val ≤ ceiling.val := by omega
      have upper_finite : FiniteWord upper := by unfold FiniteWord at *; omega
      have strictly_above := above upper (by omega) upper_bound
      obtain ⟨result, upper_call, upper_value, upper_result, upper_product⟩ :=
        spec_imp_exists (scaled_spec denominator upper upper_finite)
      subst result
      obtain ⟨surplus, surplus_call, surplus_value⟩ := spec_imp_exists
        (subtract_exact upper_value numerator (by simpa only [upper_product] using Nat.le_of_lt strictly_above))
      rw [upper_product] at surplus_value
      have surplus_positive : 0 < denote surplus := by omega
      obtain ⟨choice, choice_call, distances⟩ := spec_imp_exists (compare_spec deficit surplus)
      change Ordered (denote deficit) (denote surplus) choice at distances
      have lower_result (closer : denote deficit ≤ denote surplus)
          (tie : denote deficit = denote surplus → lower.val % 2 = 0) :
          Rounded (denote numerator) (denote denominator) ceiling (lower, .Decrease deficit) := by
        refine ⟨below_bound, lower_finite, ?_, deficit_positive, ?_⟩
        · apply nearest_lower _ _ lower upper lower_finite upper_finite positive adjacent below
            (Nat.le_of_lt strictly_above) (by omega)
          intro equal
          exact tie (by omega)
        · change denote denominator * Word.magnitude lower + denote deficit = denote numerator
          omega
      have upper_result (closer : denote surplus ≤ denote deficit)
          (tie : denote deficit = denote surplus → upper.val % 2 = 0) :
          Rounded (denote numerator) (denote denominator) ceiling (upper, .Increase surplus) := by
        refine ⟨upper_bound, upper_finite, ?_, surplus_positive, ?_⟩
        · apply nearest_upper _ _ lower upper lower_finite upper_finite positive adjacent below
            (Nat.le_of_lt strictly_above) (by omega)
          intro equal
          exact tie (by omega)
        · change denote denominator * Word.magnitude upper = denote numerator + denote surplus
          omega
      simp only [Bool.false_eq_true, ↓reduceIte, if_neg distinct, advance, bind_tc_ok,
        upper_call, surplus_call, choice_call]
      cases choice with
      | lt =>
        simp only [bind_tc_ok, ↓reduceIte, spec_ok]
        exact ⟨_, rfl, lower_result (Nat.le_of_lt distances) (fun equal => (Nat.ne_of_lt distances equal).elim)⟩
      | gt =>
        simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, spec_ok]
        exact ⟨_, rfl, upper_result (Nat.le_of_lt distances) (fun equal => (Nat.ne_of_gt distances equal).elim)⟩
      | eq =>
        by_cases even : lower &&& 1#u64 = 0#u64
        · simp only [lift, bind_tc_ok, even, decide_true, ↓reduceIte, spec_ok]
          exact ⟨_, rfl, lower_result (Nat.le_of_eq distances) (fun _ => (even_bit lower).mp even)⟩
        · have odd : lower.val % 2 ≠ 0 := by simpa only [even_bit] using even
          have upper_even : upper.val % 2 = 0 := by omega
          simp only [lift, bind_tc_ok, even, decide_false, Bool.false_eq_true, ↓reduceIte, spec_ok]
          exact ⟨_, rfl, upper_result (Nat.le_of_eq distances.symm) (fun _ => upper_even)⟩

end Navier.SourceProofs.Handoff.Rounding

/-- info: 'Navier.SourceProofs.Handoff.Rounding.round_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Rounding.round_spec
