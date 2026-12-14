import Navier.Handoff.WordOrder

/-! The bounded native search returns the greatest representable lower candidate. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open reference.handoff.rounding

namespace Navier.SourceProofs.Handoff.Rounding

def FloorValue (n d : Nat) (ceiling lower : Std.U64) : Prop :=
  lower.val ≤ ceiling.val ∧ d * Word.magnitude lower ≤ n ∧
    ∀ word : Std.U64, lower.val < word.val → word.val ≤ ceiling.val →
      n < d * Word.magnitude word

private def Search (n d : Nat) (ceiling lower upper : Std.U64) (remaining : Std.U8) : Prop :=
  lower.val ≤ upper.val ∧ upper.val ≤ ceiling.val ∧ d * Word.magnitude lower ≤ n ∧
    (∀ word : Std.U64, upper.val < word.val → word.val ≤ ceiling.val →
      n < d * Word.magnitude word) ∧ upper.val - lower.val < 2 ^ remaining.val

theorem floor_spec (numerator : reference.Register 66#usize)
    (denominator : reference.NonZeroRegister 33#usize) (ceiling : Std.U64)
    (finite : FiniteWord ceiling) :
    floor numerator denominator ceiling ⦃ returned => ∃ lower, returned = some lower ∧
      FloorValue (denote numerator) (denote denominator) ceiling lower ⦄ := by
  unfold floor floor_loop
  apply loop.spec_decr_nat
    (measure := fun ((_, _, remaining) : Std.U64 × Std.U64 × Std.U8) => remaining.val)
    (inv := fun ((lower, upper, remaining) : Std.U64 × Std.U64 × Std.U8) =>
      Search (denote numerator) (denote denominator) ceiling lower upper remaining)
    (post := fun returned => ∃ lower, returned = some lower ∧
      FloorValue (denote numerator) (denote denominator) ceiling lower)
    (body := fun ((lower, upper, remaining) : Std.U64 × Std.U64 × Std.U8) =>
      floor_loop.body numerator denominator lower upper remaining)
    (x := (0#u64, ceiling, 63#u8))
  · rintro ⟨lower, upper, remaining⟩ invariant
    obtain ⟨ordered, bounded, below, above, width⟩ := invariant
    dsimp only
    by_cases active : lower.val < upper.val
    · have condition : lower < upper := by scalar_tac
      have credit : remaining.val ≠ 0 := by
        intro exhausted
        rw [exhausted] at width
        norm_num at width
        omega
      have credit_flag : (remaining != 0#u8) = true := by scalar_tac
      obtain ⟨gap, subtract, gap_value, _⟩ := spec_imp_exists
        (Std.U64.sub_spec (x := upper) (y := lower) (by scalar_tac))
      have gap_count : gap.val = upper.val - lower.val := by scalar_tac
      obtain ⟨half, divide, half_value⟩ := spec_imp_exists
        (Std.U64.div_spec gap (y := 2#u64) (by decide))
      have half_count : half.val = (upper.val - lower.val) / 2 := by scalar_tac
      have half_small : half.val < upper.val - lower.val := by
        rw [half_count]
        exact Nat.div_lt_self (by omega) (by decide)
      obtain ⟨base, add_half, base_value⟩ := spec_imp_exists
        (Std.U64.add_spec (x := lower) (y := half) (by scalar_tac))
      obtain ⟨middle, add_one, middle_value⟩ := spec_imp_exists
        (Std.U64.add_spec (x := base) (y := 1#u64) (by scalar_tac))
      have middle_count : middle.val = lower.val + half.val + 1 := by scalar_tac
      have middle_range : lower.val < middle.val ∧ middle.val ≤ upper.val := by omega
      have middle_finite : FiniteWord middle := by unfold FiniteWord at *; omega
      obtain ⟨result, scaled_call, candidate, candidate_result, candidate_value⟩ :=
        spec_imp_exists (scaled_spec denominator middle middle_finite)
      subst result
      obtain ⟨order, compared_call, compared⟩ := spec_imp_exists (compare_spec candidate numerator)
      change Ordered (denote candidate) (denote numerator) order at compared
      rw [candidate_value] at compared
      obtain ⟨next, debit, next_value, _⟩ := spec_imp_exists
        (Std.U8.sub_spec (x := remaining) (y := 1#u8) (by scalar_tac))
      have next_count : next.val = remaining.val - 1 := by scalar_tac
      have reduced : next.val < remaining.val := by omega
      have power : 2 ^ remaining.val = 2 ^ next.val * 2 := by
        have count : remaining.val = next.val + 1 := by omega
        rw [count, pow_succ]
      have half_width : half.val < 2 ^ next.val := by
        rw [half_count]
        exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa only [power] using width)
      have raised (valid : denote denominator * Word.magnitude middle ≤ denote numerator) :
          Search (denote numerator) (denote denominator) ceiling middle upper next := by
        refine ⟨middle_range.2, bounded, valid, above, ?_⟩
        have gap_bound : upper.val - middle.val ≤ half.val := by omega
        exact gap_bound.trans_lt half_width
      cases order with
      | lt =>
        simp only [floor_loop.body, if_pos condition, credit_flag, ↓reduceIte,
          subtract, divide, add_half, add_one, scaled_call, bind_tc_ok, compared_call,
          debit]
        exact ⟨raised (Nat.le_of_lt compared), reduced⟩
      | eq =>
        simp only [floor_loop.body, if_pos condition, credit_flag, ↓reduceIte,
          subtract, divide, add_half, add_one, scaled_call, bind_tc_ok, compared_call,
          debit]
        exact ⟨raised (Nat.le_of_eq compared), reduced⟩
      | gt =>
        obtain ⟨last, lower_upper, last_value, _⟩ := spec_imp_exists
          (Std.U64.sub_spec (x := middle) (y := 1#u64) (by scalar_tac))
        have last_count : last.val = middle.val - 1 := by scalar_tac
        simp only [floor_loop.body, if_pos condition, credit_flag, ↓reduceIte,
          subtract, divide, add_half, add_one, scaled_call, bind_tc_ok, compared_call,
          lower_upper, debit]
        change Search (denote numerator) (denote denominator) ceiling lower last next ∧
          next.val < remaining.val
        refine ⟨⟨by omega, by omega, below, ?_, ?_⟩, reduced⟩
        · intro word later within
          have word_finite : FiniteWord word := by unfold FiniteWord at *; omega
          exact compared.trans_le (Nat.mul_le_mul_left _
            (magnitude_mono middle word middle_finite word_finite (by omega)))
        · have gap_eq : last.val - lower.val = half.val := by omega
          simpa only [gap_eq] using half_width
    · have condition : ¬lower < upper := by scalar_tac
      have same : lower = upper := by scalar_tac
      simp only [floor_loop.body, if_neg condition, if_pos same, spec_ok]
      exact ⟨lower, rfl, ordered.trans bounded, below, same ▸ above⟩
  · refine ⟨by simp, by rfl, ?_, ?_, ?_⟩
    · simp [Word.magnitude, Word.exponent, Word.fraction]
    · intro word greater within
      omega
    · change ceiling.val - 0 < 2 ^ 63
      unfold FiniteWord at finite
      omega

end Navier.SourceProofs.Handoff.Rounding

/-- info: 'Navier.SourceProofs.Handoff.Rounding.floor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Rounding.floor_spec
