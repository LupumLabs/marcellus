import Navier.Arithmetic.UpperBound

/-! Least enclosing words from the actual bounded division and square-root loops. -/

open Aeneas Aeneas.Std Result WP ControlFlow NavierArithmeticSource
open Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Inventory
open Navier.SourceProofs.Arithmetic.DecodedProduct
open Navier.SourceProofs.Arithmetic.UpperBound
open Navier.SourceProofs.Handoff.Rounding

namespace Navier.SourceProofs.Arithmetic.UpperBoundSearch

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

def LeastAt (value : Std.U64 → Nat) (number : Nat) (word : Std.U64) : Prop :=
  FiniteWord word ∧ number ≤ value word ∧
    ∀ other, FiniteWord other → other.val < word.val → value other < number

def remaining (iter : core.ops.range.Range Std.I32) : Nat := 63 - iter.start.val.toNat

structure SearchInvariant (value : Std.U64 → Nat) (number : Nat)
    (iter : core.ops.range.Range Std.I32) (lower upper : Std.U64) : Prop where
  end_eq : iter.end = 63#i32
  start_nonnegative : 0 ≤ iter.start.val
  start_bound : iter.start.val ≤ 63
  ordered : lower.val ≤ upper.val
  upper_finite : FiniteWord upper
  width : upper.val - lower.val < 2 ^ remaining iter
  enclosed : number ≤ value upper
  excluded : ∀ word, FiniteWord word → word.val < lower.val → value word < number

theorem terminal_least {value : Std.U64 → Nat} {number : Nat}
    {iter : core.ops.range.Range Std.I32} {lower upper : Std.U64}
    (invariant : SearchInvariant value number iter lower upper) (same : lower = upper) :
    LeastAt value number upper := by
  exact ⟨invariant.upper_finite, invariant.enclosed, same ▸ invariant.excluded⟩

theorem exhausted_equal {value : Std.U64 → Nat} {number : Nat}
    {iter : core.ops.range.Range Std.I32} {lower upper : Std.U64}
    (invariant : SearchInvariant value number iter lower upper)
    (exhausted : 63 ≤ iter.start.val) : lower = upper := by
  have zero : remaining iter = 0 := by
    unfold remaining
    omega
  have width := invariant.width
  rw [zero] at width
  simp only [Nat.pow_zero] at width
  have ordered := invariant.ordered
  exact UScalar.eq_of_val_eq (by omega)

theorem next_i32_none (iter : core.ops.range.Range Std.I32)
    (outside : iter.end.val ≤ iter.start.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter = ok (none, iter) := by
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepI32,
    core.iter.range.IScalarStep, core.cmp.PartialOrdI32,
    core.cmp.impls.PartialOrdI32.lt, bind_tc_ok]
  simp [show ¬iter.start.val < iter.end.val from by omega]

theorem next_i32_some (iter : core.ops.range.Range Std.I32)
    (inside : iter.start.val < iter.end.val) :
    ∃ next, core.iter.range.IteratorRange.next core.iter.range.StepI32 iter =
      ok (some iter.start, next) ∧ next.start.val = iter.start.val + 1 ∧
      next.end = iter.end := by
  have safe : iter.start.val + (1#usize).val ≤ IScalar.max .I32 := by scalar_tac
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepI32,
    core.iter.range.IScalarStep, core.cmp.PartialOrdI32,
    core.cmp.impls.PartialOrdI32.lt, bind_tc_ok]
  simp only [inside, decide_true, ↓reduceIte,
    core.clone.impls.CloneI32.clone, bind_tc_ok, core.iter.range.IScalarStep.forward_checked,
    safe, ↓reduceDIte]
  exact ⟨_, rfl, by simp, rfl⟩

theorem midpoint_spec (lower upper : Std.U64) (ordered : lower.val < upper.val) :
    ∃ gap half middle, upper - lower = ok gap ∧ gap / 2#u64 = ok half ∧
      lower + half = ok middle ∧ half.val = (upper.val - lower.val) / 2 ∧
      middle.val = lower.val + half.val ∧ lower.val ≤ middle.val ∧ middle.val < upper.val := by
  obtain ⟨gap, subtracted, gap_value, _⟩ := spec_imp_exists
    (Std.U64.sub_spec (x := upper) (y := lower) (by scalar_tac))
  have gap_count : gap.val = upper.val - lower.val := by scalar_tac
  obtain ⟨half, divided, half_value⟩ := spec_imp_exists
    (Std.U64.div_spec gap (y := 2#u64) (by decide))
  have half_count : half.val = (upper.val - lower.val) / 2 := by scalar_tac
  have half_small : half.val < upper.val - lower.val := by
    rw [half_count]
    exact Nat.div_lt_self (by omega) (by decide)
  obtain ⟨middle, added, middle_value⟩ := spec_imp_exists
    (Std.U64.add_spec (x := lower) (y := half) (by scalar_tac))
  have middle_count : middle.val = lower.val + half.val := by scalar_tac
  exact ⟨gap, half, middle, subtracted, divided, added, half_count, middle_count,
    by omega, by omega⟩

theorem successor_rank {value : Std.U64 → Nat} {number : Nat}
    {iter next : core.ops.range.Range Std.I32} {lower upper : Std.U64}
    (invariant : SearchInvariant value number iter lower upper)
    (active : iter.start.val < 63) (advanced : next.start.val = iter.start.val + 1) :
    remaining iter = remaining next + 1 ∧ remaining next < remaining iter := by
  have nonnegative := invariant.start_nonnegative
  unfold remaining
  omega

theorem half_width {value : Std.U64 → Nat} {number : Nat}
    {iter next : core.ops.range.Range Std.I32} {lower upper : Std.U64}
    (invariant : SearchInvariant value number iter lower upper)
    (rank : remaining iter = remaining next + 1) :
    (upper.val - lower.val) / 2 < 2 ^ remaining next := by
  have power : 2 ^ remaining iter = 2 ^ remaining next * 2 := by rw [rank, pow_succ]
  exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa only [power] using invariant.width)

theorem raised_invariant {value : Std.U64 → Nat} {number : Nat}
    {iter next : core.ops.range.Range Std.I32} {lower upper middle successor : Std.U64}
    (invariant : SearchInvariant value number iter lower upper)
    (monotone : ∀ a b, FiniteWord a → FiniteWord b → a.val ≤ b.val → value a ≤ value b)
    (active : iter.start.val < 63) (advanced : next.start.val = iter.start.val + 1)
    (end_same : next.end = iter.end)
    (midpoint : middle.val = lower.val + (upper.val - lower.val) / 2)
    (middle_below : middle.val < upper.val) (succeeded : successor.val = middle.val + 1)
    (rejected : value middle < number) :
    SearchInvariant value number next successor upper := by
  obtain ⟨rank, _⟩ := successor_rank invariant active advanced
  have bounded := invariant.upper_finite
  have middle_finite : FiniteWord middle := by unfold FiniteWord at *; omega
  refine ⟨end_same.trans invariant.end_eq, ?_, ?_, by omega, bounded, ?_,
    invariant.enclosed, ?_⟩
  · have nonnegative := invariant.start_nonnegative
    omega
  · omega
  · have half := half_width invariant rank
    have width : upper.val - successor.val ≤ (upper.val - lower.val) / 2 := by omega
    exact width.trans_lt half
  · intro word finite below
    exact (monotone word middle finite middle_finite (by omega)).trans_lt rejected

theorem lowered_invariant {value : Std.U64 → Nat} {number : Nat}
    {iter next : core.ops.range.Range Std.I32} {lower upper middle : Std.U64}
    (invariant : SearchInvariant value number iter lower upper)
    (active : iter.start.val < 63) (advanced : next.start.val = iter.start.val + 1)
    (end_same : next.end = iter.end)
    (midpoint : middle.val = lower.val + (upper.val - lower.val) / 2)
    (middle_below : middle.val < upper.val) (accepted : number ≤ value middle) :
    SearchInvariant value number next lower middle := by
  obtain ⟨rank, _⟩ := successor_rank invariant active advanced
  have bounded := invariant.upper_finite
  refine ⟨end_same.trans invariant.end_eq, ?_, ?_, by omega, ?_, ?_,
    accepted, invariant.excluded⟩
  · have nonnegative := invariant.start_nonnegative
    omega
  · omega
  · unfold FiniteWord at *
    omega
  · have width : middle.val - lower.val = (upper.val - lower.val) / 2 := by omega
    rw [width]
    exact half_width invariant rank

def quotientValue (denominator : binary64.Nonnegative) (word : Std.U64) : Nat :=
  Word.magnitude word * scaledMagnitude denominator

def squareValue (word : Std.U64) : Nat := Word.magnitude word * Word.magnitude word

theorem quotient_monotone (denominator : binary64.Nonnegative) (a b : Std.U64)
    (finite_a : FiniteWord a) (finite_b : FiniteWord b) (ordered : a.val ≤ b.val) :
    quotientValue denominator a ≤ quotientValue denominator b :=
  Nat.mul_le_mul_right _ (magnitude_mono a b finite_a finite_b ordered)

theorem square_monotone (a b : Std.U64)
    (finite_a : FiniteWord a) (finite_b : FiniteWord b) (ordered : a.val ≤ b.val) :
    squareValue a ≤ squareValue b := by
  have magnitude := magnitude_mono a b finite_a finite_b ordered
  exact Nat.mul_le_mul magnitude magnitude

def SearchPost (value : Std.U64 → Nat) (number : Nat)
    (returned : core.result.Result reference.observation.upper.UpperBound
      reference.observation.upper.BoundError) : Prop :=
  ∃ bound, returned = .Ok bound ∧ LeastAt value number bound.bits

def SearchStep (value : Std.U64 → Nat) (number : Nat)
    (before : core.ops.range.Range Std.I32)
    (step : ControlFlow ((core.ops.range.Range Std.I32) × Std.U64 × Std.U64)
      (core.result.Result reference.observation.upper.UpperBound
        reference.observation.upper.BoundError)) : Prop :=
  match step with
  | .done returned => SearchPost value number returned
  | .cont state =>
      (match state with | (next, lower, upper) => SearchInvariant value number next lower upper) ∧
      (match state with | (next, _, _) => remaining next) < remaining before

theorem divide_body_spec (denominator : binary64.Nonnegative)
    (valid_denominator : MagnitudeValid denominator) (numerator : reference.Register 66#usize)
    (iter : core.ops.range.Range Std.I32) (lower upper : Std.U64)
    (invariant : SearchInvariant (quotientValue denominator) (denote numerator) iter lower upper) :
    reference.observation.upper.UpperBound.divide_loop.body denominator numerator iter lower upper
      ⦃ SearchStep (quotientValue denominator) (denote numerator) iter ⦄ := by
  by_cases active : iter.start.val < 63
  · have inside : iter.start.val < iter.end.val := by rw [invariant.end_eq]; simpa using active
    obtain ⟨next, next_call, advanced, end_same⟩ := next_i32_some iter inside
    by_cases same : lower = upper
    · simp only [reference.observation.upper.UpperBound.divide_loop.body, next_call,
        bind_tc_ok, if_pos same]
      exact ⟨⟨upper⟩, rfl, terminal_least invariant same⟩
    · have ordered : lower.val < upper.val := by
        have ordered := invariant.ordered
        have unequal : lower.val ≠ upper.val := fun equal => same (UScalar.eq_of_val_eq equal)
        omega
      obtain ⟨gap, half, middle, subtracted, divided, added, half_count, middle_count,
        _, middle_below⟩ := midpoint_spec lower upper ordered
      have midpoint : middle.val = lower.val + (upper.val - lower.val) / 2 := by omega
      have finite : FiniteWord middle := by
        have bounded := invariant.upper_finite
        unfold FiniteWord at *
        omega
      obtain ⟨decoded, decoded_call, decoded_valid, decoded_value⟩ := magnitude_spec ⟨middle⟩ finite
      obtain ⟨candidate, product_call, product_value⟩ := spec_imp_exists
        (product_spec decoded denominator decoded_valid valid_denominator)
      obtain ⟨order, compare_call, compared⟩ := spec_imp_exists (compare_spec candidate numerator)
      change Ordered (denote candidate) (denote numerator) order at compared
      rw [product_value, decoded_value] at compared
      have source : reference.observation.upper.UpperBound.divide_loop.body
          denominator numerator iter lower upper =
          (do
            let flag ← match order with | .lt => ok true | .eq => ok false | .gt => ok false
            if flag then do
              let successor ← middle + 1#u64
              ok (cont (next, successor, upper))
            else ok (cont (next, lower, middle))) := by
        simp only [reference.observation.upper.UpperBound.divide_loop.body, next_call,
          bind_tc_ok, if_neg same, subtracted, divided, added, decoded_call,
          core.result.Result.Insts.CoreOpsTry.branch, product_call, compare_call]
        rfl
      have rank := (successor_rank invariant active advanced).2
      cases order with
      | lt =>
        obtain ⟨successor, successor_call, successor_value⟩ := spec_imp_exists
          (Std.U64.add_spec (x := middle) (y := 1#u64) (by scalar_tac))
        have succeeded : successor.val = middle.val + 1 := by scalar_tac
        simp only [source, bind_tc_ok, ↓reduceIte, successor_call, spec_ok]
        exact ⟨raised_invariant invariant (quotient_monotone denominator) active advanced
          end_same midpoint middle_below succeeded compared, rank⟩
      | eq =>
        simp only [source, bind_tc_ok]
        exact ⟨lowered_invariant invariant active advanced end_same midpoint middle_below
          (Nat.le_of_eq compared.symm), rank⟩
      | gt =>
        simp only [source, bind_tc_ok]
        exact ⟨lowered_invariant invariant active advanced end_same midpoint middle_below
          (Nat.le_of_lt compared), rank⟩
  · have exhausted : 63 ≤ iter.start.val := by omega
    have outside : iter.end.val ≤ iter.start.val := by rw [invariant.end_eq]; simpa using exhausted
    simp only [reference.observation.upper.UpperBound.divide_loop.body,
      next_i32_none iter outside, bind_tc_ok]
    exact ⟨⟨upper⟩, rfl, terminal_least invariant (exhausted_equal invariant exhausted)⟩

theorem sqrt_body_spec (numerator : reference.Register 66#usize)
    (iter : core.ops.range.Range Std.I32) (lower upper : Std.U64)
    (invariant : SearchInvariant squareValue (denote numerator) iter lower upper) :
    reference.observation.upper.UpperBound.sqrt_loop.body numerator iter lower upper
      ⦃ SearchStep squareValue (denote numerator) iter ⦄ := by
  by_cases active : iter.start.val < 63
  · have inside : iter.start.val < iter.end.val := by rw [invariant.end_eq]; simpa using active
    obtain ⟨next, next_call, advanced, end_same⟩ := next_i32_some iter inside
    by_cases same : lower = upper
    · simp only [reference.observation.upper.UpperBound.sqrt_loop.body, next_call,
        bind_tc_ok, if_pos same]
      exact ⟨⟨upper⟩, rfl, terminal_least invariant same⟩
    · have ordered : lower.val < upper.val := by
        have ordered := invariant.ordered
        have unequal : lower.val ≠ upper.val := fun equal => same (UScalar.eq_of_val_eq equal)
        omega
      obtain ⟨gap, half, middle, subtracted, divided, added, half_count, middle_count,
        _, middle_below⟩ := midpoint_spec lower upper ordered
      have midpoint : middle.val = lower.val + (upper.val - lower.val) / 2 := by omega
      have finite : FiniteWord middle := by
        have bounded := invariant.upper_finite
        unfold FiniteWord at *
        omega
      obtain ⟨decoded, decoded_call, decoded_valid, decoded_value⟩ := magnitude_spec ⟨middle⟩ finite
      obtain ⟨candidate, product_call, product_value⟩ := spec_imp_exists
        (product_spec decoded decoded decoded_valid decoded_valid)
      obtain ⟨order, compare_call, compared⟩ := spec_imp_exists (compare_spec candidate numerator)
      change Ordered (denote candidate) (denote numerator) order at compared
      rw [product_value, decoded_value] at compared
      have source : reference.observation.upper.UpperBound.sqrt_loop.body numerator iter lower upper =
          (do
            let flag ← match order with | .lt => ok true | .eq => ok false | .gt => ok false
            if flag then do
              let successor ← middle + 1#u64
              ok (cont (next, successor, upper))
            else ok (cont (next, lower, middle))) := by
        simp only [reference.observation.upper.UpperBound.sqrt_loop.body, next_call,
          bind_tc_ok, if_neg same, subtracted, divided, added, decoded_call,
          core.result.Result.Insts.CoreOpsTry.branch, product_call, compare_call]
        rfl
      have rank := (successor_rank invariant active advanced).2
      cases order with
      | lt =>
        obtain ⟨successor, successor_call, successor_value⟩ := spec_imp_exists
          (Std.U64.add_spec (x := middle) (y := 1#u64) (by scalar_tac))
        have succeeded : successor.val = middle.val + 1 := by scalar_tac
        simp only [source, bind_tc_ok, ↓reduceIte, successor_call, spec_ok]
        exact ⟨raised_invariant invariant square_monotone active advanced end_same
          midpoint middle_below succeeded compared, rank⟩
      | eq =>
        simp only [source, bind_tc_ok]
        exact ⟨lowered_invariant invariant active advanced end_same midpoint middle_below
          (Nat.le_of_eq compared.symm), rank⟩
      | gt =>
        simp only [source, bind_tc_ok]
        exact ⟨lowered_invariant invariant active advanced end_same midpoint middle_below
          (Nat.le_of_lt compared), rank⟩
  · have exhausted : 63 ≤ iter.start.val := by omega
    have outside : iter.end.val ≤ iter.start.val := by rw [invariant.end_eq]; simpa using exhausted
    simp only [reference.observation.upper.UpperBound.sqrt_loop.body,
      next_i32_none iter outside, bind_tc_ok]
    exact ⟨⟨upper⟩, rfl, terminal_least invariant (exhausted_equal invariant exhausted)⟩

theorem divide_loop_spec (denominator : binary64.Nonnegative)
    (valid_denominator : MagnitudeValid denominator) (numerator : reference.Register 66#usize)
    (iter : core.ops.range.Range Std.I32) (lower upper : Std.U64)
    (invariant : SearchInvariant (quotientValue denominator) (denote numerator) iter lower upper) :
    reference.observation.upper.UpperBound.divide_loop iter denominator numerator lower upper
      ⦃ SearchPost (quotientValue denominator) (denote numerator) ⦄ := by
  unfold reference.observation.upper.UpperBound.divide_loop
  apply loop.spec_decr_nat
    (measure := fun ((iter, _, _) : (core.ops.range.Range Std.I32) × Std.U64 × Std.U64) => remaining iter)
    (inv := fun ((iter, lower, upper) : (core.ops.range.Range Std.I32) × Std.U64 × Std.U64) =>
      SearchInvariant (quotientValue denominator) (denote numerator) iter lower upper)
    (post := SearchPost (quotientValue denominator) (denote numerator))
  · rintro ⟨iter, lower, upper⟩ invariant
    apply spec_mono (divide_body_spec denominator valid_denominator numerator iter lower upper invariant)
    intro step post
    cases step with
    | done returned => exact post
    | cont state => rcases state with ⟨next, lower, upper⟩; exact post
  · exact invariant

theorem sqrt_loop_spec (numerator : reference.Register 66#usize)
    (iter : core.ops.range.Range Std.I32) (lower upper : Std.U64)
    (invariant : SearchInvariant squareValue (denote numerator) iter lower upper) :
    reference.observation.upper.UpperBound.sqrt_loop iter numerator lower upper
      ⦃ SearchPost squareValue (denote numerator) ⦄ := by
  unfold reference.observation.upper.UpperBound.sqrt_loop
  apply loop.spec_decr_nat
    (measure := fun ((iter, _, _) : (core.ops.range.Range Std.I32) × Std.U64 × Std.U64) => remaining iter)
    (inv := fun ((iter, lower, upper) : (core.ops.range.Range Std.I32) × Std.U64 × Std.U64) =>
      SearchInvariant squareValue (denote numerator) iter lower upper)
    (post := SearchPost squareValue (denote numerator))
  · rintro ⟨iter, lower, upper⟩ invariant
    apply spec_mono (sqrt_body_spec numerator iter lower upper invariant)
    intro step post
    cases step with
    | done returned => exact post
    | cont state => rcases state with ⟨next, lower, upper⟩; exact post
  · exact invariant

theorem maximum_finite : FiniteWord reference.observation.upper.MAX_FINITE_BITS := by
  norm_num [FiniteWord, reference.observation.upper.MAX_FINITE_BITS]

theorem initial_invariant (value : Std.U64 → Nat) (number : Nat)
    (enclosed : number ≤ value reference.observation.upper.MAX_FINITE_BITS) :
    SearchInvariant value number { start := 0#i32, «end» := 63#i32 }
      0#u64 reference.observation.upper.MAX_FINITE_BITS := by
  refine ⟨rfl, by decide, by decide, by decide, maximum_finite, ?_, enclosed, ?_⟩
  · norm_num [remaining, reference.observation.upper.MAX_FINITE_BITS]
  · intro word _ below
    have zero : (0#u64).val = 0 := rfl
    omega

def DivideContract (self denominator : reference.observation.upper.UpperBound)
    (returned : core.result.Result reference.observation.upper.UpperBound
      reference.observation.upper.BoundError) : Prop :=
  match returned with
  | .Ok bound => denominator.bits ≠ 0#u64 ∧
      LeastAt (fun word => Word.magnitude word * Word.magnitude denominator.bits)
        (productUnits self.bits) bound.bits
  | .Err error =>
      (error = .ZeroDenominator ∧ denominator.bits = 0#u64) ∨
      (error = .Overflow ∧ denominator.bits ≠ 0#u64 ∧
        Word.magnitude reference.observation.upper.MAX_FINITE_BITS *
          Word.magnitude denominator.bits < productUnits self.bits)

theorem divide_spec (self denominator : reference.observation.upper.UpperBound)
    (valid_self : FiniteWord self.bits) (valid_denominator : FiniteWord denominator.bits) :
    reference.observation.upper.UpperBound.divide self denominator
      ⦃ DivideContract self denominator ⦄ := by
  by_cases zero : denominator.bits = 0#u64
  · simp only [reference.observation.upper.UpperBound.divide, if_pos zero, spec_ok]
    exact Or.inl ⟨rfl, zero⟩
  · obtain ⟨decoded_denominator, denominator_call, denominator_valid, denominator_value⟩ :=
      magnitude_spec denominator valid_denominator
    obtain ⟨decoded_self, self_call, self_valid, self_value⟩ := magnitude_spec self valid_self
    obtain ⟨numerator, numerator_call, numerator_value⟩ := spec_imp_exists
      (product_spec decoded_self one self_valid one_valid)
    have number : denote numerator = productUnits self.bits := by
      rw [numerator_value, self_value, one_magnitude]
      rfl
    obtain ⟨decoded_maximum, maximum_call, maximum_valid, maximum_value⟩ :=
      magnitude_spec ⟨reference.observation.upper.MAX_FINITE_BITS⟩ maximum_finite
    obtain ⟨candidate, product_call, product_value⟩ := spec_imp_exists
      (product_spec decoded_maximum decoded_denominator maximum_valid denominator_valid)
    obtain ⟨order, compare_call, compared⟩ := spec_imp_exists (compare_spec candidate numerator)
    change Ordered (denote candidate) (denote numerator) order at compared
    rw [product_value, maximum_value] at compared
    have source : reference.observation.upper.UpperBound.divide self denominator =
        (do
          let flag ← match order with | .lt => ok true | .eq => ok false | .gt => ok false
          if flag then ok (.Err .Overflow)
          else (reference.observation.upper.UpperBound.divide_loop
            { start := 0#i32, «end» := 63#i32 } decoded_denominator numerator 0#u64
            reference.observation.upper.MAX_FINITE_BITS)) := by
      simp only [reference.observation.upper.UpperBound.divide, if_neg zero,
        denominator_call, self_call, maximum_call, one_call, numerator_call,
        core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, product_call, compare_call]
      rfl
    have successful (feasible : denote numerator ≤ quotientValue decoded_denominator
        reference.observation.upper.MAX_FINITE_BITS) :
        reference.observation.upper.UpperBound.divide_loop
          { start := 0#i32, «end» := 63#i32 } decoded_denominator numerator 0#u64
          reference.observation.upper.MAX_FINITE_BITS ⦃ DivideContract self denominator ⦄ := by
      apply spec_mono (divide_loop_spec decoded_denominator denominator_valid numerator
        { start := 0#i32, «end» := 63#i32 } 0#u64 reference.observation.upper.MAX_FINITE_BITS
        (initial_invariant _ _ feasible))
      rintro returned ⟨bound, same, least⟩
      subst returned
      refine ⟨zero, ?_⟩
      change LeastAt (fun word => Word.magnitude word * scaledMagnitude decoded_denominator)
        (denote numerator) bound.bits at least
      simpa only [denominator_value, number] using least
    cases order with
    | lt =>
      change Word.magnitude reference.observation.upper.MAX_FINITE_BITS *
        scaledMagnitude decoded_denominator < denote numerator at compared
      simp only [source, bind_tc_ok, ↓reduceIte, spec_ok]
      exact Or.inr ⟨rfl, zero, by simpa only [denominator_value, number] using compared⟩
    | eq =>
      simp only [source, bind_tc_ok]
      exact successful (Nat.le_of_eq compared.symm)
    | gt =>
      simp only [source, bind_tc_ok]
      exact successful (Nat.le_of_lt compared)

theorem maximum_ge_one : 2 ^ 1074 ≤ Word.magnitude reference.observation.upper.MAX_FINITE_BITS := by
  norm_num [Word.magnitude, Word.exponent, Word.fraction, reference.observation.upper.MAX_FINITE_BITS]

theorem square_feasible (word : Std.U64) (finite : FiniteWord word) :
    productUnits word ≤ squareValue reference.observation.upper.MAX_FINITE_BITS := by
  have bounded : word.val ≤ reference.observation.upper.MAX_FINITE_BITS.val := by
    rw [reference.observation.upper.MAX_FINITE_BITS]
    unfold FiniteWord at finite
    scalar_tac
  have magnitude := magnitude_mono word reference.observation.upper.MAX_FINITE_BITS
    finite maximum_finite bounded
  exact Nat.mul_le_mul magnitude maximum_ge_one

theorem sqrt_spec (self : reference.observation.upper.UpperBound) (valid_self : FiniteWord self.bits) :
    reference.observation.upper.UpperBound.sqrt self
      ⦃ SearchPost squareValue (productUnits self.bits) ⦄ := by
  obtain ⟨decoded_self, self_call, self_valid, self_value⟩ := magnitude_spec self valid_self
  obtain ⟨numerator, numerator_call, numerator_value⟩ := spec_imp_exists
    (product_spec decoded_self one self_valid one_valid)
  have number : denote numerator = productUnits self.bits := by
    rw [numerator_value, self_value, one_magnitude]
    rfl
  obtain ⟨decoded_maximum, maximum_call, maximum_valid, maximum_value⟩ :=
    magnitude_spec ⟨reference.observation.upper.MAX_FINITE_BITS⟩ maximum_finite
  obtain ⟨candidate, product_call, product_value⟩ := spec_imp_exists
    (product_spec decoded_maximum decoded_maximum maximum_valid maximum_valid)
  obtain ⟨order, compare_call, compared⟩ := spec_imp_exists (compare_spec candidate numerator)
  change Ordered (denote candidate) (denote numerator) order at compared
  rw [product_value, maximum_value] at compared
  have feasible : denote numerator ≤ squareValue reference.observation.upper.MAX_FINITE_BITS := by
    rw [number]
    exact square_feasible self.bits valid_self
  have source : reference.observation.upper.UpperBound.sqrt self =
      (do
        let flag ← match order with | .lt => ok true | .eq => ok false | .gt => ok false
        if flag then ok (.Err .Overflow)
        else (reference.observation.upper.UpperBound.sqrt_loop
          { start := 0#i32, «end» := 63#i32 } numerator 0#u64
          reference.observation.upper.MAX_FINITE_BITS)) := by
    simp only [reference.observation.upper.UpperBound.sqrt, self_call, maximum_call,
      one_call, numerator_call, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      product_call, compare_call]
    rfl
  have successful := sqrt_loop_spec numerator { start := 0#i32, «end» := 63#i32 }
    0#u64 reference.observation.upper.MAX_FINITE_BITS (initial_invariant _ _ feasible)
  rw [number] at successful
  cases order with
  | lt => exact False.elim (Nat.not_lt_of_ge feasible compared)
  | eq => simpa [source] using successful
  | gt => simpa [source] using successful

theorem least_unique {value : Std.U64 → Nat} {number : Nat} {a b : Std.U64}
    (least_a : LeastAt value number a) (least_b : LeastAt value number b) : a = b := by
  have equal : a.val = b.val := by
    rcases lt_trichotomy a.val b.val with before | same | after
    · exact False.elim (Nat.not_lt_of_ge least_a.2.1 (least_b.2.2 a least_a.1 before))
    · exact same
    · exact False.elim (Nat.not_lt_of_ge least_b.2.1 (least_a.2.2 b least_b.1 after))
  exact UScalar.eq_of_val_eq equal

theorem least_from_predecessor (value : Std.U64 → Nat) (number : Nat) (word predecessor : Std.U64)
    (monotone : ∀ a b, FiniteWord a → FiniteWord b → a.val ≤ b.val → value a ≤ value b)
    (finite : FiniteWord word) (finite_predecessor : FiniteWord predecessor)
    (adjacent : predecessor.val + 1 = word.val) (enclosed : number ≤ value word)
    (below : value predecessor < number) : LeastAt value number word := by
  refine ⟨finite, enclosed, ?_⟩
  intro other other_finite earlier
  exact (monotone other predecessor other_finite finite_predecessor (by omega)).trans_lt below

theorem divide_zero (self : reference.observation.upper.UpperBound) :
    reference.observation.upper.UpperBound.divide self ⟨0#u64⟩ = ok (.Err .ZeroDenominator) := by
  simp only [reference.observation.upper.UpperBound.divide, ↓reduceIte]

theorem divide_from_least (self denominator : reference.observation.upper.UpperBound) (word : Std.U64)
    (valid_self : FiniteWord self.bits) (valid_denominator : FiniteWord denominator.bits)
    (nonzero : denominator.bits ≠ 0#u64)
    (least : LeastAt (fun candidate => Word.magnitude candidate * Word.magnitude denominator.bits)
      (productUnits self.bits) word) :
    reference.observation.upper.UpperBound.divide self denominator = ok (.Ok ⟨word⟩) := by
  obtain ⟨returned, called, contract⟩ := spec_imp_exists
    (divide_spec self denominator valid_self valid_denominator)
  cases returned with
  | Ok bound =>
    have same := least_unique contract.2 least
    cases bound
    simp only at same
    subst same
    exact called
  | Err error =>
    rcases contract with ⟨_, zero⟩ | ⟨_, _, overflow⟩
    · exact False.elim (nonzero zero)
    · have bounded : word.val ≤ reference.observation.upper.MAX_FINITE_BITS.val := by
        rw [reference.observation.upper.MAX_FINITE_BITS]
        have finite := least.1
        unfold FiniteWord at finite
        scalar_tac
      have maximum := Nat.mul_le_mul_right (Word.magnitude denominator.bits)
        (magnitude_mono word reference.observation.upper.MAX_FINITE_BITS least.1 maximum_finite bounded)
      exact False.elim (Nat.not_lt_of_ge (least.2.1.trans maximum) overflow)

theorem sqrt_from_least (self : reference.observation.upper.UpperBound) (word : Std.U64)
    (valid_self : FiniteWord self.bits) (least : LeastAt squareValue (productUnits self.bits) word) :
    reference.observation.upper.UpperBound.sqrt self = ok (.Ok ⟨word⟩) := by
  obtain ⟨returned, called, bound, same, returned_least⟩ := spec_imp_exists (sqrt_spec self valid_self)
  subst returned
  have same_word := least_unique returned_least least
  cases bound
  simp only at same_word
  subst same_word
  exact called

theorem divide_overflow_iff (self denominator : reference.observation.upper.UpperBound)
    (valid_self : FiniteWord self.bits) (valid_denominator : FiniteWord denominator.bits)
    (nonzero : denominator.bits ≠ 0#u64) :
    reference.observation.upper.UpperBound.divide self denominator = ok (.Err .Overflow) ↔
      Word.magnitude reference.observation.upper.MAX_FINITE_BITS * Word.magnitude denominator.bits <
        productUnits self.bits := by
  obtain ⟨returned, called, contract⟩ := spec_imp_exists
    (divide_spec self denominator valid_self valid_denominator)
  rw [called]
  cases returned with
  | Ok bound =>
    have bounded : bound.bits.val ≤ reference.observation.upper.MAX_FINITE_BITS.val := by
      rw [reference.observation.upper.MAX_FINITE_BITS]
      have finite := contract.2.1
      unfold FiniteWord at finite
      scalar_tac
    have maximum := Nat.mul_le_mul_right (Word.magnitude denominator.bits)
      (magnitude_mono bound.bits reference.observation.upper.MAX_FINITE_BITS
        contract.2.1 maximum_finite bounded)
    have feasible := contract.2.2.1.trans maximum
    constructor
    · intro impossible
      cases impossible
    · intro overflow
      exact False.elim (Nat.not_lt_of_ge feasible overflow)
  | Err error =>
    rcases contract with ⟨_, zero⟩ | ⟨same, _, overflow⟩
    · exact False.elim (nonzero zero)
    · subst error
      exact ⟨fun _ => overflow, fun _ => rfl⟩

end Navier.SourceProofs.Arithmetic.UpperBoundSearch

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundSearch.divide_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundSearch.divide_spec

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundSearch.sqrt_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundSearch.sqrt_spec

/-- info: 'Navier.SourceProofs.Arithmetic.UpperBoundSearch.divide_overflow_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.UpperBoundSearch.divide_overflow_iff
