import Navier.FreeSurfaceResponseResidualSource.FunsParts.Arithmetic
import Navier.Arithmetic.Square

/-! Exact successful returns of the actual bounded residual register product.
The source performs a full 320-limb schoolbook product before checking every
discarded limb. Capacity refusal is allowed; no caller-supplied fit premise is
used. Shared inputs, the carried digit and the untouched high suffix remain
explicit throughout the source-loop invariants. -/

open Aeneas Aeneas.Std Result WP
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Arithmetic.Square Navier.SourceProofs.Accumulation

namespace Navier.FreeSurfaceResponseResidualSource.RegisterProduct

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

open NavierFreeSurfaceResponseResidualSource
open free_surface.response.residual.arithmetic

def CopyMeaning {N O : Std.Usize} (source : reference.Register N)
    (result : core.result.Result (reference.Register O) Capacity) : Prop :=
  match result with
  | .Err _ => True
  | .Ok output => denote output = denote source ∧ ZeroSuffix source.limbs O.val ∧
      ZeroSuffix output.limbs N.val

/-- The source copy loop checks each high source digit before discarding it. -/
theorem widen_loop_spec {N O : Std.Usize} (source : reference.Register N)
    (initial : Array Std.U64 O) (start : Std.Usize) (bound : start.val ≤ N.val)
    (initial_exact : value initial.val O.val = value source.limbs.val start.val)
    (zero : ZeroSuffix initial start.val)
    (discarded : ∀ position : Fin N.val, O.val ≤ position.val → position.val < start.val →
      arrayLimb source.limbs position = 0#u64) :
    widen_loop source initial start ⦃ result => CopyMeaning source result ⦄ := by
  unfold widen_loop
  apply loop.spec_decr_nat
    (measure := fun (_, index) => N.val-index.val)
    (inv := fun (words, index) => index.val ≤ N.val ∧
      value words.val O.val = value source.limbs.val index.val ∧ ZeroSuffix words index.val ∧
      ∀ position : Fin N.val, O.val ≤ position.val → position.val < index.val →
        arrayLimb source.limbs position = 0#u64)
    (post := fun result => CopyMeaning source result)
    (body := fun (words, index) => widen_loop.body source words index)
    (x := (initial, start))
  · rintro ⟨words, index⟩ ⟨within, arithmetic, high_zero, previous⟩
    dsimp only
    by_cases active : index.val < N.val
    · have active' : index < N := by scalar_tac
      have read := array_limb_read source.limbs index active
      by_cases copied : index.val < O.val
      · have copied' : index < O := by scalar_tac
        obtain ⟨updated, update_eq, same⟩ := spec_imp_exists
          (Array.update_spec words index (arrayLimb source.limbs ⟨index.val, active⟩)
            (by scalar_tac))
        subst updated
        obtain ⟨next, advance_eq, advance_value⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have next_count : next.val = index.val+1 := by scalar_tac
        simp only [widen_loop.body, if_pos active', if_pos copied',
          reference.Register.impl.limbs, bind_tc_ok, read, update_eq, advance_eq, spec_ok]
        refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega⟩
        · have update := array_set_value words index
            (arrayLimb source.limbs ⟨index.val, active⟩) copied
          have fresh := high_zero ⟨index.val, copied⟩ (Nat.le_refl _)
          rw [fresh] at update
          simp only [show (0#u64 : Std.U64).val = 0 from rfl, Nat.zero_mul,
            Nat.add_zero] at update
          rw [next_count, array_value_succ source.limbs ⟨index.val, active⟩, ← arithmetic]
          exact update
        · simpa only [next_count] using zero_suffix_set_next words index
            (arrayLimb source.limbs ⟨index.val, active⟩) high_zero
        · intro position outside before
          exact previous position outside (by omega)
      · have outside : ¬index < O := by scalar_tac
        by_cases digit_zero : arrayLimb source.limbs ⟨index.val, active⟩ = 0#u64
        · obtain ⟨next, advance_eq, advance_value⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
          have next_count : next.val = index.val+1 := by scalar_tac
          simp only [widen_loop.body, if_pos active', if_neg outside,
            reference.Register.impl.limbs, bind_tc_ok, read, digit_zero,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, advance_eq, spec_ok]
          refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega⟩
          · rw [next_count, array_value_succ source.limbs ⟨index.val, active⟩, digit_zero]
            simpa using arithmetic
          · intro position after
            exact high_zero position (by omega)
          · intro position out before
            by_cases earlier : position.val < index.val
            · exact previous position out earlier
            · have equal : position = ⟨index.val, active⟩ := by
                apply Fin.ext
                change position.val = index.val
                omega
              simpa only [equal] using digit_zero
        · have nonzero : (arrayLimb source.limbs ⟨index.val, active⟩ != 0#u64) = true :=
            by simp [digit_zero]
          simp only [widen_loop.body, if_pos active', if_neg outside,
            reference.Register.impl.limbs, bind_tc_ok, read, nonzero, ↓reduceIte,
            spec_ok, CopyMeaning]
    · have inactive : ¬index < N := by scalar_tac
      have last : index.val = N.val := by omega
      simp only [widen_loop.body, if_neg inactive, reference.Register.from_limbs,
        bind_tc_ok, spec_ok, CopyMeaning]
      refine ⟨?_, ?_, ?_⟩
      · simpa only [denote, last] using arithmetic
      · intro position after
        exact previous position after (by omega)
      · simpa only [last] using high_zero
  · exact ⟨bound, initial_exact, zero, discarded⟩

theorem widen_spec {N : Std.Usize} (O : Std.Usize) (source : reference.Register N) :
    widen O source ⦃ result => CopyMeaning source result ⦄ := by
  unfold widen
  apply widen_loop_spec source (Array.repeat O 0#u64) 0#usize (by scalar_tac)
  · simpa only [show (0#usize : Std.Usize).val = 0 from rfl, value_zero] using
      Navier.SourceProofs.Tolerance.value_repeat_zero (N := O) O.val (Nat.le_refl _)
  · exact zero_suffix_repeat
  · intro position _ before
    have impossible : ¬position.val < (0#usize : Std.Usize).val := by scalar_tac
    exact False.elim (impossible before)

theorem widen_successful {N : Std.Usize} (O : Std.Usize) (source : reference.Register N)
    (output : reference.Register O) (actual : widen O source = ok (.Ok output)) :
    denote output = denote source ∧ ZeroSuffix source.limbs O.val ∧
      ZeroSuffix output.limbs N.val := by
  have specification := widen_spec O source
  simpa only [actual, spec_ok, CopyMeaning] using specification

/-- The narrowing body is the actual source copy body at the full intermediate width. -/
theorem narrow_loop_spec {O : Std.Usize} (wide : Array Std.U64 320#usize) :
    multiply_loop3 wide (Array.repeat O 0#u64) 0#usize ⦃ result =>
      CopyMeaning (⟨wide⟩ : reference.Register 320#usize) result ⦄ := by
  have same : multiply_loop3 wide (Array.repeat O 0#u64) 0#usize =
      widen O (⟨wide⟩ : reference.Register 320#usize) := rfl
  rw [same]
  exact widen_spec O ⟨wide⟩

theorem narrow_successful {O : Std.Usize} (wide : Array Std.U64 320#usize)
    (output : reference.Register O)
    (actual : multiply_loop3 wide (Array.repeat O 0#u64) 0#usize = ok (.Ok output)) :
    denote output = value wide.val 320 ∧ ZeroSuffix wide O.val ∧
      ZeroSuffix output.limbs 320 := by
  have specification := narrow_loop_spec (O := O) wide
  simpa only [actual,spec_ok,CopyMeaning,denote,
    show (320#usize : Std.Usize).val = 320 by scalar_tac] using specification

/-- Removing a high zero word preserves the entire value and proves the shortened suffix zero. -/
theorem trim_loop_spec {N : Std.Usize} (source : reference.Register N)
    (start : Std.Usize) (bound : start.val ≤ N.val)
    (initial_exact : value source.limbs.val start.val = denote source)
    (zero : ZeroSuffix source.limbs start.val) :
    multiply_loop0 source start ⦃ count => count.val ≤ N.val ∧
      value source.limbs.val count.val = denote source ∧ ZeroSuffix source.limbs count.val ⦄ := by
  unfold multiply_loop0
  apply loop.spec_decr_nat
    (measure := fun count : Std.Usize => count.val)
    (inv := fun count => count.val ≤ N.val ∧ value source.limbs.val count.val = denote source ∧
      ZeroSuffix source.limbs count.val)
    (post := fun count => count.val ≤ N.val ∧ value source.limbs.val count.val = denote source ∧
      ZeroSuffix source.limbs count.val)
    (body := fun count => multiply_loop0.body source count)
    (x := start)
  · intro count invariant
    rcases invariant with ⟨within, arithmetic, high_zero⟩
    by_cases empty : count = 0#usize
    · simp only [multiply_loop0.body, empty, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, spec_ok]
      simpa only [empty] using And.intro within (And.intro arithmetic high_zero)
    · have positive : 0 < count.val := by scalar_tac
      have flag : (count != 0#usize) = true := by simp [empty]
      obtain ⟨previous, subtract_eq, subtract_value⟩ := spec_imp_exists
        (Std.Usize.sub_spec (x := count) (y := 1#usize) (by scalar_tac))
      have previous_bound : previous.val < N.val := by scalar_tac
      have successor : count.val = previous.val+1 := by scalar_tac
      have read := array_limb_read source.limbs previous previous_bound
      by_cases last_zero : arrayLimb source.limbs ⟨previous.val, previous_bound⟩ = 0#u64
      · simp only [multiply_loop0.body, flag, ↓reduceIte,
          reference.Register.impl.limbs, bind_tc_ok, subtract_eq, read, last_zero, spec_ok]
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · rw [successor, array_value_succ source.limbs ⟨previous.val, previous_bound⟩,
            last_zero] at arithmetic
          simpa using arithmetic
        · intro position after
          by_cases old : count.val ≤ position.val
          · exact high_zero position old
          · have same : position = ⟨previous.val, previous_bound⟩ := by
              apply Fin.ext
              change position.val = previous.val
              omega
            simpa only [same] using last_zero
      · simp only [multiply_loop0.body, flag, ↓reduceIte,
          reference.Register.impl.limbs, bind_tc_ok, subtract_eq, read,
          if_neg last_zero, spec_ok]
        exact ⟨within, arithmetic, high_zero⟩
  · exact ⟨bound, initial_exact, zero⟩

theorem trim_left_spec {N : Std.Usize} (source : reference.Register N) :
    multiply_loop0 source N ⦃ count => count.val ≤ N.val ∧
      value source.limbs.val count.val = denote source ∧ ZeroSuffix source.limbs count.val ⦄ := by
  apply trim_loop_spec source N (Nat.le_refl _) rfl
  intro position after
  exact False.elim (Nat.not_lt_of_ge after position.isLt)

theorem trim_right_spec {N : Std.Usize} (source : reference.Register N) :
    multiply_loop1 source N ⦃ count => count.val ≤ N.val ∧
      value source.limbs.val count.val = denote source ∧ ZeroSuffix source.limbs count.val ⦄ := by
  change multiply_loop0 source N ⦃ _ ⦄
  exact trim_left_spec source

/-- Exact inner schoolbook row, retaining its full carry and the high zero suffix. -/
theorem inner_loop_spec {L R : Std.Usize} (left : reference.Register L)
    (right : reference.Register R) (nr : Std.Usize) (first : Std.Usize)
    (left_bound : first.val < L.val) (first_small : first.val < 160)
    (right_bound : nr.val ≤ R.val) (right_small : nr.val ≤ 160)
    (initial : Array Std.U64 320#usize)
    (initial_zero : ZeroSuffix initial (first.val+nr.val)) :
    multiply_loop2_loop0 left right nr initial first 0#u128 0#usize ⦃ returned =>
      value returned.1.val 320+returned.2.val*radix^(first.val+nr.val) =
        value initial.val 320+(arrayLimb left.limbs ⟨first.val,left_bound⟩).val*
          value right.limbs.val nr.val*radix^first.val ∧
      returned.2.val < radix ∧ ZeroSuffix returned.1 (first.val+nr.val) ⦄ := by
  unfold multiply_loop2_loop0
  apply loop.spec_decr_nat
    (measure := fun (_, _, second) => nr.val-second.val)
    (inv := fun (words, carry, second) => second.val ≤ nr.val ∧
      value words.val 320+carry.val*radix^(first.val+second.val) =
        value initial.val 320+(arrayLimb left.limbs ⟨first.val,left_bound⟩).val*
          value right.limbs.val second.val*radix^first.val ∧
      carry.val < radix ∧ ZeroSuffix words (first.val+nr.val))
    (post := fun returned =>
      value returned.1.val 320+returned.2.val*radix^(first.val+nr.val) =
        value initial.val 320+(arrayLimb left.limbs ⟨first.val,left_bound⟩).val*
          value right.limbs.val nr.val*radix^first.val ∧
      returned.2.val < radix ∧ ZeroSuffix returned.1 (first.val+nr.val))
    (body := fun (words, carry, second) =>
      multiply_loop2_loop0.body left right nr first words carry second)
    (x := (initial,0#u128,0#usize))
  · rintro ⟨words,carry,second⟩ ⟨within,arithmetic,small_carry,high_zero⟩
    dsimp only
    by_cases active : second.val < nr.val
    · have active' : second < nr := by scalar_tac
      have second_bound : second.val < R.val := by omega
      have first_read := array_limb_read left.limbs first left_bound
      have second_read := array_limb_read right.limbs second second_bound
      obtain ⟨position,position_eq,position_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := first) (y := second) (by scalar_tac))
      have position_count : position.val = first.val+second.val := by scalar_tac
      have position_bound : position.val < 320 := by omega
      have stored_read := array_limb_read words position position_bound
      obtain ⟨wide,next_carry,wide_eq,carry_eq,exact_digit,next_small⟩ :=
        multiply_accumulate_digit (arrayLimb left.limbs ⟨first.val,left_bound⟩)
          (arrayLimb right.limbs ⟨second.val,second_bound⟩)
          (arrayLimb words ⟨position.val,position_bound⟩) carry small_carry
      obtain ⟨updated,update_eq,same⟩ := spec_imp_exists
        (Array.update_spec words position (UScalar.cast .U64 wide) (by scalar_tac))
      subst updated
      obtain ⟨next,advance_eq,advance_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := second) (y := 1#usize) (by scalar_tac))
      have next_count : next.val = second.val+1 := by scalar_tac
      have body_eq : multiply_loop2_loop0.body left right nr first words carry second =
          ok (.cont (words.set position (UScalar.cast .U64 wide),next_carry,next)) := by
        unfold multiply_loop2_loop0.body
        simp only [if_pos active',reference.Register.impl.limbs,first_read,second_read,
          position_eq,stored_read,bind_tc_ok,lift]
        rw [← bind_assoc_eq] at wide_eq
        rw [← bind_assoc_eq,← bind_assoc_eq,wide_eq,bind_tc_ok]
        simp only [update_eq,carry_eq,advance_eq,bind_tc_ok]
      rw [body_eq]
      simp only [spec_ok]
      refine ⟨⟨by omega,?_,next_small,?_⟩,by omega⟩
      · have update := array_set_value words position (UScalar.cast .U64 wide) position_bound
        simp only [show (320#usize : Std.Usize).val = 320 by scalar_tac] at update
        have scaled := congrArg (fun number => number*radix^position.val) exact_digit
        have power : radix^position.val = radix^first.val*radix^second.val := by
          rw [position_count,pow_add]
        rw [power] at update scaled
        rw [pow_add] at arithmetic
        rw [next_count,pow_add,pow_succ,array_value_succ right.limbs ⟨second.val,second_bound⟩]
        nlinarith only [update,scaled,arithmetic]
      · exact zero_suffix_set_before words (first.val+nr.val) high_zero position
          (UScalar.cast .U64 wide) (by omega)
    · have inactive : ¬second < nr := by scalar_tac
      have last : second.val = nr.val := by omega
      simp only [multiply_loop2_loop0.body,if_neg inactive,spec_ok]
      exact ⟨by simpa only [last] using arithmetic,small_carry,high_zero⟩
  · refine ⟨by scalar_tac,?_,by simp [radix],initial_zero⟩
    simp [value_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The actual full-width outer product never drops its final row carry. -/
theorem outer_loop_spec {L R : Std.Usize} (left : reference.Register L)
    (right : reference.Register R) (nl nr : Std.Usize)
    (left_bound : nl.val ≤ L.val) (left_small : nl.val ≤ 160)
    (right_bound : nr.val ≤ R.val) (right_small : nr.val ≤ 160)
    (left_exact : value left.limbs.val nl.val = denote left)
    (right_exact : value right.limbs.val nr.val = denote right) :
    multiply_loop2 left right nl nr (Array.repeat 320#usize 0#u64) 0#usize
      ⦃ words => value words.val 320 = denote left*denote right ⦄ := by
  unfold multiply_loop2
  apply loop.spec_decr_nat
    (measure := fun (state : Array Std.U64 320#usize × Std.Usize) => nl.val-state.2.val)
    (inv := fun (state : Array Std.U64 320#usize × Std.Usize) => state.2.val ≤ nl.val ∧
      value state.1.val 320 = value left.limbs.val state.2.val*denote right ∧
      ZeroSuffix state.1 (state.2.val+nr.val))
    (post := fun (words : Array Std.U64 320#usize) =>
      value words.val 320 = denote left*denote right)
    (body := fun (state : Array Std.U64 320#usize × Std.Usize) =>
      multiply_loop2.body left right nl nr state.1 state.2)
    (x := (Array.repeat 320#usize 0#u64,0#usize))
  · rintro ⟨words,first⟩ ⟨within,arithmetic,high_zero⟩
    dsimp only at within arithmetic high_zero
    dsimp only
    by_cases active : first.val < nl.val
    · have active' : first < nl := by scalar_tac
      have first_bound : first.val < L.val := by omega
      have first_small : first.val < 160 := by omega
      obtain ⟨⟨digits,carry⟩,inner_eq,inner_exact,small_carry,inner_zero⟩ := spec_imp_exists
        (inner_loop_spec left right nr first first_bound first_small right_bound right_small
          words high_zero)
      dsimp only at inner_exact small_carry inner_zero
      obtain ⟨position,position_eq,position_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := first) (y := nr) (by scalar_tac))
      have position_count : position.val = first.val+nr.val := by scalar_tac
      have position_bound : position.val < 320 := by omega
      obtain ⟨updated,update_eq,same⟩ := spec_imp_exists
        (Array.update_spec digits position (UScalar.cast .U64 carry) (by scalar_tac))
      subst updated
      obtain ⟨next,advance_eq,advance_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := first) (y := 1#usize) (by scalar_tac))
      have next_count : next.val = first.val+1 := by scalar_tac
      have body_eq : multiply_loop2.body left right nl nr words first =
          ok (.cont (digits.set position (UScalar.cast .U64 carry),next)) := by
        simp! only [multiply_loop2.body,if_pos active',inner_eq,position_eq,
          lift,update_eq,advance_eq,bind_tc_ok]
      rw [body_eq]
      simp only [spec_ok]
      refine ⟨⟨by omega,?_,?_⟩,by omega⟩
      · have fresh : arrayLimb digits ⟨position.val,position_bound⟩ = 0#u64 := by
          apply inner_zero ⟨position.val,position_bound⟩
          change first.val+nr.val ≤ position.val
          omega
        have update := store_carry_value digits carry position position_bound fresh small_carry
        simp only [show (320#usize : Std.Usize).val = 320 by scalar_tac] at update
        rw [position_count] at update
        rw [next_count,array_value_succ left.limbs ⟨first.val,first_bound⟩]
        rw [right_exact,arithmetic] at inner_exact
        nlinarith only [update,inner_exact]
      · have zero_at : ZeroSuffix digits position.val := by
          simpa only [position_count] using inner_zero
        simpa only [next_count,position_count,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
          zero_suffix_set_next digits position (UScalar.cast .U64 carry) zero_at
    · have inactive : ¬first < nl := by scalar_tac
      have last : first.val = nl.val := by omega
      simp only [multiply_loop2.body,if_neg inactive,spec_ok]
      simpa only [last,left_exact] using arithmetic
  · refine ⟨by scalar_tac,?_,?_⟩
    · simpa only [show (0#usize : Std.Usize).val = 0 from rfl,value_zero,Nat.zero_mul] using
        Navier.SourceProofs.Tolerance.value_repeat_zero (N := 320#usize) 320 (by decide)
    · intro position after
      exact zero_suffix_repeat position (by omega)

def ProductMeaning {L R O : Std.Usize} (left : reference.Register L) (right : reference.Register R)
    (result : core.result.Result (reference.Register O) Capacity) : Prop :=
  match result with | .Err _ => True | .Ok output => denote output = denote left*denote right

/-- Total source WP: every input returns Ok or Capacity; every Ok is the full product. -/
theorem multiply_spec {L R : Std.Usize} (O : Std.Usize) (left : reference.Register L)
    (right : reference.Register R) :
    multiply O left right ⦃ result => ProductMeaning left right result ⦄ := by
  unfold multiply
  by_cases large_left : L > 160#usize
  · simp only [if_pos large_left,spec_ok,ProductMeaning]
  · rw [if_neg large_left]
    by_cases large_right : R > 160#usize
    · simp only [if_pos large_right,spec_ok,ProductMeaning]
    · rw [if_neg large_right]
      by_cases large_output : O > 160#usize
      · simp only [if_pos large_output,spec_ok,ProductMeaning]
      · rw [if_neg large_output]
        obtain ⟨nl,left_call,left_bound,left_exact,left_zero⟩ := spec_imp_exists (trim_left_spec left)
        obtain ⟨nr,right_call,right_bound,right_exact,right_zero⟩ := spec_imp_exists (trim_right_spec right)
        rw [left_call,bind_tc_ok,right_call,bind_tc_ok]
        by_cases empty_left : nl = 0#usize
        · have zero : denote left = 0 := by
            simpa only [empty_left,show (0#usize : Std.Usize).val = 0 from rfl,value_zero]
              using left_exact.symm
          simp only [if_pos empty_left,spec_ok,ProductMeaning]
          rw [zero,Nat.zero_mul]
          simp only [reference.Register.ZERO,denote]
          exact Navier.SourceProofs.Tolerance.value_repeat_zero (N := O) O.val (Nat.le_refl _)
        · rw [if_neg empty_left]
          by_cases empty_right : nr = 0#usize
          · have zero : denote right = 0 := by
              simpa only [empty_right,show (0#usize : Std.Usize).val = 0 from rfl,value_zero]
                using right_exact.symm
            simp only [if_pos empty_right,spec_ok,ProductMeaning]
            rw [zero,Nat.mul_zero]
            simp only [reference.Register.ZERO,denote]
            exact Navier.SourceProofs.Tolerance.value_repeat_zero (N := O) O.val (Nat.le_refl _)
          · rw [if_neg empty_right]
            have left_small : nl.val ≤ 160 := by scalar_tac
            have right_small : nr.val ≤ 160 := by scalar_tac
            obtain ⟨wide,product_call,product_exact⟩ := spec_imp_exists
              (outer_loop_spec left right nl nr left_bound left_small right_bound right_small
                left_exact right_exact)
            dsimp only
            rw [product_call,bind_tc_ok]
            obtain ⟨result,narrow_call,narrow_exact⟩ := spec_imp_exists (narrow_loop_spec (O := O) wide)
            rw [narrow_call,spec_ok]
            cases result with
            | Err _ => trivial
            | Ok output =>
              exact narrow_exact.1.trans product_exact

theorem multiply_successful {L R : Std.Usize} (O : Std.Usize) (left : reference.Register L)
    (right : reference.Register R) (output : reference.Register O)
    (actual : multiply O left right = ok (.Ok output)) :
    denote output = denote left*denote right := by
  have specification := multiply_spec O left right
  simpa only [actual,spec_ok,ProductMeaning] using specification

end Navier.FreeSurfaceResponseResidualSource.RegisterProduct

/-- info: 'Navier.FreeSurfaceResponseResidualSource.RegisterProduct.widen_loop_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurfaceResponseResidualSource.RegisterProduct.widen_loop_spec
/-- info: 'Navier.FreeSurfaceResponseResidualSource.RegisterProduct.widen_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurfaceResponseResidualSource.RegisterProduct.widen_spec
/-- info: 'Navier.FreeSurfaceResponseResidualSource.RegisterProduct.widen_successful' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurfaceResponseResidualSource.RegisterProduct.widen_successful
/-- info: 'Navier.FreeSurfaceResponseResidualSource.RegisterProduct.narrow_loop_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurfaceResponseResidualSource.RegisterProduct.narrow_loop_spec
/-- info: 'Navier.FreeSurfaceResponseResidualSource.RegisterProduct.narrow_successful' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurfaceResponseResidualSource.RegisterProduct.narrow_successful
/-- info: 'Navier.FreeSurfaceResponseResidualSource.RegisterProduct.trim_loop_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurfaceResponseResidualSource.RegisterProduct.trim_loop_spec
/-- info: 'Navier.FreeSurfaceResponseResidualSource.RegisterProduct.trim_left_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurfaceResponseResidualSource.RegisterProduct.trim_left_spec
/-- info: 'Navier.FreeSurfaceResponseResidualSource.RegisterProduct.trim_right_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurfaceResponseResidualSource.RegisterProduct.trim_right_spec
/-- info: 'Navier.FreeSurfaceResponseResidualSource.RegisterProduct.inner_loop_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurfaceResponseResidualSource.RegisterProduct.inner_loop_spec
/-- info: 'Navier.FreeSurfaceResponseResidualSource.RegisterProduct.outer_loop_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurfaceResponseResidualSource.RegisterProduct.outer_loop_spec
/-- info: 'Navier.FreeSurfaceResponseResidualSource.RegisterProduct.multiply_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurfaceResponseResidualSource.RegisterProduct.multiply_spec
/-- info: 'Navier.FreeSurfaceResponseResidualSource.RegisterProduct.multiply_successful' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Navier.FreeSurfaceResponseResidualSource.RegisterProduct.multiply_successful
