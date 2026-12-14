import Navier.TractionCapSource.Funs
import Navier.Arithmetic.Addition
import Navier.Arithmetic.Product

/-! Exact values for the emitted stationary-cap operations. Common Register
declarations are joined only after exact matching to the committed provider. -/

open Aeneas Aeneas.Std Result WP NavierTractionCapSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Tolerance

namespace Navier.TractionCap.Arithmetic

set_option backward.isDefEq.respectTransparency false

abbrev Natural := NavierArithmeticSource.reference.Register 16#usize
abbrev denote := @Navier.SourceProofs.Arithmetic.denote
def capacity : Nat := radix ^ 16

def Reply (reply : core.result.Result Natural free_surface.traction_cap.Refusal) (wanted : Nat) : Prop :=
  match reply with
  | .Ok out => denote out = wanted
  | .Err _ => True

theorem compare_loop_spec (left right : Natural)
    (index : Std.Usize) (bound : index.val ≤ 16) :
    free_surface.traction_cap.arithmetic.compare_loop left right index ⦃ order =>
      Ordered (value left.limbs.val index.val) (value right.limbs.val index.val) order ⦄ := by
  unfold free_surface.traction_cap.arithmetic.compare_loop
  apply loop.spec_decr_nat
    (measure := fun next : Std.Usize => next.val)
    (inv := fun next => next.val ≤ 16 ∧ ∀ order,
      Ordered (value left.limbs.val next.val) (value right.limbs.val next.val) order ↔
        Ordered (value left.limbs.val index.val) (value right.limbs.val index.val) order)
    (post := fun order => Ordered (value left.limbs.val index.val) (value right.limbs.val index.val) order)
    (body := fun next => free_surface.traction_cap.arithmetic.compare_loop.body left right next)
    (x := index)
  · intro next invariant
    obtain ⟨next_bound, equivalent⟩ := invariant
    unfold free_surface.traction_cap.arithmetic.compare_loop.body
    simp only [reference.Register.impl.limbs,
      NavierArithmeticSource.reference.Register.impl.limbs, bind_tc_ok]
    by_cases empty : next = 0#usize
    · subst next
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact (equivalent .eq).mp (by simp [Ordered, value_zero])
    · have positive : 0 < next.val := by scalar_tac
      obtain ⟨previous, decremented, previous_value⟩ :=
        spec_imp_exists (Std.Usize.sub_spec (x := next) (y := 1#usize) (by scalar_tac))
      have previous_bound : previous.val < 16 := by scalar_tac
      have successor : next.val = previous.val + 1 := by scalar_tac
      obtain ⟨a, indexed_left, a_value⟩ :=
        spec_imp_exists (Array.index_usize_spec left.limbs previous (by simpa using previous_bound))
      obtain ⟨b, indexed_right, b_value⟩ :=
        spec_imp_exists (Array.index_usize_spec right.limbs previous (by simpa using previous_bound))
      have a_digit : left.limbs.val[previous.val]!.val = a.val := by
        have h : previous.val < left.limbs.val.length := by simpa using previous_bound
        simp only [getElem!_pos left.limbs.val previous.val h, a_value]
      have b_digit : right.limbs.val[previous.val]!.val = b.val := by
        have h : previous.val < right.limbs.val.length := by simpa using previous_bound
        simp only [getElem!_pos right.limbs.val previous.val h, b_value]
      have nonempty : (next != 0#usize) = true := by simp [empty]
      simp only [nonempty, ↓reduceIte, decremented,
        bind_tc_ok, indexed_left, indexed_right]
      by_cases less : a < b
      · simp only [less, ↓reduceIte, spec_ok]
        apply (equivalent .lt).mp
        simp only [Ordered, successor]
        apply value_lt
        rw [a_digit, b_digit]
        exact (UScalar.lt_equiv a b).mp less
      · by_cases greater : a > b
        · simp only [less, greater, ↓reduceIte, spec_ok]
          apply (equivalent .gt).mp
          simp only [Ordered, successor]
          apply value_lt
          rw [b_digit, a_digit]
          exact (UScalar.lt_equiv b a).mp greater
        · simp only [less, greater, ↓reduceIte, spec_ok]
          have digit : left.limbs.val[previous.val]!.val = right.limbs.val[previous.val]!.val := by
            rw [a_digit, b_digit]
            have not_less := mt (UScalar.lt_equiv a b).mpr less
            have not_greater := mt (UScalar.lt_equiv b a).mpr greater
            omega
          refine ⟨⟨by omega, fun order => ?_⟩, by omega⟩
          rw [← equivalent, successor, value_equal_digit _ _ _ digit]
  · exact ⟨bound, fun _ => Iff.rfl⟩

theorem compare_spec (a b : Natural) :
    free_surface.traction_cap.arithmetic.compare a b ⦃ order =>
      Ordered (denote a) (denote b) order ⦄ := by
  unfold free_surface.traction_cap.arithmetic.compare
  rw [free_surface.traction_cap.arithmetic.LIMBS]
  exact compare_loop_spec a b 16#usize (by decide)

private theorem no_carry_value (low bound wanted : Nat)
    (arithmetic : low + false.toNat * bound = wanted) : low = wanted := by
  simpa only [Bool.toNat_false, zero_mul, Nat.add_zero] using arithmetic

private theorem zero_high_value (low high bound wanted : Nat)
    (arithmetic : low + high * bound = wanted) (zero : high = 0) : low = wanted := by
  simpa only [zero, zero_mul, Nat.add_zero] using arithmetic

private theorem add_reply (carry : Bool) (out : Natural) (wanted : Nat)
    (stage : free_surface.traction_cap.Stage)
    (arithmetic : denote out + carry.toNat * capacity = wanted) :
    Reply (if carry then .Err (.ArithmeticCapacity stage) else .Ok out) wanted := by
  cases carry
  · change denote out = wanted
    exact no_carry_value _ _ _ arithmetic
  · change True
    trivial

theorem add_spec (a b : Natural) (stage : free_surface.traction_cap.Stage) :
    free_surface.traction_cap.arithmetic.add a b stage ⦃ reply =>
      Reply reply (denote a + denote b) ⦄ := by
  obtain ⟨⟨carry, out⟩, called, arithmetic⟩ := spec_imp_exists
    (Navier.SourceProofs.Arithmetic.overflowing_add_spec a b)
  change denote out + carry.toNat * capacity = denote a + denote b at arithmetic
  have equation : free_surface.traction_cap.arithmetic.add a b stage =
      ok (if carry then .Err (.ArithmeticCapacity stage) else .Ok out) := by
    unfold free_surface.traction_cap.arithmetic.add
    simp! only [reference.Register.Insts.CoreCloneClone.clone,
      reference.Register.overflowing_add, Navier.SourceProofs.Arithmetic.clone_spec a,
      called, bind_tc_ok]
    cases carry <;> rfl
  rw [equation]
  exact add_reply carry out _ stage arithmetic

def productPrefix (factors : Array Std.U64 14#usize) (count : Nat) : Nat :=
  ((factors.val.take count).map (fun word => word.val)).prod

theorem prefix_succ (factors : Array Std.U64 14#usize) (index : Nat) (inside : index < 14) :
    productPrefix factors (index + 1) = productPrefix factors index * factors.val[index]!.val := by
  have within : index < factors.val.length := by simpa using inside
  simp only [productPrefix, List.take_succ_eq_append_getElem within, List.map_append, List.map_cons,
    List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
    getElem!_pos factors.val index within]

theorem prefix_bound (factors : Array Std.U64 14#usize) (count : Nat) (bounded : count ≤ 14) :
    productPrefix factors count ≤ radix ^ count := by
  induction count with
  | zero => simp [productPrefix]
  | succ count previous =>
    rw [prefix_succ factors count (by omega), pow_succ]
    apply Nat.mul_le_mul (previous (by omega))
    exact Nat.le_of_lt (factors.val[count]!).bv.isLt

private theorem carry_zero_of_fit (low high bound wanted : Nat)
    (arithmetic : low + high * bound = wanted) (fits : wanted < bound) : high = 0 := by
  by_contra nonzero
  have large : bound ≤ high * bound := by
    exact Nat.le_mul_of_pos_left bound (Nat.pos_of_ne_zero nonzero)
  omega

theorem add_exact (a b : Natural) (stage : free_surface.traction_cap.Stage)
    (fits : denote a + denote b < capacity) :
    ∃ out, free_surface.traction_cap.arithmetic.add a b stage = ok (.Ok out) ∧
      denote out = denote a + denote b := by
  obtain ⟨⟨carry, out⟩, called, arithmetic⟩ := spec_imp_exists
    (Navier.SourceProofs.Arithmetic.overflowing_add_spec a b)
  change denote out + carry.toNat * capacity = denote a + denote b at arithmetic
  have zero : carry.toNat = 0 := carry_zero_of_fit _ _ _ _ arithmetic fits
  have clear : carry = false := by cases carry <;> simp_all
  refine ⟨out, ?_, ?_⟩
  · unfold free_surface.traction_cap.arithmetic.add
    simp! only [reference.Register.Insts.CoreCloneClone.clone,
      reference.Register.overflowing_add, Navier.SourceProofs.Arithmetic.clone_spec a,
      called, bind_tc_ok, clear, Bool.false_eq_true, ↓reduceIte]
  · exact zero_high_value _ _ _ _ arithmetic zero

theorem product_loop_exact (factors : Array Std.U64 14#usize)
    (stage : free_surface.traction_cap.Stage) (initial : Natural)
    (index : Std.Usize) (bounded : index.val ≤ 14) (initial_meaning : denote initial = productPrefix factors index.val) :
    free_surface.traction_cap.arithmetic.product_loop factors stage initial index ⦃ reply =>
      ∃ out, reply = .Ok out ∧ denote out = productPrefix factors 14 ⦄ := by
  unfold free_surface.traction_cap.arithmetic.product_loop
  apply loop.spec_decr_nat
    (measure := fun (_, i) => 14 - i.val)
    (inv := fun (current, i) => i.val ≤ 14 ∧ denote current = productPrefix factors i.val)
    (post := fun reply => ∃ out, reply = .Ok out ∧ denote out = productPrefix factors 14)
    (body := fun (current, i) =>
      free_surface.traction_cap.arithmetic.product_loop.body factors stage current i)
    (x := (initial, index))
  · rintro ⟨current, i⟩ ⟨bound, meaning⟩
    dsimp only
    by_cases inside : i.val < 14
    · have active : i < 14#usize := by scalar_tac
      obtain ⟨factor, read, factor_value⟩ := spec_imp_exists
        (Array.index_usize_spec factors i (by simpa using inside))
      have digit : factors.val[i.val]!.val = factor.val := by
        have within : i.val < factors.val.length := by simpa using inside
        simp only [getElem!_pos factors.val i.val within, factor_value]
      obtain ⟨⟨next, carry⟩, called, arithmetic⟩ := spec_imp_exists (Navier.SourceProofs.Arithmetic.mul_word_spec current factor)
      have fits : denote current * factor.val < radix ^ (16#usize : Std.Usize).val := by
        rw [meaning, ← digit, ← prefix_succ factors i.val inside]
        exact (prefix_bound factors (i.val + 1) (by omega)).trans_lt
          (pow_lt_pow_right₀ (by decide : 1 < radix) (by scalar_tac))
      have carry_zero : carry.val = 0 := carry_zero_of_fit _ _ _ _ arithmetic fits
      have zero : carry = 0#u64 := by scalar_tac
      unfold free_surface.traction_cap.arithmetic.product_loop.body
      simp! only [if_pos active, read, bind_tc_ok, reference.Register.mul_word, called]
      have next_value : denote next = denote current * factor.val := by
        exact zero_high_value _ _ _ _ arithmetic carry_zero
      obtain ⟨advanced, increment, advanced_value⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have successor : advanced.val = i.val + 1 := by scalar_tac
      simp! only [zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        increment, bind_tc_ok, spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [successor, prefix_succ factors i.val inside, next_value, meaning, digit]
    · have finished : ¬ i < 14#usize := by scalar_tac
      have final : i.val = 14 := by omega
      simp only [free_surface.traction_cap.arithmetic.product_loop.body,
        if_neg finished, spec_ok]
      exact ⟨current, rfl, by simpa only [final] using meaning⟩
  · exact ⟨bounded, initial_meaning⟩

private theorem unit_value {N : Std.Usize} (positive : 0 < N.val) :
    denote (⟨(Array.repeat N 0#u64).set 0#usize 1#u64⟩ :
      NavierArithmeticSource.reference.Register N) = 1 := by
  have h := Navier.SourceProofs.Accumulation.value_set_weight
    (Array.repeat N 0#u64) 0#usize 1#u64 N.val
    (by simpa using positive) (Nat.le_refl _)
  have zero := value_repeat_zero (N := N) N.val (Nat.le_refl _)
  have old := (Navier.SourceProofs.Arithmetic.value_zero_iff _ _).mp zero 0 positive
  change (Array.repeat N 0#u64).val[0]!.val = 0 at old
  change denote (⟨(Array.repeat N 0#u64).set 0#usize 1#u64⟩ :
    NavierArithmeticSource.reference.Register N) +
    (Array.repeat N 0#u64).val[0]!.val * 1 =
      value (Array.repeat N 0#u64).val N.val + 1 at h
  rw [zero, old] at h
  simpa using h

theorem product_exact_spec (factors : Array Std.U64 14#usize)
    (stage : free_surface.traction_cap.Stage) :
    free_surface.traction_cap.arithmetic.product factors stage ⦃ reply =>
      ∃ out, reply = .Ok out ∧ denote out = productPrefix factors 14 ⦄ := by
  let empty := Array.repeat 16#usize 0#u64
  obtain ⟨updated, update_eq, updated_eq⟩ := spec_imp_exists
    (Array.update_spec empty 0#usize 1#u64 (by decide))
  subst updated
  have initial : denote (reference.Register.mk (empty.set 0#usize 1#u64)) = 1 :=
    unit_value (N := 16#usize) (by decide)
  unfold free_surface.traction_cap.arithmetic.product
  change (do
    let words ← Array.update empty 0#usize 1#u64
    let current ← reference.Register.from_limbs words
    free_surface.traction_cap.arithmetic.product_loop factors stage current 0#usize)
    ⦃ reply => ∃ out, reply = .Ok out ∧ denote out = productPrefix factors 14 ⦄
  rw [update_eq, bind_tc_ok]
  rw [reference.Register.from_limbs,
    Navier.SourceProofs.Arithmetic.from_limbs_spec, bind_tc_ok]
  apply product_loop_exact factors stage _ 0#usize (by decide)
  simpa [productPrefix] using initial

theorem product_spec (factors : Array Std.U64 14#usize)
    (stage : free_surface.traction_cap.Stage) :
    free_surface.traction_cap.arithmetic.product factors stage ⦃ reply =>
      Reply reply (productPrefix factors 14) ⦄ := by
  obtain ⟨reply, called, out, same, meaning⟩ := spec_imp_exists (product_exact_spec factors stage)
  subst reply
  rw [called]
  exact meaning

end Navier.TractionCap.Arithmetic

/-- info: 'Navier.TractionCap.Arithmetic.compare_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Arithmetic.compare_spec
/-- info: 'Navier.TractionCap.Arithmetic.add_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Arithmetic.add_spec
/-- info: 'Navier.TractionCap.Arithmetic.product_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Arithmetic.product_spec
/-- info: 'Navier.TractionCap.Arithmetic.product_exact_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Arithmetic.product_exact_spec
/-- info: 'Navier.TractionCap.Arithmetic.add_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.TractionCap.Arithmetic.add_exact
