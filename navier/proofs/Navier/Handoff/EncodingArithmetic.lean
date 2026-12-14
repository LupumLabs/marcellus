import Navier.Handoff.Reconstruction
import Navier.Arithmetic.Division

/-! Exact widening and outward integer division for complete-field encoding bounds. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory Navier.SourceProofs.Arithmetic
open Navier.SourceProofs.Accumulation (value_set_weight)
open Navier.SourceProofs.Tolerance (value_repeat_zero)
open reference.handoff reference.handoff.rounding reference.handoff.collection

namespace Navier.SourceProofs.Handoff.Encoding

set_option exponentiation.threshold 8192

private theorem extend_loop_spec (source : reference.Register 33#usize) :
    extend_loop source (Array.repeat 66#usize 0#u64) 0#usize ⦃ returned =>
      value returned.val 66 = denote source ⦄ := by
  unfold extend_loop
  apply loop.spec_decr_nat
    (measure := fun state : Array Std.U64 66#usize × Std.Usize => 33 - state.2.val)
    (inv := fun state : Array Std.U64 66#usize × Std.Usize => state.2.val ≤ 33 ∧
      value state.1.val 66 = value source.limbs.val state.2.val ∧
      ∀ i, state.2.val ≤ i → i < 66 → state.1.val[i]!.val = 0)
    (post := fun words : Array Std.U64 66#usize => value words.val 66 = denote source)
    (body := fun state : Array Std.U64 66#usize × Std.Usize => extend_loop.body source state.1 state.2)
    (x := (Array.repeat 66#usize 0#u64, 0#usize))
  · rintro ⟨words, index⟩ ⟨bound, arithmetic, clear⟩
    dsimp only
    dsimp only at bound arithmetic clear
    by_cases inside : index.val < 33
    · have admitted : index < 33#usize := by scalar_tac
      obtain ⟨limb, read, limb_at⟩ := spec_imp_exists
        (Array.index_usize_spec source.limbs index (by scalar_tac))
      have digit : source.limbs.val[index.val]!.val = limb.val := by
        have within : index.val < source.limbs.val.length := by simpa using inside
        simp only [getElem!_pos source.limbs.val index.val within, limb_at]
      obtain ⟨updated, update, same⟩ := spec_imp_exists
        (Array.update_spec words index limb (by scalar_tac))
      subst updated
      obtain ⟨next, advance, increment⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have next_count : next.val = index.val + 1 := by scalar_tac
      have weight := value_set_weight words index limb 66 (by omega) (by decide)
      rw [clear index.val (by omega) (by omega), zero_mul, Nat.add_zero, arithmetic] at weight
      simp only [extend_loop.body, if_pos admitted, read, bind_tc_ok, update, advance, spec_ok]
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · rw [next_count, value_succ source.limbs.val index.val, digit]
        exact weight
      · intro i later fits
        have unchanged : (words.set index limb).val[i]! = words.val[i]! := by
          simpa only [Array.getElem!_Nat_eq] using
            Array.getElem!_Nat_set_ne words index i limb (by omega)
        rw [unchanged]
        exact clear i (by omega) fits
    · have finished : ¬index < 33#usize := by scalar_tac
      have last : index.val = 33 := by omega
      simp only [extend_loop.body, if_neg finished, spec_ok]
      change value words.val 66 = value source.limbs.val 33
      simpa only [last] using arithmetic
  · refine ⟨by decide, ?_, ?_⟩
    · simpa only [show (0#usize).val = 0 from rfl, value_zero] using
        value_repeat_zero (N := 66#usize) 66 (by decide)
    · intro i _ fits
      have zero := value_repeat_zero (N := 66#usize) 66 (by decide)
      exact (value_zero_iff _ _).mp zero i fits

theorem extend_spec (source : reference.Register 33#usize) :
    extend source ⦃ returned => denote returned = denote source ⦄ := by
  obtain ⟨words, called, exact_value⟩ := spec_imp_exists (extend_loop_spec source)
  simpa only [extend, called, bind_tc_ok, spec_ok, denote, show (66#usize).val = 66 from rfl] using exact_value

def Ceil (n d q : Nat) : Prop := n ≤ q * d ∧ q * d < n + d ∧ q ≤ n

theorem ceil_le {n d q upper : Nat} (positive : 0 < d) (rounded : Ceil n d q)
    (bound : n ≤ upper * d) : q ≤ upper := by
  have : q * d < (upper + 1) * d := by nlinarith [rounded.2.1]
  have := (Nat.mul_lt_mul_right positive).mp this
  omega

private theorem unit_value :
    denote (⟨(Array.repeat 66#usize 0#u64).set 0#usize 1#u64⟩ : reference.Register 66#usize) = 1 := by
  have h := value_set_weight (Array.repeat 66#usize 0#u64) 0#usize 1#u64 66 (by decide) (by decide)
  have zero := value_repeat_zero (N := 66#usize) 66 (by decide)
  have old := (value_zero_iff _ _).mp zero 0 (by decide)
  change (Array.repeat 66#usize 0#u64).val[0]!.val = 0 at old
  change denote (⟨(Array.repeat 66#usize 0#u64).set 0#usize 1#u64⟩ : reference.Register 66#usize) +
    (Array.repeat 66#usize 0#u64).val[0]!.val * 1 = value (Array.repeat 66#usize 0#u64).val 66 + 1 at h
  rw [zero, old] at h
  simpa using h

theorem ceiling_spec (numerator : reference.Register 66#usize)
    (denominator : reference.NonZeroRegister 33#usize) (positive : 0 < denote denominator) :
    ceiling numerator denominator ⦃ returned =>
      Ceil (denote numerator) (denote denominator) (denote returned) ⦄ := by
  obtain ⟨wide, widened, same⟩ := spec_imp_exists (extend_spec denominator)
  obtain ⟨division, divided, equation, remainder_bound⟩ := spec_imp_exists
    (div_rem_spec numerator wide (by omega))
  rw [same] at equation remainder_bound
  obtain ⟨zero, tested, classified⟩ := spec_imp_exists (is_zero_spec division.remainder)
  cases zero with
  | true =>
    have exact_zero := classified.mp rfl
    have exact_division : denote numerator = denote division.quotient * denote denominator := by omega
    have bounded : denote division.quotient ≤ denote numerator := by
      nlinarith [Nat.mul_le_mul_left (denote division.quotient) positive]
    simp! only [ceiling, reference.NonZeroRegister.register, bind_tc_ok, widened, divided,
      reference.Division.into_parts, tested, ↓reduceIte, spec_ok]
    exact ⟨by omega, by omega, bounded⟩
  | false =>
    have nonzero : denote division.remainder ≠ 0 := by
      intro zero
      have := classified.mpr zero
      contradiction
    have bounded : denote division.quotient + 1 ≤ denote numerator := by
      have product : denote division.quotient ≤ denote division.quotient * denote denominator := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (denote division.quotient) positive
      omega
    obtain ⟨unit, updated, same_unit⟩ := spec_imp_exists
      (Array.update_spec (Array.repeat 66#usize 0#u64) 0#usize 1#u64 (by decide))
    subst unit
    obtain ⟨rounded, added, rounded_value⟩ := overflowing_add_exact division.quotient
      ⟨(Array.repeat 66#usize 0#u64).set 0#usize 1#u64⟩
      (by rw [unit_value]; exact bounded.trans_lt (denote_bound numerator))
    rw [unit_value] at rounded_value
    simp! only [ceiling, reference.NonZeroRegister.register, bind_tc_ok, widened, divided,
      reference.Division.into_parts, tested, Bool.false_eq_true, ↓reduceIte, updated, added, spec_ok]
    have positive_remainder : 0 < denote division.remainder := by omega
    refine ⟨?_, ?_, by omega⟩ <;> rw [rounded_value] <;> nlinarith

def magnitude : Roundoff → Nat
  | .Exact => 0
  | .Increase value => denote value
  | .Decrease value => denote value

theorem magnitude_spec (receipt : Roundoff) :
    Roundoff.into_magnitude receipt ⦃ result => denote result = magnitude receipt ⦄ := by
  cases h : receipt with
  | Exact =>
    simp only [Roundoff.into_magnitude, magnitude, spec_ok]
    exact value_repeat_zero (N := 66#usize) 66 (by decide)
  | Increase value => simp only [Roundoff.into_magnitude, magnitude, spec_ok]
  | Decrease value => simp only [Roundoff.into_magnitude, magnitude, spec_ok]

theorem magnitude_bound (n d : Nat) (word ceiling : Std.U64) (receipt : Roundoff)
    (rounded : Rounding.Rounded n d ceiling (word, receipt))
    (finite : Rounding.FiniteWord ceiling) (fits : n ≤ d * Word.magnitude ceiling) :
    magnitude receipt ≤ d * Word.magnitude ceiling := by
  have encoded := Nat.mul_le_mul_left d
    (Rounding.magnitude_mono word ceiling rounded.2.1 finite rounded.1)
  have arithmetic := rounded.2.2.2
  cases receipt <;> simp only [Rounding.Receipt, magnitude] at arithmetic ⊢ <;> omega

end Navier.SourceProofs.Handoff.Encoding

/-- info: 'Navier.SourceProofs.Handoff.Encoding.extend_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Encoding.extend_spec

/-- info: 'Navier.SourceProofs.Handoff.Encoding.ceil_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Encoding.ceil_le

/-- info: 'Navier.SourceProofs.Handoff.Encoding.ceiling_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Encoding.ceiling_spec

/-- info: 'Navier.SourceProofs.Handoff.Encoding.magnitude_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Encoding.magnitude_spec

/-- info: 'Navier.SourceProofs.Handoff.Encoding.magnitude_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Navier.SourceProofs.Handoff.Encoding.magnitude_bound
