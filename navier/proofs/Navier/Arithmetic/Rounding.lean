import Navier.Arithmetic.Division
import Navier.Arithmetic.Addition
import Navier.Semantics.NearestRounding

/-! The generated borrowed division rounds without overflow or exceptional return. -/

open Aeneas Aeneas.Std Result WP NavierArithmeticSource
open Navier.SourceProofs.Inventory
open Navier.SourceProofs.Accumulation (value_set_weight)
open Navier.SourceProofs.Tolerance (value_repeat_zero)

namespace Navier.SourceProofs.Arithmetic

namespace Rounding

private theorem value_parity (words : List Std.U64) {count : Nat} (positive : 0 < count) :
    value words count % 2 = words[0]!.val % 2 := by
  induction count with
  | zero => omega
  | succ count ih =>
    cases count with
    | zero => simp [value_succ, value_zero]
    | succ count =>
      rw [value_succ, Nat.add_mod, ih (by omega), pow_succ]
      simp [Nat.mul_mod, radix]

private theorem unit_value {N : Std.Usize} (positive : 0 < N.val) :
    denote (⟨(Array.repeat N 0#u64).set 0#usize 1#u64⟩ : reference.Register N) = 1 := by
  have h := value_set_weight (Array.repeat N 0#u64) 0#usize 1#u64 N.val
    (by simpa using positive) (Nat.le_refl _)
  have zero := value_repeat_zero (N := N) N.val (Nat.le_refl _)
  have old := (value_zero_iff _ _).mp zero 0 positive
  change (Array.repeat N 0#u64).val[0]!.val = 0 at old
  change denote (⟨(Array.repeat N 0#u64).set 0#usize 1#u64⟩ : reference.Register N) +
    (Array.repeat N 0#u64).val[0]!.val * 1 = value (Array.repeat N 0#u64).val N.val + 1 at h
  rw [zero, old] at h
  simpa using h

end Rounding

open Navier.Semantics.NearestRounding

theorem div_round_ties_even_exact {N : Std.Usize} (numerator : reference.Register N)
    (divisor : reference.NonZeroRegister N) (positive : 0 < denote divisor) :
    ∃ returned, reference.Register.div_round_ties_even numerator divisor = ok returned ∧
      NearestEven (denote numerator) (denote divisor) (denote returned) := by
  have width : 0 < N.val := by
    have bound := denote_bound divisor
    by_contra empty
    have zero : N.val = 0 := by omega
    rw [zero, pow_zero] at bound
    omega
  obtain ⟨division, divided, equation, reduced⟩ := div_rem_ordinary numerator divisor positive
  obtain ⟨complement, subtracted, difference⟩ := spec_imp_exists
    (subtract_exact divisor division.remainder (Nat.le_of_lt reduced))
  obtain ⟨order, compared, ordered⟩ := spec_imp_exists
    (compare_spec division.remainder complement)
  change Ordered (denote division.remainder) (denote complement) order at ordered
  obtain ⟨word, read, read_value⟩ := spec_imp_exists
    (Array.index_usize_spec division.quotient.limbs 0#usize (by simpa using width))
  have digit : division.quotient.limbs.val[0]!.val = word.val := by
    have within : 0 < division.quotient.limbs.val.length := by simpa using width
    rw [getElem!_pos division.quotient.limbs.val 0 within]
    simpa using (congrArg UScalar.val read_value).symm
  have parity : denote division.quotient % 2 = word.val % 2 := by
    rw [denote, Rounding.value_parity _ width, digit]
  have mask : (word &&& 1#u64).val = word.val % 2 := by
    rw [UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod word.val 1
  have odd : ((word &&& 1#u64) != 0#u64) = decide (denote division.quotient % 2 = 1) := by
    by_cases is_odd : denote division.quotient % 2 = 1
    · have ne : word &&& 1#u64 ≠ 0#u64 := by
        intro zero
        have := congrArg UScalar.val zero
        rw [mask, ← parity, is_odd] at this
        contradiction
      simp [is_odd, ne]
    · have zero : word &&& 1#u64 = 0#u64 := by scalar_tac
      simp [is_odd, zero]
  let up := RoundUp (denote division.quotient) (denote division.remainder) (denote divisor)
  have branch : (match (generalizing := false) order with
      | .lt => ok (division.quotient, false)
      | .eq => do
          let i ← Array.index_usize division.quotient.limbs 0#usize
          let i1 ← lift (i &&& 1#u64)
          ok (division.quotient, i1 != 0#u64)
      | .gt => ok (division.quotient, true)) = ok (division.quotient, decide up) := by
    have complement_value : denote complement = denote divisor - denote division.remainder := by omega
    cases order with
    | lt =>
      have down : ¬up := by dsimp [up, RoundUp]; simp only [Ordered] at ordered; omega
      simp [down]
    | eq =>
      have equal : up ↔ denote division.quotient % 2 = 1 := by
        dsimp [up, RoundUp]; simp only [Ordered] at ordered; omega
      simp [read, lift, odd, equal]
    | gt =>
      have yes : up := by dsimp [up, RoundUp]; simp only [Ordered] at ordered; omega
      simp [yes]
  have rounded := quotient_spec equation reduced
  by_cases rounding : up
  · have fits : denote division.quotient + 1 < radix ^ N.val := by
      have limit := quotient_le_numerator equation reduced
      have bound := denote_bound numerator
      rw [quotient, if_pos rounding] at limit
      omega
    obtain ⟨unit, updated, unit_eq⟩ := spec_imp_exists
      (Array.update_spec (Array.repeat N 0#u64) 0#usize 1#u64 (by simpa using width))
    subst unit
    have one := Rounding.unit_value width
    obtain ⟨result, added, result_value⟩ := overflowing_add_exact division.quotient
      ⟨(Array.repeat N 0#u64).set 0#usize 1#u64⟩ (by simpa only [one] using fits)
    refine ⟨result, ?_, ?_⟩
    · unfold reference.Register.div_round_ties_even
      rw [divided, bind_tc_ok, clone_spec, bind_tc_ok, subtracted, bind_tc_ok,
        compared, bind_tc_ok]
      cases order <;> simp_all [lift]
    · rw [quotient, if_pos rounding] at rounded
      simpa only [result_value, one] using rounded
  · refine ⟨division.quotient, ?_, ?_⟩
    · unfold reference.Register.div_round_ties_even
      rw [divided, bind_tc_ok, clone_spec, bind_tc_ok, subtracted, bind_tc_ok,
        compared, bind_tc_ok]
      cases order <;> simp_all [lift]
    · rwa [quotient, if_neg rounding] at rounded

theorem div_round_ties_even_nearest {N : Std.Usize} (numerator : reference.Register N)
    (divisor : reference.NonZeroRegister N) (positive : 0 < denote divisor) :
    ∃ returned, reference.Register.div_round_ties_even numerator divisor = ok returned ∧
      (∀ other, Nat.dist (denote numerator) (denote returned * denote divisor) ≤
        Nat.dist (denote numerator) (other * denote divisor)) ∧
      (∀ other, NearestEven (denote numerator) (denote divisor) other → other = denote returned) := by
  obtain ⟨returned, actual, specification⟩ := div_round_ties_even_exact numerator divisor positive
  exact ⟨returned, actual, nearest specification, fun _ h => unique positive h specification⟩

theorem div_round_ties_even_lattice {N : Std.Usize} (numerator : reference.Register N)
    (divisor : reference.NonZeroRegister N) (positive : 0 < denote divisor)
    (point : Nat) (on_lattice : denote numerator = point * denote divisor) :
    ∃ returned, reference.Register.div_round_ties_even numerator divisor = ok returned ∧
      denote returned = point := by
  obtain ⟨returned, actual, specification⟩ := div_round_ties_even_exact numerator divisor positive
  rw [on_lattice] at specification
  exact ⟨returned, actual, exact_unique positive specification⟩

end Navier.SourceProofs.Arithmetic

/-- info: 'Navier.SourceProofs.Arithmetic.div_round_ties_even_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.div_round_ties_even_exact

/-- info: 'Navier.SourceProofs.Arithmetic.div_round_ties_even_nearest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.div_round_ties_even_nearest

/-- info: 'Navier.SourceProofs.Arithmetic.div_round_ties_even_lattice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.SourceProofs.Arithmetic.div_round_ties_even_lattice
