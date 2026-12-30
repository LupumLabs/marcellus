import Navier.ExactSumCapture.Aligned

/-! Sparse two's-complement storage. Index 135 may be written while deciding overflow. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP ControlFlow NavierExactSumCapture
open Navier.UnitSignCapture (value value_succ value_set_next value_set_above value_eq_zero_iff
  read_limb write_limb radix)

set_option autoImplicit false

abbrev Storage := Array U64 136#usize
abbrev Window := kulisch.Window

def empty : Window := ⟨136#u16, 0#u16, 0#u64⟩

theorem empty_call : kulisch.EMPTY = ok empty := by
  have cast : UScalar.cast .U16 136#usize = 136#u16 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    simp
  unfold kulisch.EMPTY kulisch.EXACT_WORDS
  rw [cast]
  rfl

def below (xs : Storage) (lo : ℕ) : Prop := ∀ i < lo, xs.val[i]! = 0#u64

def above (xs : Storage) (n : ℕ) : Prop := ∀ i, n ≤ i → i < 136 → xs.val[i]! = 0#u64

def atWidth (xs : Storage) (n : ℕ) (fill : U64) : ℤ :=
  (value xs.val n : ℤ) + sign fill * base ^ n

def stored (xs : Storage) (w : Window) : ℤ := atWidth xs (w.hi.val + 1) w.sign_ext

/-- Nonempty intervals start with a nonzero word. Every sign word except a
possible lone low word is implicit. The sole empty interval encodes zero. -/
structure Canonical (xs : Storage) (w : Window) : Prop where
  high : w.hi.val < 136
  ext : Extension w.sign_ext
  lowZeros : below xs w.lo.val
  highZeros : above xs (w.hi.val + 1)
  active : w = empty ∨
    w.lo.val ≤ w.hi.val ∧ xs.val[w.lo.val]! ≠ 0#u64 ∧
    (w.lo.val < w.hi.val → xs.val[w.hi.val]! ≠ w.sign_ext)

def Valid (xs : Storage) (w : Window) : Prop := Canonical xs w ∧ w.hi.val < 135

theorem store_size (xs : Storage) : xs.val.length = 136 := xs.length_eq

theorem set_other (xs : Storage) (index : Usize) (x : U64) {i : ℕ}
    (inside : i < 136) (other : index.val ≠ i) :
    (xs.set index x).val[i]! = xs.val[i]! := by
  rw [Array.set_val_eq, getElem!_pos _ i (by simp [inside]),
    getElem!_pos _ i (by rw [store_size]; exact inside)]
  exact List.getElem_set_ne other _

theorem set_same (xs : Storage) (index : Usize) (x : U64) (inside : index.val < 136) :
    (xs.set index x).val[index.val]! = x := by
  rw [Array.set_val_eq, getElem!_pos _ index.val (by simp [inside])]
  exact List.getElem_set_self _

theorem sign_digit (fill : U64) (h : Extension fill) :
    (fill.val : ℤ) + sign fill * base = sign fill := by
  rcases h with rfl | rfl <;> decide

theorem drop_high (xs : Storage) (n : ℕ) (fill : U64) (h : Extension fill)
    (word : xs.val[n]! = fill) :
    atWidth xs (n + 1) fill = atWidth xs n fill := by
  simp only [atWidth, value_succ, word, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, pow_succ]
  linear_combination base ^ n * sign_digit fill h

theorem write_high (xs : Storage) (n : Usize) (word fill : U64) (inside : n.val < 136) :
    atWidth (xs.set n word) (n.val + 1) fill =
      (value xs.val n.val : ℤ) + ((word.val : ℤ) + sign fill * base) * base ^ n.val := by
  rw [atWidth, Array.set_val_eq, value_set_next _ _ _ (by rw [store_size]; exact inside),
    Nat.cast_add, Nat.cast_mul, Nat.cast_pow, pow_succ]
  unfold base
  ring

/-- Growing the stored prefix of a negative value only materializes sign words. -/
theorem widen_spec (xs : Storage) (start stop : Usize)
    (order : start.val ≤ stop.val) (room : stop.val ≤ 135) :
    kulisch.widen xs start stop ⦃ ys =>
      atWidth ys stop.val core.num.U64.MAX = atWidth xs start.val core.num.U64.MAX ∧
      ∀ i < 136, i < start.val ∨ stop.val ≤ i → ys.val[i]! = xs.val[i]! ⦄ := by
  unfold kulisch.widen kulisch.widen_loop
  apply loop.spec_decr_nat
    (measure := fun s : Storage × Usize => stop.val - s.2.val)
    (inv := fun s => start.val ≤ s.2.val ∧ s.2.val ≤ stop.val ∧
      atWidth s.1 s.2.val core.num.U64.MAX = atWidth xs start.val core.num.U64.MAX ∧
      ∀ i < 136, i < start.val ∨ stop.val ≤ i → s.1.val[i]! = xs.val[i]!)
  · rintro ⟨a, i⟩ ⟨lower, upper, eq, other⟩
    dsimp only at lower upper eq other ⊢
    rw [kulisch.widen_loop.body]
    by_cases run : i < stop
    · have inside : i.val < stop.val := by scalar_tac
      obtain ⟨j, add, _⟩ := spec_imp_exists
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have hj : j.val = i.val + 1 := by scalar_tac
      simp only [if_pos run, write_limb a i _ (by scalar_tac), add, bind_tc_ok, spec_ok]
      refine ⟨⟨by omega, by omega, ?_, ?_⟩, by omega⟩
      · rw [hj, write_high _ _ _ _ (by omega), sign_digit _ (Or.inr rfl)]
        exact eq
      · intro k hk outside
        rw [set_other _ _ _ hk (by omega), other k hk outside]
    · simp only [if_neg run, spec_ok]
      exact ⟨by rwa [show stop.val = i.val by scalar_tac], other⟩
  · exact ⟨le_rfl, order, rfl, fun _ _ _ => rfl⟩

theorem first_used_spec (xs : Storage) (lo hi : Usize)
    (order : lo.val ≤ hi.val) (room : hi.val < 136) (zeros : below xs lo.val) :
    kulisch.first_used xs lo hi ⦃ i =>
      i.val ≤ hi.val ∧ below xs i.val ∧ (xs.val[i.val]! = 0#u64 → i = hi) ⦄ := by
  unfold kulisch.first_used kulisch.first_used_loop
  apply loop.spec_decr_nat (measure := fun i : Usize => hi.val - i.val)
    (inv := fun i => i.val ≤ hi.val ∧ below xs i.val)
  · rintro i ⟨bound, low⟩
    rw [kulisch.first_used_loop.body]
    by_cases run : i < hi
    · have inside : i.val < hi.val := by scalar_tac
      simp only [if_pos run, read_limb xs i (by scalar_tac), bind_tc_ok]
      by_cases zero : xs.val[i.val]! = 0#u64
      · obtain ⟨j, add, _⟩ := spec_imp_exists
          (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        have index : j.val = i.val + 1 := by scalar_tac
        simp only [if_pos zero, add, bind_tc_ok, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro k hk
        by_cases same : k = i.val
        · rwa [same]
        · exact low k (by omega)
      · simp only [if_neg zero, spec_ok]
        exact ⟨bound, low, fun eq => (zero eq).elim⟩
    · simp only [if_neg run, spec_ok]
      exact ⟨bound, low, fun _ => by scalar_tac⟩
  · exact ⟨order, zeros⟩

theorem last_used_spec (xs : Storage) (lo hi : Usize) (fill : U64)
    (order : lo.val ≤ hi.val) (room : hi.val < 136) (ext : Extension fill)
    (low : below xs lo.val) (live : xs.val[lo.val]! ≠ 0#u64) (high : above xs (hi.val + 1)) :
    kulisch.last_used xs lo hi fill ⦃ r =>
      lo.val ≤ r.1.val ∧ r.1.val ≤ hi.val ∧
      below r.2 lo.val ∧ r.2.val[lo.val]! ≠ 0#u64 ∧ above r.2 (r.1.val + 1) ∧
      atWidth r.2 (r.1.val + 1) fill = atWidth xs (hi.val + 1) fill ∧
      (lo.val < r.1.val → r.2.val[r.1.val]! ≠ fill) ⦄ := by
  unfold kulisch.last_used kulisch.last_used_loop
  apply loop.spec_decr_nat (measure := fun s : Storage × Usize => s.2.val)
    (inv := fun s => lo.val ≤ s.2.val ∧ s.2.val ≤ hi.val ∧
      below s.1 lo.val ∧ s.1.val[lo.val]! ≠ 0#u64 ∧ above s.1 (s.2.val + 1) ∧
      atWidth s.1 (s.2.val + 1) fill = atWidth xs (hi.val + 1) fill)
  · rintro ⟨a, i⟩ ⟨lower, upper, zeros, first, tailZeros, eq⟩
    dsimp only at lower upper zeros first tailZeros eq ⊢
    rw [kulisch.last_used_loop.body]
    by_cases run : lo < i
    · have inside : lo.val < i.val := by scalar_tac
      simp only [if_pos run, read_limb a i (by scalar_tac), bind_tc_ok]
      by_cases same : a.val[i.val]! = fill
      · obtain ⟨p, sub, _⟩ := spec_imp_exists
          (Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
        have idx : p.val + 1 = i.val := by scalar_tac
        simp only [if_pos same, write_limb a i _ (by scalar_tac), sub, bind_tc_ok, spec_ok]
        refine ⟨⟨by omega, by omega, ?_, ?_, ?_, ?_⟩, by omega⟩
        · intro k hk
          rw [set_other _ _ _ (by omega) (by omega), zeros k hk]
        · rwa [set_other _ _ _ (by omega) (by omega)]
        · intro k past hk
          by_cases atIndex : k = i.val
          · rw [atIndex, set_same _ _ _ (by omega)]
          · rw [set_other _ _ _ hk (by omega), tailZeros k (by omega) hk]
        · rw [idx, ← eq, drop_high a i.val fill ext same]
          simp only [atWidth, Array.set_val_eq, value_set_above _ _ _ _ le_rfl]
      · simp only [if_neg same, spec_ok]
        exact ⟨lower, upper, zeros, first, tailZeros, eq, fun _ => same⟩
    · simp only [if_neg run, spec_ok]
      exact ⟨lower, upper, zeros, first, tailZeros, eq, fun h => by scalar_tac⟩
  · exact ⟨order, le_rfl, low, live, high, rfl⟩

private theorem small_cast (i : Usize) (hi : i.val < 136) :
    (UScalar.cast .U16 i).val = i.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (lt_trans hi (by decide))

/-- The extra digit distinguishes a true zero from a negative power of the radix. -/
theorem close_spec (xs : Storage) (lo top : Usize) (extra fill : U64)
    (order : lo.val ≤ top.val) (room : top.val < 136)
    (low : below xs lo.val) (high : above xs top.val)
    (ext : Extension fill) (zero : extra = 0#u64 → fill = 0#u64) :
    kulisch.close xs lo top extra fill ⦃ r =>
      Canonical r.2 r.1 ∧ stored r.2 r.1 =
        (value xs.val top.val : ℤ) + ((extra.val : ℤ) + sign fill * base) * base ^ top.val ⦄ := by
  let a := xs.set top extra
  have before : below a lo.val := by
    intro i hi
    rw [show a = xs.set top extra from rfl, set_other _ _ _ (by omega) (by omega), low i hi]
  have after : above a (top.val + 1) := by
    intro i past hi
    rw [show a = xs.set top extra from rfl, set_other _ _ _ hi (by omega), high i (by omega) hi]
  obtain ⟨first, scan, bound, zeros, last⟩ :=
    spec_imp_exists (first_used_spec a lo top order room before)
  have live := read_limb a first (by scalar_tac)
  rw [← write_high xs top extra fill room, kulisch.close]
  simp only [write_limb xs top _ (by scalar_tac), bind_tc_ok, ← show a = xs.set top extra from rfl,
    scan, live]
  by_cases dead : a.val[first.val]! = 0#u64
  · have eq := last dead
    subst first
    have lowZero : below a 136 := by
      intro i hi
      rcases lt_trichotomy i top.val with lt | eq | gt
      · exact zeros i lt
      · rwa [eq]
      · exact after i gt hi
    have fillZero : fill = 0#u64 := zero ((set_same xs top extra room).symm.trans dead)
    simp only [if_pos dead, empty_call, bind_tc_ok, spec_ok]
    refine ⟨⟨by decide, Or.inl rfl, lowZero, fun i _ hi => lowZero i hi, Or.inl rfl⟩, ?_⟩
    have valueZero : ∀ n ≤ 136, value a.val n = 0 :=
      fun n hn => (value_eq_zero_iff _ _).mpr fun i hi => lowZero i (by omega)
    change atWidth a 1 0#u64 = atWidth a (top.val + 1) fill
    rw [fillZero]
    simp [atWidth, valueZero 1 (by decide), valueZero (top.val + 1) (by omega), sign]
  · obtain ⟨⟨hi, ys⟩, trim, active, bounded, belowLo, nonzero, aboveHi, valEq, lastLive⟩ :=
      spec_imp_exists (last_used_spec a first top fill bound room ext zeros dead after)
    dsimp only at active bounded belowLo nonzero aboveHi valEq lastLive
    simp! only [if_neg dead, trim, lift, bind_tc_ok, spec_ok]
    have firstCast := small_cast first (by omega)
    have hiCast := small_cast hi (by omega)
    refine ⟨⟨?_, ext, ?_, ?_, Or.inr ?_⟩, ?_⟩ <;>
      simp only [stored, firstCast, hiCast]
    · omega
    · exact belowLo
    · exact aboveHi
    · exact ⟨active, nonzero, lastLive⟩
    · exact valEq

/-- info: 'Navier.ExactSumCapture.close_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms close_spec

end Navier.ExactSumCapture
