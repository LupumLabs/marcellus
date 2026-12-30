import Navier.ExactSumCapture.Magnitude

/-! Negating an active window into arbitrary scratch. Subtract its original low prefix so only overwritten words contribute. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.UnitSignCapture (value value_set_above value_set_next read_limb write_limb)

namespace Worker

def interval (ys : Storage) (lo stop : ℕ) : ℤ :=
  (value ys.val stop : ℤ) - value ys.val lo

theorem interval_slice (ys : Storage) (lo stop : ℕ) (order : lo ≤ stop) (hi : stop ≤ 136)
    (words : Words) (slice : words.val = ys.val.slice lo stop) :
    interval ys lo stop = unsigned words.val * base^lo := by
  have inside : stop ≤ ys.val.length := by rw [store_size]; exact hi
  have join : ys.val.take lo ++ words.val = ys.val.take stop := by
    rw [slice, List.slice, ← List.take_add, Nat.add_sub_of_le order]
  have eq := unsigned_append (ys.val.take lo) words.val
  rw [join, take_value _ inside, take_value _ (order.trans inside), List.length_take,
    min_eq_left (order.trans inside)] at eq
  exact sub_eq_of_eq_add' eq

private theorem interval_set (ys : Storage) (lo : ℕ) (i : Usize) (m : U64)
    (left : lo ≤ i.val) (right : i.val < 136) :
    interval (ys.set i m) lo (i.val+1) =
      interval ys lo i.val + (m.val : ℤ) * base^i.val := by
  simp only [interval, Array.set_val_eq,
    value_set_next ys.val i.val m (by rw [store_size]; exact right),
    value_set_above _ _ _ _ left, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, base]
  ring

/-- The first active digit absorbs the carry, including for a negative
power of the radix. The prefix before the window may contain any data. -/
theorem magnitude_loop_spec (xs : Storage) (w : Window) (scratch : Storage)
    (valid : Valid xs w) (live : w.lo.val ≤ w.hi.val) (negative : neg w = true)
    (lo stop : Usize) (startAt : lo.val = w.lo.val) (endAt : stop.val = w.hi.val + 1) :
    kulisch.magnitude_loop xs scratch lo stop lo ⦃ ys =>
      direction (neg w) * interval ys lo.val stop.val = stored xs w ⦄ := by
  unfold kulisch.magnitude_loop
  apply loop.spec_decr_nat
    (measure := fun s : Storage × Usize => stop.val - s.2.val)
    (inv := fun s => lo.val ≤ s.2.val ∧ s.2.val ≤ stop.val ∧
      direction (neg w) * interval s.1 lo.val s.2.val = prefixValue xs w s.2.val)
  · rintro ⟨ys, i⟩ ⟨left, right, eq⟩
    dsimp only at left right eq ⊢
    rw [kulisch.magnitude_loop.body]
    by_cases run : i < stop
    · have inside : i.val < stop.val := run
      have small : i.val < 136 := by have := valid.2; omega
      have firstBit : decide (i = lo) = first w i.val := by
        simp only [first, decide_eq_decide]
        exact ⟨fun h => by rw [h, startAt], fun h => UScalar.eq_of_val_eq (by omega)⟩
      obtain ⟨m, call, digitEq⟩ := spec_imp_exists (digit_spec xs w i.val valid.1 live)
      rw [negative] at call
      obtain ⟨j, add, hj⟩ := spec_imp_exists (Usize.add_spec
        (x := i) (y := 1#usize) (by scalar_tac))
      change j.val = i.val + 1 at hj
      simp only [if_pos run, read_limb xs i (by scalar_tac), firstBit, call,
        write_limb ys i m (by scalar_tac), add, bind_tc_ok, spec_ok]
      refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
      rw [hj, interval_set ys _ i m left small, advance xs w _ (by omega),
        mul_add, eq, ← mul_assoc, digitEq]
    · have final : i.val = stop.val := by scalar_tac
      rw [final, endAt, finish xs w live] at eq
      simp only [if_neg run, spec_ok, endAt]
      exact eq
  · dsimp only
    refine ⟨le_rfl, by omega, ?_⟩
    rw [startAt, start xs w valid.1, interval, sub_self, mul_zero]

theorem positive_interval (xs : Storage) (w : Window) (hw : Canonical xs w)
    (positive : neg w = false) :
    direction (neg w) * interval xs w.lo.val (w.hi.val + 1) = stored xs w := by
  have zero := (Navier.UnitSignCapture.value_eq_zero_iff xs.val w.lo.val).mpr hw.lowZeros
  have ext : w.sign_ext = 0#u64 := by simpa [neg] using positive
  simp [positive, interval, zero, direction, stored, atWidth, sign, ext]

end Worker

/-- info: 'Navier.ExactSumCapture.Worker.magnitude_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Worker.magnitude_loop_spec

end
end Navier.ExactSumCapture
