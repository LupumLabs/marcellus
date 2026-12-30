import Navier.ExactRoundCapture.Scan
import Navier.ExactSumCapture.Columns

/-! In-place long division by a nonzero population count, including the sticky remainder. -/

namespace Navier.ExactSumCapture

open Aeneas Aeneas.Std Result WP NavierExactSumCapture

set_option autoImplicit false
set_option exponentiation.threshold 16384
noncomputable section

open Navier.UnitSignCapture (radix value value_succ value_set_above value_set_balance digit_lt)
open Navier.ExactRoundCapture (magnitude read)

namespace Report

private theorem digit (r d : U128) (x : U64) (small : r.val < d.val) (bound : d.val < 2^64) :
    ∃ high q next : U128, let wide := high ||| core.convert.num.FromU128U64.from x
      r <<< 64#i32 = ok high ∧ wide / d = ok q ∧ wide % d = ok next ∧
        next.val < d.val ∧
        d.val * (UScalar.cast .U64 q).val + next.val = r.val * radix + x.val := by
  obtain ⟨high, shift, hv, _⟩ := spec_imp_exists
    (U128.ShiftLeft_IScalar_spec r 64#i32 (by decide) (by decide))
  have fit : r.val * 2^64 < U128.size := by
    norm_num [U128.size, U128.numBits]
    omega
  have bits : high.val = 2^64 * r.val := by
    change high.val = (r.val <<< 64) % U128.size at hv
    rw [hv, Nat.shiftLeft_eq, Nat.mod_eq_of_lt fit, Nat.mul_comm]
  let wide := high ||| core.convert.num.FromU128U64.from x
  have expansion : wide.val = r.val * radix + x.val := by
    rw [UScalar.val_or, core.convert.num.FromU128U64.from_val_eq, bits,
      ← Nat.two_pow_add_eq_or_of_lt (digit_lt x), Nat.mul_comm]
  have pos : 0 < d.val := by omega
  obtain ⟨q, div, hq⟩ := spec_imp_exists (U128.div_spec wide (y := d) pos.ne')
  obtain ⟨next, rem, hn⟩ := spec_imp_exists (U128.rem_spec wide (y := d) pos.ne')
  have width : q.val < radix := by
    rw [hq, Nat.div_lt_iff_lt_mul pos, expansion, Nat.mul_comm radix]
    have := Nat.mul_le_mul_right radix small
    rw [Nat.succ_mul] at this
    exact (Nat.add_lt_add_left (digit_lt x) _).trans_le this
  have cast : (UScalar.cast .U64 q).val = q.val := Nat.mod_eq_of_lt width
  exact ⟨high, q, next, shift, div, rem, hn ▸ Nat.mod_lt wide.val pos,
    by rw [cast, hq, hn, Nat.div_add_mod, expansion]⟩

/-- High digits have already been replaced by quotient digits. Their
weighted value times the divisor plus the remainder and the untouched
low prefix recovers the original numerator. -/
def Balance (n d : ℕ) (xs : Words) (r i : ℕ) : Prop :=
  d * magnitude xs + r * radix^i + value xs.val i = n + d * value xs.val i

private theorem advance (n d : ℕ) (xs : Words) (r next : ℕ) (q : U64) (j : Usize)
    (inside : j.val < xs.val.length) (before : Balance n d xs r (j.val+1))
    (step : d * q.val + next = r * radix + xs.val[j.val]!.val) :
    Balance n d (xs.set j q) next j.val := by
  have write := value_set_balance xs.val j.val xs.val.length q inside le_rfl
  unfold Balance magnitude at *
  rw [value_succ, pow_succ] at before
  rw [Slice.set_val_eq, List.length_set, value_set_above _ _ _ _ le_rfl]
  zify at write step before ⊢
  linear_combination before + (d : ℤ) * write + (radix : ℤ)^j.val * step

private theorem loop_spec (xs : Words) (d : U128) (pos : 0 < d.val) (bound : d.val < 2^64) :
    kulisch.divide_count_loop xs d 0#u128 xs.len ⦃ out =>
      out.1.val.length = xs.val.length ∧ out.2.val < d.val ∧
      d.val * magnitude out.1 + out.2.val = magnitude xs ⦄ := by
  unfold kulisch.divide_count_loop
  apply loop.spec_decr_nat
    (measure := fun s : Words × U128 × Usize => s.2.2.val)
    (inv := fun s => s.1.val.length = xs.val.length ∧ s.2.1.val < d.val ∧
      s.2.2.val ≤ s.1.val.length ∧ Balance (magnitude xs) d.val s.1 s.2.1.val s.2.2.val)
  · rintro ⟨ys, r, i⟩ ⟨len, small, width, eq⟩
    dsimp only at len small width eq ⊢
    rw [kulisch.divide_count_loop.body]
    by_cases run : i > 0#usize
    · obtain ⟨j, sub, _⟩ := spec_imp_exists (Usize.sub_spec
        (x := i) (y := 1#usize) (by scalar_tac))
      have prev : i.val = j.val + 1 := by scalar_tac
      have live : j.val < ys.val.length := by omega
      obtain ⟨high, q, next, shift, div, rem, less, step⟩ := digit r d ys.val[j.val]! small bound
      obtain ⟨_, put, rfl⟩ := spec_imp_exists (Slice.update_spec ys j (UScalar.cast .U64 q) live)
      rw [prev] at eq
      simp only [if_pos run, sub, shift, read ys j live, lift, div, put, rem, bind_tc_ok, spec_ok]
      exact ⟨⟨by simp [Slice.set_val_eq, len], less, by simp [Slice.set_val_eq]; omega,
        advance _ _ _ _ _ _ _ live eq step⟩, by omega⟩
    · have zero : i.val = 0 := by scalar_tac
      simp only [if_neg run, spec_ok]
      exact ⟨len, small, by simpa [Balance, zero, Navier.UnitSignCapture.value_zero] using eq⟩
  · refine ⟨rfl, pos, le_rfl, ?_⟩
    change Balance (magnitude xs) d.val xs 0 xs.val.length
    simp only [Balance, zero_mul, add_zero, magnitude, Nat.add_comm]

/-- A nonzero remainder is the only fractional information passed on.
The divisor-one branch gives the same Euclidean specification. -/
theorem divide_count_spec (xs : Words) (d : U64) (pos : 0 < d.val) :
    kulisch.divide_count xs d ⦃ out => out.2.val.length = xs.val.length ∧
      ∃ r : ℕ, r < d.val ∧ d.val * magnitude out.2 + r = magnitude xs ∧
        (out.1 = true ↔ 0 < r) ⦄ := by
  by_cases one : d = 1#u64
  · subst d
    simp only [kulisch.divide_count, ↓reduceIte, spec_ok]
    exact ⟨trivial, 0, by decide, by simp, by simp⟩
  let wide := core.convert.num.FromU128U64.from d
  have eq : wide.val = d.val := core.convert.num.FromU128U64.from_val_eq _
  obtain ⟨⟨ys, r⟩, run, len, small, total⟩ := spec_imp_exists
    (loop_spec xs wide (by rwa [eq]) (by rw [eq]; exact d.hBounds))
  dsimp only at len small total
  rw [eq] at small total
  dsimp only [wide] at run
  simp! only [kulisch.divide_count, if_neg one, lift, run, bind_tc_ok, spec_ok]
  refine ⟨len, r.val, small, total, ?_⟩
  rw [bne_iff_ne]
  exact ⟨fun nz => Nat.pos_of_ne_zero (fun h => nz (UScalar.eq_of_val_eq h)),
    fun h zero => by rw [zero] at h; exact (lt_irrefl 0) h⟩

theorem divide_spec (xs : Words) (d : U32) (pos : 0 < d.val) :
    kulisch.divide xs d ⦃ out => out.2.val.length = xs.val.length ∧
      ∃ r : ℕ, r < d.val ∧ d.val * magnitude out.2 + r = magnitude xs ∧
        (out.1 = true ↔ 0 < r) ⦄ := by
  let count := core.convert.num.FromU64U32.from d
  have eq : count.val = d.val := core.convert.num.FromU64U32.from_val_eq _
  have h := divide_count_spec xs count (by rwa [eq])
  rw [eq] at h
  exact h

end Report

/-- info: 'Navier.ExactSumCapture.Report.divide_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.divide_spec

end
/-- info: 'Navier.ExactSumCapture.Report.divide_count_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Report.divide_count_spec

end Navier.ExactSumCapture
