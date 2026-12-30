import Navier.StepSignificandCapture.Decode
import Mathlib.Tactic.Linarith

/-! A like-sign absolute difference can span many binades. Keep half a
high unit until we know which side of the boundary the result falls on. -/

namespace Navier.StepSignificandCapture

open Aeneas Aeneas.Std Result WP NavierStepSignificandCapture
open Navier.StepReciprocalCapture

set_option autoImplicit false

private def twice (m n g : ℕ) : ℕ := 2*m - 2*n / 2^g

private theorem aligned (y : U64) (small : y.val < 2*bit) (g : U32) :
    ∃ t : U64,
      (if g = 0#u32 then 2#u64 * y else if g ≤ 53#u32 then do
        let k ← g - 1#u32
        y >>> k
      else ok 0#u64) = ok t ∧ t.val = 2*y.val / 2^g.val := by
  by_cases zero : g = 0#u32
  · obtain ⟨t, run, ht⟩ := spec_imp_exists
      (U64.mul_spec (x := 2#u64) (y := y) (by unfold bit at small; scalar_tac))
    rw [if_pos zero, zero]
    exact ⟨t, run, by simpa using ht⟩
  rw [if_neg zero]
  by_cases near : g ≤ 53#u32
  · obtain ⟨k, sub, hk, _⟩ := spec_imp_exists
      (U32.sub_spec (x := g) (y := 1#u32) (by scalar_tac))
    have eq : g.val = k.val + 1 := by scalar_tac
    obtain ⟨t, sh, ht, _⟩ := spec_imp_exists (U64.ShiftRight_spec y k (show k.val < 64 by have h : g.val ≤ 53 := near; omega))
    rw [if_pos near, sub, bind_tc_ok, sh]
    refine ⟨t, rfl, ?_⟩
    rw [ht, Nat.shiftRight_eq_div_pow, eq, pow_succ', Nat.mul_div_mul_left _ _ (by decide)]
  · have huge : 2*y.val < 2 ^ g.val :=
      lt_of_lt_of_le (by unfold bit at small; omega : 2*y.val < 2^54)
        (Nat.pow_le_pow_right (by decide) (by scalar_tac))
    rw [if_neg near, Nat.div_eq_of_lt huge]
    exact ⟨_, rfl, rfl⟩

private theorem room (m n g : ℕ) (lo : bit ≤ m) (hi : n < 2*bit)
    (ordered : g = 0 → n < m) : 2*n / 2^g < 2*m := by
  cases g with
  | zero => simp only [pow_zero, Nat.div_one]; have := ordered rfl; omega
  | succ j =>
    have den := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ j+1 by omega)
    have bound : 2*n / 2^(j+1) ≤ 2*n / 2^1 := Nat.div_le_div_left den (by decide)
    omega

private theorem prepare (a b : U64) (m n : ℕ) (ha : Normal a m) (hb : Normal b n)
    (g : U32) (ordered : g.val = 0 → n < m) :
    ∃ t : U64, t.val = twice m n g.val ∧ 0 < t.val ∧ t.val < 4*bit ∧
      significand.difference a b g =
        (if t ≥ 9007199254740992#u64 then do
          let u ← t + 1#u64
          let z ← u >>> 1#i32
          let w ← 4602678819172646912#u64 + z
          ok (w, 0#i32)
        else significand.normalize t (-1)#i32) := by
  obtain ⟨x, subx, hx, _⟩ := spec_imp_exists (U64.sub_spec (x := a)
    (y := 4602678819172646912#u64) (by rw [ha.encoded]; exact Nat.le_add_right _ _))
  obtain ⟨y, suby, hy, _⟩ := spec_imp_exists (U64.sub_spec (x := b)
    (y := 4602678819172646912#u64) (by rw [hb.encoded]; exact Nat.le_add_right _ _))
  have mx : x.val = m := by rw [hx, ha.encoded]; exact Nat.add_sub_cancel_left _ _
  have ny : y.val = n := by rw [hy, hb.encoded]; exact Nat.add_sub_cancel_left _ _
  obtain ⟨v, align, hv⟩ := aligned y (by rw [ny]; exact hb.high) g
  rw [ny] at hv
  have lim := ha.high
  obtain ⟨u, mul, hu⟩ := spec_imp_exists
    (U64.mul_spec (x := 2#u64) (y := x) (by unfold bit at lim; scalar_tac))
  rw [mx] at hu
  change u.val = 2*m at hu
  have lt := room _ _ _ ha.low hb.high ordered
  obtain ⟨t, diff, ht, _⟩ := spec_imp_exists
    (U64.sub_spec (x := u) (y := v) (by rw [hu, hv]; exact lt.le))
  have field : 2#u64 * 4503599627370496#u64 = ok 9007199254740992#u64 := by rfl
  refine ⟨t, by rw [twice, ht, hu, hv], by omega, by omega, ?_⟩
  simp only [significand.difference, bias, subx, suby, align, mul, diff, one, field, bind_tc_ok]

private theorem lattice (m n g : ℕ) (e : ℤ) (lo : bit ≤ m) (hi : n < 2*bit)
    (ordered : g = 0 → n < m) :
    let x := rate m e - rate n (e-g)
    let t := twice m n g
    let unit := (2:ℝ) ^ (e-53)
    (t - 1 : ℝ) * unit < x ∧ x ≤ t * unit ∧ (t ≤ bit → x = t * unit) := by
  let q := 2*n / 2^g
  have lt : q < 2*m := room _ _ _ lo hi ordered
  have digits : (twice m n g : ℝ) = 2*m - (q:ℝ) := by
    rw [twice, Nat.cast_sub lt.le, Nat.cast_mul, Nat.cast_ofNat]
  have pos : 0 < (2:ℝ) ^ g := by positivity
  have low : (q:ℝ) ≤ 2*n / (2:ℝ)^g := by
    rw [le_div_iff₀ pos]
    exact_mod_cast Nat.div_mul_le_self (2*n) (2^g)
  have high : 2*n / (2:ℝ)^g < (q:ℝ) + 1 := by
    rw [div_lt_iff₀ pos]
    exact_mod_cast (Nat.div_lt_iff_lt_mul (show 0 < 2^g by positivity)).mp (Nat.lt_succ_self q)
  have nz := show (2:ℝ) ≠ 0 by norm_num
  have value : rate m e - rate n (e-g) = (2*m - 2*n / (2:ℝ)^g) * 2 ^ (e-53) := by
    rw [rate, rate, show e-g-52 = e-52-g by omega, zpow_sub₀ nz (e-52) (g:ℤ),
      zpow_natCast, show e-52 = e-53+1 by omega, zpow_add₀ nz, zpow_one]
    ring
  have power := zpow_pos (by norm_num : (0:ℝ) < 2) (e-53)
  dsimp only
  rw [value, digits]
  refine ⟨mul_lt_mul_of_pos_right (by linarith) power,
    mul_le_mul_of_nonneg_right (by linarith) power.le, fun small => ?_⟩
  have near : g ≤ 1 := by
    by_contra! far
    have den := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ g by omega)
    have limit : q ≤ 2*n / 2^2 := Nat.div_le_div_left den (by decide)
    change 2*m - q ≤ bit at small
    omega
  have exact_div : (q:ℝ) = 2*n / (2:ℝ)^g := by
    rw [eq_div_iff pos.ne']
    suffices q * 2^g = 2*n by exact_mod_cast this
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp near with rfl | rfl <;> norm_num [q]
    omega
  rw [exact_div]
private theorem coarser (t q : ℕ) (e : ℤ) (x : ℝ) (hi : 2*bit ≤ t)
    (half : q = (t+1)/2)
    (low : (t - 1 : ℝ) * 2 ^ (e-53) < x) (high : x ≤ t * 2 ^ (e-53)) :
    preceding q e < x ∧ x ≤ rate q e := by
  have pow := (zpow_pos (by norm_num : (0:ℝ) < 2) (e-53)).le
  have size : (2:ℝ) ^ (e-52) = 2 * 2 ^ (e-53) := by
    rw [show e-52 = e-53+1 by omega, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one, mul_comm]
  have exact_value : rate q e = (2 * (q:ℝ)) * 2 ^ (e-53) := by rw [rate, size]; ring
  rw [preceding, exact_value]
  refine ⟨lt_of_le_of_lt ?_ low, le_trans high
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show t ≤ 2*q by omega)) pow)⟩
  split
  · rename_i edge
    rw [← sub_one_mul]
    exact mul_le_mul_of_nonneg_right (sub_le_sub
      (by exact_mod_cast (show 2*q ≤ t by omega)) le_rfl) pow
  · have bound : 2*(q:ℝ) ≤ t+1 := by exact_mod_cast (show 2*q ≤ t+1 by omega)
    rw [size, ← sub_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) pow

/-- The high operand has strictly greater magnitude. Equal inputs
dispatch to the exact zero sentinel before subtraction. -/
theorem difference_spec (a b : U64) (m n : ℕ) (ha : Normal a m) (hb : Normal b n)
    (g : U32) (ordered : g.val = 0 → n < m) :
    significand.difference a b g ⦃ p => -53 ≤ p.2.val ∧ p.2.val ≤ 0 ∧
      ∀ e : ℤ, Ceiling (rate m e - rate n (e-g.val)) p.1 (e+p.2.val) ⦄ := by
  obtain ⟨t, value, pos, small, run⟩ := prepare a b m n ha hb g ordered
  have exact_grid (e : ℤ) := lattice m n g.val e ha.low hb.high ordered
  dsimp only at exact_grid
  rw [← value] at exact_grid
  by_cases top : t ≥ 9007199254740992#u64
  · have hi : 2*bit ≤ t.val := top
    obtain ⟨u, inc, hu⟩ := spec_imp_exists
      (U64.add_spec (x := t) (y := 1#u64) (by unfold bit at small; scalar_tac))
    obtain ⟨q, sh, hq, _⟩ := spec_imp_exists
      (U64.ShiftRight_IScalar_spec u 1#i32 (by decide) (by decide))
    have half : q.val = (t.val+1)/2 := by simpa [Nat.shiftRight_eq_div_pow, hu] using hq
    obtain ⟨s, add, hs⟩ := spec_imp_exists
      (U64.add_spec (x := 4602678819172646912#u64) (y := q) (by unfold bit at small; scalar_tac))
    have strict : t.val ≤ 4 * bit - 2 := by
      have := ha.high
      rw [value, twice]
      exact (Nat.sub_le _ _).trans (by omega)
    have norm : Normal s q.val := ⟨by omega, by omega, hs⟩
    simp only [run, if_pos top, inc, sh, add, bind_tc_ok, spec_ok]
    refine ⟨by decide, by decide, fun e => ⟨q.val, norm, ?_⟩⟩
    rw [show (0#i32).val = 0 by rfl, add_zero]
    exact coarser _ _ _ _ hi half (exact_grid e).1 (exact_grid e).2.1
  · have room : t.val < 2*bit := lt_of_not_ge top
    obtain ⟨p, call, lo, hi, q, norm, fixed, eq⟩ := spec_imp_exists
      (normalize_spec t (-1)#i32 pos room (by decide))
    rw [run, if_neg top, call, spec_ok]
    refine ⟨lo, hi.trans (by decide), fun e => ⟨q, norm, ?_⟩⟩
    have rep : rate q (e+p.2.val) = t.val * 2 ^ (e-53) := by
      rw [eq, rate, show e+((-1)#i32).val-52 = e-53 by scalar_tac]
    obtain ⟨low, high, full⟩ := exact_grid e
    rw [preceding, rep]
    refine ⟨?_, high⟩
    by_cases small : t.val ≤ bit
    · rw [full small]
      exact sub_lt_self _ (zpow_pos (by norm_num) _)
    · obtain ⟨rfl, shift⟩ := fixed (lt_of_not_ge small).le
      rw [if_neg (ne_of_gt (lt_of_not_ge small)), shift,
        show e+((-1)#i32).val-52 = e-53 by scalar_tac, ← sub_one_mul]
      exact low
/-- info: 'Navier.StepSignificandCapture.difference_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms difference_spec

end Navier.StepSignificandCapture
