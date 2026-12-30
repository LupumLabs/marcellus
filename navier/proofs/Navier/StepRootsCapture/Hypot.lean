import Navier.StepRootsCapture.Square
import Mathlib.Tactic.GCongr

/-! Directed hypotenuse. Rounding the low square on the integer lattice
does not alter a comparison with any squared integer candidate. -/

namespace Navier.StepRootsCapture

open Aeneas Aeneas.Std Result WP NavierStepRootsCapture
open Navier.StepReciprocalCapture
open Navier.StepSignificandCapture (digits preceding)

set_option autoImplicit false

private def lowSquare (n g : ℕ) : ℕ := (n*n - 1) / 2^(2*g) + 1

private theorem low_le (n g : ℕ) (pos : 0 < n) : lowSquare n g ≤ n*n := by
  have := Nat.div_le_self (n*n - 1) (2^(2*g))
  have := Nat.mul_pos pos pos
  unfold lowSquare
  omega

private theorem tiny (n g : ℕ) (small : n < 2*bit) (gap : 53 ≤ g) : lowSquare n g = 1 := by
  have hi := Nat.mul_lt_mul_of_lt_of_lt small small
  change n*n < 2 ^ 106 at hi
  have hh := hi.trans_le (Nat.pow_le_pow_right (by decide) (show 106 ≤ 2*g by omega))
  exact congrArg (· + 1) (Nat.div_eq_of_lt (show n*n - 1 < 2 ^ (2*g) by omega))

private theorem low_run (b : U128) (low : bit ≤ b.val) (high : b.val < 2*bit) (gap : U32) :
    ∃ l : U128,
      (if gap ≥ 53#u32 then ok 1#u128 else do
        let sq ← b * b
        let tail ← sq - 1#u128
        let k ← 2#u32 * gap
        let down ← tail >>> k
        down + 1#u128) = ok l ∧ l.val = lowSquare b.val gap.val := by
  by_cases large : gap ≥ 53#u32
  · rw [if_pos large, tiny _ _ high large]
    exact ⟨_, rfl, rfl⟩
  rw [if_neg large]
  have pos : 0 < b.val := lt_of_lt_of_le (by decide) low
  have size := Nat.mul_le_mul high.le high.le
  obtain ⟨sq, mul, hs⟩ := spec_imp_exists (U128.mul_spec (x := b) (y := b)
    (size.trans (by unfold bit; scalar_tac)))
  obtain ⟨tail, sub, ht, _⟩ := spec_imp_exists (U128.sub_spec (x := sq) (y := 1#u128)
    (by rw [hs]; exact Nat.mul_pos pos pos))
  obtain ⟨k, twice, hk⟩ := spec_imp_exists (U32.mul_spec (x := 2#u32) (y := gap) (by scalar_tac))
  obtain ⟨down, sh, hd, _⟩ := spec_imp_exists (U128.ShiftRight_spec tail k (by scalar_tac))
  change k.val = 2 * gap.val at hk
  change tail.val = sq.val - 1 at ht
  rw [Nat.shiftRight_eq_div_pow, ht, hs, hk] at hd
  have fits : down.val + 1 ≤ U128.max := by
    rw [hd]
    exact ((low_le _ gap.val pos).trans size).trans (by unfold bit; scalar_tac)
  obtain ⟨out, add, hv⟩ := spec_imp_exists (U128.add_spec (x := down) (y := 1#u128) fits)
  refine ⟨out, ?_, ?_⟩
  · simp only [mul, sub, twice, sh, add, bind_tc_ok]
  · rw [hv, hd]
    rfl

private theorem scaled_sum (a b : U64) (m n : ℕ) (ha : Normal a m) (hb : Normal b n)
    (gap : U32) (hint : U64) :
    ∃ z : U128, z.val = m^2 + lowSquare n gap.val ∧ bit^2 < z.val ∧ z.val < (3*bit)^2 ∧
      roots.hypot a b gap hint =
        (do let r ← roots.square z hint .Up; roots.pack r) := by
  obtain ⟨x, subx, hx⟩ := digits a m ha
  obtain ⟨y, suby, hy⟩ := digits b n hb
  obtain ⟨l, run, value⟩ := low_run (core.convert.num.FromU128U64.from y)
    (by rw [hy]; exact hb.low) (by rw [hy]; exact hb.high) gap
  rw [hy] at value
  have left := Nat.mul_le_mul ha.high.le ha.high.le
  have right := (low_le n gap.val (lt_of_lt_of_le (by decide) hb.low)).trans
    (Nat.mul_le_mul hb.high.le hb.high.le)
  obtain ⟨p, mul, hv⟩ := spec_imp_exists (U128.mul_spec
    (x := core.convert.num.FromU128U64.from x) (y := core.convert.num.FromU128U64.from x)
    (by rw [hx]; exact left.trans (by unfold bit; scalar_tac)))
  rw [hx] at hv
  obtain ⟨z, add, hz⟩ := spec_imp_exists (U128.add_spec (x := p) (y := l)
    (by rw [hv, value]; exact (Nat.add_le_add left right).trans (by unfold bit; scalar_tac)))
  rw [hv, value] at hz
  refine ⟨z, by rw [sq]; exact hz, ?_, ?_, ?_⟩
  · rw [hz, sq]
    exact lt_of_le_of_lt (Nat.mul_le_mul ha.low ha.low) (Nat.lt_add_of_pos_right (Nat.succ_pos _))
  · rw [hz]
    exact (Nat.add_le_add left right).trans_lt (by decide)
  · simp only [roots.hypot, bias, subx, suby, lift, run, mul, add, bind_tc_ok]

private theorem integer_cut (m n g r : ℕ) (pos : 0 < n) :
    m^2 + lowSquare n g ≤ r^2 ↔
      m^2 * 2^(2*g) + n^2 ≤ r^2 * 2^(2*g) := by
  have den : 0 < (2:ℕ)^(2*g) := by positivity
  rw [lowSquare, ← Nat.add_assoc, ← Nat.mul_add_div den, Nat.succ_le_iff, Nat.div_lt_iff_lt_mul den,
    mul_comm (2^(2*g)) (m^2), sq n]
  have := Nat.mul_pos pos pos
  omega

theorem comparison (m n g r : ℕ) (pos : 0 < n) (e : ℤ) :
    m^2 + lowSquare n g ≤ r^2 ↔
    rate m e ^ 2 + rate n (e-g) ^ 2 ≤ rate r e ^ 2 := by
  have nz := (show (2:ℝ) ≠ 0 by norm_num)
  have shift : rate n (e-g) = ((n:ℝ) / 2^g) * 2 ^ (e-52) := by
    rw [rate, show e - g - 52 = e - 52 - g by omega, zpow_sub₀ nz, zpow_natCast]
    ring
  rw [integer_cut _ _ _ _ pos, shift, rate, rate, mul_pow, mul_pow, mul_pow (r : ℝ),
    ← add_mul, mul_le_mul_iff_left₀ (pow_pos (zpow_pos (by norm_num : (0:ℝ) < 2) _) _),
    div_pow, ← mul_div_cancel_right₀ ((m:ℝ)^2) (show 0 < ((2:ℝ)^g)^2 by positivity).ne',
    ← add_div, div_le_iff₀ (by positivity), ← pow_mul, mul_comm g 2]
  exact_mod_cast Iff.rfl
private theorem prior (m q : ℕ) (e k : ℤ) (large : bit < m)
    (grid : (q = m ∧ k = 0) ∨ (q = (m+1)/2 ∧ k = 1 ∧ 2*bit ≤ m)) :
    0 ≤ preceding q (e+k) ∧ preceding q (e+k) ≤ rate (m-1) e := by
  have pow := zpow_pos (by norm_num : (0:ℝ) < 2) (e-52)
  have pos : 1 ≤ m := by omega
  have scaled (u : ℝ) (bot : 0 ≤ u) (top : u ≤ m - (1:ℝ)) :
      0 ≤ u * 2 ^ (e-52) ∧ u * 2 ^ (e-52) ≤ rate (m-1) e := by
    rw [rate, Nat.cast_sub pos, Nat.cast_one]
    exact ⟨mul_nonneg bot pow.le, mul_le_mul_of_nonneg_right top pow.le⟩
  rcases grid with ⟨rfl, rfl⟩ | ⟨eq, rfl, hi⟩
  · rw [add_zero, preceding, if_neg large.ne', rate, ← sub_one_mul]
    exact scaled _ (sub_nonneg.mpr (by exact_mod_cast pos)) le_rfl
  have nz := show (2:ℝ) ≠ 0 by norm_num
  have rep : rate q (e+1) = 2*q * 2 ^ (e-52) := by
    rw [rate, show e+1-52 = e-52+1 by omega, zpow_add₀ nz, zpow_one]
    ring
  rw [preceding, rep]
  by_cases edge : q = bit
  · rw [if_pos edge, show e+1-53 = e-52 by omega, ← sub_one_mul]
    apply scaled
    · exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ 2*q by unfold bit at *; omega))
    · exact sub_le_sub (by exact_mod_cast (show 2*q ≤ m by omega)) le_rfl
  · rw [if_neg edge, show e+1-52 = e-52+1 by omega, zpow_add₀ nz, zpow_one,
      mul_comm (2 ^ (e-52) : ℝ) 2, ← sub_mul]
    apply scaled
    · exact sub_nonneg.mpr (by exact_mod_cast (show 2 ≤ 2*q by unfold bit at *; omega))
    · have bound : 2 * (q:ℝ) ≤ m + (1:ℝ) := by exact_mod_cast (show 2*q ≤ m+1 by omega)
      linarith
/-- Least normalized upper bound on the exact Euclidean norm for
every pair of positive components, including the widest exponent gap. -/
theorem hypot_spec (a b : U64) (m n : ℕ) (ha : Normal a m) (hb : Normal b n)
    (gap : U32) (hint : U64) :
    roots.hypot a b gap hint ⦃ p => 0 ≤ p.2.val ∧ p.2.val ≤ 1 ∧
      ∃ q, Normal p.1 q ∧ ∀ e : ℤ,
        preceding q (e+p.2.val) ^ 2 < rate m e ^ 2 + rate n (e-gap.val) ^ 2 ∧
        rate m e ^ 2 + rate n (e-gap.val) ^ 2 ≤ rate q (e+p.2.val) ^ 2 ⦄ := by
  obtain ⟨z, val, lo, hi, eval⟩ := scaled_sum a b m n ha hb gap hint
  obtain ⟨r, run, left, right, adj⟩ := spec_imp_exists
    (square_spec .Up z hint lo.le hi)
  obtain ⟨p, pack, low, high, q, norm, grid, represents⟩ := spec_imp_exists
    (pack_spec r left right)
  simp only [eval, run, bind_tc_ok, pack, spec_ok]
  have large : bit < r.val := lt_of_not_ge fun h =>
    (Nat.pow_le_pow_left h 2).not_gt (lo.trans_le adj.2)
  refine ⟨low, high, q, norm, fun e => ?_⟩
  have pos : 0 < n := lt_of_lt_of_le (by decide) hb.low
  obtain ⟨nonneg, prev⟩ := prior r.val q e p.2.val large grid
  have up : m^2 + lowSquare n gap.val ≤ r.val^2 := val ▸ adj.2
  have down : (r.val - 1)^2 < m^2 + lowSquare n gap.val := val ▸ adj.1
  have input := (comparison m n gap.val r.val pos e).mp up
  have missed := mt (comparison m n gap.val (r.val-1) pos e).mpr down.not_ge
  have rp : 0 ≤ rate r.val e := mul_nonneg (by positivity) (zpow_pos (by norm_num) _).le
  exact ⟨lt_of_le_of_lt (pow_le_pow_left₀ nonneg prev 2) (lt_of_not_ge missed),
    input.trans (pow_le_pow_left₀ rp (represents e).1 2)⟩

/-- info: 'Navier.StepRootsCapture.comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms comparison

/-- info: 'Navier.StepRootsCapture.hypot_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hypot_spec

end Navier.StepRootsCapture
