import Mhd.Generated.CoupledPairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Signed truncation followed by a single nearest-even correction. -/

namespace Mhd.CoupledRounding

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.CoupledPairing

set_option autoImplicit false

/-- Integer counts and errors refer to the same lattice spacing. -/
structure Cell (n d q e : ℤ) : Prop where
  error : e = |n - q * d|
  bound : 2 * e ≤ d
  tie : 2 * e = d → q % 2 = 0

private def select (q twice d : ℤ) : Adjustment :=
  if d < twice ∨ (q % 2 ≠ 0 ∧ twice = d) then .Raise
  else if twice < -d ∨ (q % 2 ≠ 0 ∧ twice = -d) then .Lower
  else .Keep

private theorem selection (q i v d neg : I128)
    (parity : i.val = q.val.tmod 2) (sign : neg.val = -d.val) :
    adjust (i != 0#i128) (decide (v > d)) (decide (v = d)) (decide (v < neg))
      (decide (v = neg)) = ok (select q.val v.val d.val) := by
  have even : i.val = 0 ↔ q.val % 2 = 0 := by
    rw [parity, ← Int.dvd_iff_tmod_eq_zero, Int.dvd_iff_emod_eq_zero]
  simp only [adjust, select, decide_eq_true_eq, bne_iff_ne, ne_eq, IScalar.eq_equiv,
    gt_iff_lt, IScalar.lt_equiv, sign, show (0#i128).val = 0 from rfl, even]
  split_ifs <;> grind

private theorem negate (x : I128) (hx : -(2^127) < x.val) :
    ∃ z : I128, -. x = ok z ∧ z.val = -x.val := by
  obtain ⟨z, hz, vz⟩ := spec_imp_exists (HNeg.hNeg.step x (by
    intro h
    rw [h, IScalar.min_IScalarTy_I128_eq, I128.min_eq] at hx
    omega))
  exact ⟨z, hz, vz⟩

theorem nearest_spec (n d : I128) (hn : |n.val| < 2^69)
    (hd : 0 < d.val) (small : d.val < 2^54) :
    ∃ q r : I128, nearest n d = ok (q,r) ∧ Cell n.val d.val q.val r.val := by
  obtain ⟨q, hq, vq⟩ := IScalar.div_spec (x := n) (y := d) hd.ne' (by omega)
  obtain ⟨r, hr, vr⟩ := spec_imp_exists (IScalar.rem_spec n hd.ne')
  have decomp : q.val * d.val + r.val = n.val := by
    rw [vq, vr, Int.tdiv_mul_add_tmod]
  have lo : -d.val < r.val := vr ▸ Int.lt_tmod_of_pos n.val hd
  have hi : r.val < d.val := vr ▸ Int.tmod_lt_of_pos n.val hd
  have mag : q.val.natAbs ≤ n.val.natAbs := by
    rw [vq, Int.natAbs_tdiv]
    exact Nat.div_le_self _ _
  have range := abs_lt.mp hn
  have two : (2#i128).val = 2 := rfl
  have one : (1#i128).val = 1 := rfl
  obtain ⟨v, hv, vv⟩ := spec_imp_exists (I128.mul_spec (x := 2#i128) (y := r)
    (by rw [two, I128.min_eq]; omega) (by rw [two, I128.max_eq]; omega))
  rw [two] at vv
  obtain ⟨i, ei, vi⟩ := spec_imp_exists (IScalar.rem_spec q (y := 2#i128) (by decide))
  obtain ⟨neg, en, vn⟩ := negate d (by omega)
  simp only [nearest, hq, hr, hv, ei, en, bind_tc_ok, selection q i v d neg vi vn, vv]
  by_cases up : d.val < 2 * r.val ∨ (q.val % 2 ≠ 0 ∧ 2 * r.val = d.val)
  · obtain ⟨a, ea, va⟩ := spec_imp_exists (I128.add_spec (x := q) (y := 1#i128)
      (by rw [one, I128.min_eq]; omega) (by rw [one, I128.max_eq]; omega))
    obtain ⟨b, eb, vb⟩ := spec_imp_exists (I128.sub_spec (x := d) (y := r)
      (by rw [I128.min_eq]; omega) (by rw [I128.max_eq]; omega))
    rw [one] at va
    refine ⟨a, b, by simp only [select, if_pos up, ea, eb, bind_tc_ok], ?_⟩
    rw [va, vb]
    constructor
    · rw [add_mul, one_mul, abs_of_neg (by omega)]
      omega
    · omega
    · omega
  by_cases down : 2 * r.val < -d.val ∨ (q.val % 2 ≠ 0 ∧ 2 * r.val = -d.val)
  · obtain ⟨a, ea, va⟩ := spec_imp_exists (I128.sub_spec (x := q) (y := 1#i128)
      (by rw [one, I128.min_eq]; omega) (by rw [one, I128.max_eq]; omega))
    obtain ⟨b, eb, vb⟩ := spec_imp_exists (I128.add_spec (x := d) (y := r)
      (by rw [I128.min_eq]; omega) (by rw [I128.max_eq]; omega))
    rw [one] at va
    refine ⟨a, b, by simp only [select, if_neg up, if_pos down, ea, eb, bind_tc_ok], ?_⟩
    rw [va, vb]
    constructor
    · rw [sub_mul, one_mul, abs_of_pos (by omega)]
      omega
    · omega
    · omega
  simp only [select, if_neg up, if_neg down]
  by_cases negative : r.val < 0
  · obtain ⟨z, ez, vz⟩ := negate r (by omega)
    refine ⟨q, z, by simp only [if_pos (show r < 0#i128 from negative), ez, bind_tc_ok], ?_⟩
    rw [vz]
    exact ⟨by rw [abs_of_neg (by omega)]; omega, by omega, by omega⟩
  exact ⟨q, r, if_neg (show ¬r < 0#i128 from negative),
    by rw [abs_of_nonneg (by omega)]; omega, by omega, by omega⟩

theorem Cell.scale {n d q e k : ℤ} (c : Cell n d q e) (hk : 0 < k) :
    Cell (n*k) (d*k) q (e*k) := by
  constructor
  · rw [← mul_assoc, ← sub_mul, abs_mul, abs_of_pos hk, c.error]
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right c.bound hk.le
  · rw [← mul_assoc]
    exact fun h => c.tie (mul_right_cancel₀ hk.ne' h)

/-- The positive half-tie selects 32768 and the negative one selects -32768. -/
def InRange (n d : ℤ) := -65537*d ≤ 2*n ∧ 2*n < 65535*d

private theorem interval {n d q e l h : ℤ} (c : Cell n d q e) (hd : 0 < d)
    (even : l % 2 = 0) (odd : h % 2 ≠ 0) :
    l ≤ q ∧ q ≤ h ↔ (2 * l - 1) * d ≤ 2 * n ∧ 2 * n < (2 * h + 1) * d := by
  have margin := abs_le.mp (le_of_eq c.error.symm)
  have bound := c.bound
  have tie := c.tie
  rw [sub_mul, add_mul, one_mul, mul_assoc, mul_assoc 2 h d]
  constructor
  · rintro ⟨lo, hi⟩
    have low := mul_le_mul_of_nonneg_right lo hd.le
    have high := mul_le_mul_of_nonneg_right hi hd.le
    rcases hi.eq_or_lt with last | lt
    · omega
    · have strict := mul_lt_mul_of_pos_right lt hd
      omega
  · rintro ⟨lo, hi⟩
    constructor
    · by_contra bad
      have low := mul_le_mul_of_nonneg_right (show q + 1 ≤ l by omega) hd.le
      rw [add_mul, one_mul] at low
      rcases (show q+1 ≤ l by omega).eq_or_lt with last | lt
      · omega
      · have strict := mul_lt_mul_of_pos_right lt hd
        rw [add_mul, one_mul] at strict
        omega
    · by_contra bad
      have high := mul_le_mul_of_nonneg_right (show h + 1 ≤ q by omega) hd.le
      rw [add_mul, one_mul] at high
      omega

theorem Cell.fits {n d q e : ℤ} (c : Cell n d q e) (hd : 0 < d) :
    -32768 ≤ q ∧ q ≤ 32767 ↔ InRange n d :=
  interval c hd (by decide) (by decide)

end Mhd.CoupledRounding
