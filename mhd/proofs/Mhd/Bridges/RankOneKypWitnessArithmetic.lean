import Mhd.Bridges.RankOneKypScalarArithmetic
import Mhd.Generated.RankOneKypWitness
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Scalar error bounds for the extracted rank-one KYP witness checker. -/

namespace Mhd.RankOneKypWitnessArithmetic

open Aeneas Aeneas.Std Result WP
open Mhd.Generated.RankOneKypWitness.grid_witness.kernel

set_option autoImplicit false

private theorem div_val {x y z : I128} (hy : 0 < y.val) (h : x / y = ok z) :
    z.val = x.val.tdiv y.val := by
  obtain ⟨z', hr, hv⟩ := IScalar.div_spec (x := x) (y := y) hy.ne' (by omega)
  rw [h] at hr
  cases hr
  exact hv

private theorem rem_val {x y z : I128} (hy : 0 < y.val) (h : x % y = ok z) :
    z.val = x.val.tmod y.val := by
  obtain ⟨z', hr, hv⟩ := spec_imp_exists (IScalar.rem_spec x (y := y) hy.ne')
  rw [h] at hr
  cases hr
  exact hv

private def Division (n d : ℤ) (out : I128 × I128) : Prop :=
  out.1.val * d + out.2.val = n ∧ 0 ≤ out.2.val ∧ out.2.val < d

private theorem Division.bounds {n d : ℤ} {out : I128 × I128} (h : Division n d out) :
    out.1.val * d ≤ n ∧ n < (out.1.val + 1) * d := by
  obtain ⟨heq, hlo, hhi⟩ := h
  rw [add_mul, one_mul]
  omega

private theorem floor_parts_inv {n d : I128} {out : I128 × I128}
    (hd : 0 < d.val) (h : floor_parts n d = ok out) : Division n.val d.val out := by
  unfold floor_parts at h
  obtain ⟨q, hq, h⟩ := bind_eq_ok h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  have hqv := div_val hd hq
  have hrv := rem_val hd hr
  have hdecomp : q.val * d.val + r.val = n.val := by
    rw [hqv, hrv, Int.tdiv_mul_add_tmod]
  have hlo : -d.val < r.val := hrv ▸ Int.lt_tmod_of_pos n.val hd
  have hhi : r.val < d.val := hrv ▸ Int.tmod_lt_of_pos n.val hd
  split at h
  · rename_i hneg
    change r.val < 0 at hneg
    obtain ⟨q', hq', h⟩ := bind_eq_ok h
    obtain ⟨r', hr', h⟩ := bind_eq_ok h
    cases h
    have hq'v : q'.val = q.val - 1 := sub_val hq'
    have hr'v := add_val hr'
    change q'.val * d.val + r'.val = n.val ∧ 0 ≤ r'.val ∧ r'.val < d.val
    rw [hq'v, hr'v, sub_mul, one_mul]
    omega
  · rename_i hnonneg
    change ¬ r.val < 0 at hnonneg
    cases h
    exact ⟨hdecomp, le_of_not_gt hnonneg, hhi⟩

private theorem floor_step_inv {n : ℤ} {d q r : I128} {out : I128 × I128}
    (hd : 0 < d.val) (hin : Division n d.val (q, r))
    (h : floor_step q r d = ok out) : Division (16 * n) d.val out := by
  unfold floor_step at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  obtain ⟨q16, hq16, h⟩ := bind_eq_ok h
  obtain ⟨t, ht, h⟩ := bind_eq_ok h
  obtain ⟨q', hq', h⟩ := bind_eq_ok h
  obtain ⟨r', hr', h⟩ := bind_eq_ok h
  cases h
  have hsv : s.val = 16 * r.val := mul_val hs
  have hq16v : q16.val = 16 * q.val := mul_val hq16
  have htv := div_val hd ht
  have hq'v := add_val hq'
  have hr'v := rem_val hd hr'
  have hdecomp : t.val * d.val + r'.val = s.val := by
    rw [htv, hr'v, Int.tdiv_mul_add_tmod]
  have hs0 : 0 ≤ s.val := by rw [hsv]; exact mul_nonneg (by decide) hin.2.1
  refine ⟨?_, hr'v ▸ Int.tmod_nonneg _ hs0, hr'v ▸ Int.tmod_lt_of_pos _ hd⟩
  change q'.val * d.val + r'.val = 16 * n
  calc
    q'.val * d.val + r'.val = 16 * (q.val * d.val) + (t.val * d.val + r'.val) := by
      rw [hq'v, hq16v]
      ring
    _ = 16 * (q.val * d.val + r.val) := by rw [hdecomp, hsv, mul_add]
    _ = 16 * n := by rw [hin.1]

/-- A successful extraction computes the lower endpoint of a single dyadic interval. -/
theorem floor_scaled_spec {n d floor : I128} (hd : 0 < d.val)
    (h : floor_scaled n d = ok floor) :
    floor.val * d.val ≤ 268435456 * n.val ∧
      268435456 * n.val < (floor.val + 1) * d.val := by
  unfold floor_scaled at h
  obtain ⟨⟨q, r⟩, hparts, h⟩ := bind_eq_ok h
  have h0 := floor_parts_inv hd hparts
  obtain ⟨⟨q1, r1⟩, hs1, h⟩ := bind_eq_ok h
  have h1 := floor_step_inv hd h0 hs1
  obtain ⟨⟨q2, r2⟩, hs2, h⟩ := bind_eq_ok h
  have h2 := floor_step_inv hd h1 hs2
  obtain ⟨⟨q3, r3⟩, hs3, h⟩ := bind_eq_ok h
  have h3 := floor_step_inv hd h2 hs3
  obtain ⟨⟨q4, r4⟩, hs4, h⟩ := bind_eq_ok h
  have h4 := floor_step_inv hd h3 hs4
  obtain ⟨⟨q5, r5⟩, hs5, h⟩ := bind_eq_ok h
  have h5 := floor_step_inv hd h4 hs5
  obtain ⟨⟨q6, r6⟩, hs6, h⟩ := bind_eq_ok h
  have h6 := floor_step_inv hd h5 hs6
  obtain ⟨⟨q7, r7⟩, hs7, h⟩ := bind_eq_ok h
  cases h
  have hfinal := (floor_step_inv hd h6 hs7).bounds
  change floor.val * d.val ≤ _ ∧ _ < (floor.val + 1) * d.val at hfinal
  norm_num [← mul_assoc] at hfinal ⊢
  exact hfinal

/-- The same dyadic enclosure after coercing the represented rational to the reals. -/
theorem floor_scaled_real {n d floor : I128} (hd : 0 < d.val)
    (h : floor_scaled n d = ok floor) :
    (floor.val : ℝ) ≤ 268435456 * ((n.val : ℝ) / (d.val : ℝ)) ∧
      268435456 * ((n.val : ℝ) / (d.val : ℝ)) < (floor.val : ℝ) + 1 := by
  obtain ⟨hlo, hhi⟩ := floor_scaled_spec hd h
  have hdR : 0 < (d.val : ℝ) := by exact_mod_cast hd
  rw [← mul_div_assoc]
  constructor
  · apply (le_div_iff₀ hdR).2
    exact_mod_cast hlo
  · apply (div_lt_iff₀ hdR).2
    exact_mod_cast hhi

/-- The real dot product of the two stored numerator rows. -/
def rowDot (row col : Row4) : ℝ :=
  (row.x0.val : ℝ) * col.x0.val + (row.x1.val : ℝ) * col.x1.val +
    (row.x2.val : ℝ) * col.x2.val + (row.x3.val : ℝ) * col.x3.val

private theorem dot_val {row col : Row4} {out : I128} (h : dot row col = ok out) :
    (out.val : ℝ) = rowDot row col := by
  unfold dot at h
  obtain ⟨_, hx0, h⟩ := bind_eq_ok h
  obtain ⟨_, hx1, h⟩ := bind_eq_ok h
  obtain ⟨_, hsum1, h⟩ := bind_eq_ok h
  obtain ⟨_, hx2, h⟩ := bind_eq_ok h
  obtain ⟨_, hsum2, h⟩ := bind_eq_ok h
  obtain ⟨_, hx3, h⟩ := bind_eq_ok h
  simp only [rowDot, add_val h, add_val hsum2, add_val hsum1, mul_val hx0, mul_val hx1,
    mul_val hx2, mul_val hx3, Int.cast_add, Int.cast_mul]

/-- The four rational terms of a pencil entry whose integer floors are added to its offset. -/
noncomputable def pencilRational (f : PencilCoefficients) (row col : PencilRow) : ℝ :=
  (f.c_num.val : ℝ) * (-rowDot row.u col.s - rowDot row.s col.u) / f.c_den.val +
  (-3 : ℝ) * ((row.q2.val : ℝ) * col.q2.val + (row.q3.val : ℝ) * col.q3.val) / f.q_den.val +
  -(f.t_gap.val : ℝ) * ((row.u.x0.val : ℝ) * col.u.x0.val + (row.u.x1.val : ℝ) * col.u.x1.val) /
    f.u_den.val +
  -(f.t_gap.val : ℝ) * ((row.b2.val : ℝ) * col.b2.val + (row.b3.val : ℝ) * col.b3.val) /
    f.b_den.val

/-- The sum of the four signed floors encloses its exact rational sum within four grid units. -/
theorem pencil_entry_spec {f : PencilCoefficients} {row col : PencilRow} {offset grid : I128}
    (hc : 0 < f.c_den.val) (hq : 0 < f.q_den.val) (hu : 0 < f.u_den.val)
    (hb : 0 < f.b_den.val) (h : pencil_entry f row col offset = ok grid) :
    (grid.val : ℝ) - offset.val ≤ 268435456 * pencilRational f row col ∧
      268435456 * pencilRational f row col ≤ (grid.val : ℝ) - offset.val + 4 := by
  unfold pencil_entry at h
  obtain ⟨_, hdotUS, h⟩ := bind_eq_ok h
  obtain ⟨_, hnegUS, h⟩ := bind_eq_ok h
  obtain ⟨_, hdotSU, h⟩ := bind_eq_ok h
  obtain ⟨_, hcomm, h⟩ := bind_eq_ok h
  obtain ⟨_, hq2, h⟩ := bind_eq_ok h
  obtain ⟨_, hq3, h⟩ := bind_eq_ok h
  obtain ⟨_, hqGram, h⟩ := bind_eq_ok h
  obtain ⟨_, hu0, h⟩ := bind_eq_ok h
  obtain ⟨_, hu1, h⟩ := bind_eq_ok h
  obtain ⟨_, huGram, h⟩ := bind_eq_ok h
  obtain ⟨_, hb2, h⟩ := bind_eq_ok h
  obtain ⟨_, hb3, h⟩ := bind_eq_ok h
  obtain ⟨_, hbGram, h⟩ := bind_eq_ok h
  obtain ⟨_, hcNum, h⟩ := bind_eq_ok h
  obtain ⟨cFloor, hcFloor, h⟩ := bind_eq_ok h
  obtain ⟨_, hcOffset, h⟩ := bind_eq_ok h
  obtain ⟨_, hqNum, h⟩ := bind_eq_ok h
  obtain ⟨qFloor, hqFloor, h⟩ := bind_eq_ok h
  obtain ⟨_, hqOffset, h⟩ := bind_eq_ok h
  obtain ⟨_, hnegGap, h⟩ := bind_eq_ok h
  obtain ⟨_, huNum, h⟩ := bind_eq_ok h
  obtain ⟨uFloor, huFloor, h⟩ := bind_eq_ok h
  obtain ⟨_, huOffset, h⟩ := bind_eq_ok h
  obtain ⟨_, hbNum, h⟩ := bind_eq_ok h
  obtain ⟨bFloor, hbFloor, h⟩ := bind_eq_ok h
  have hcBounds := floor_scaled_real hc hcFloor
  simp only [mul_val hcNum, sub_val hcomm, neg_val hnegUS, Int.cast_mul, Int.cast_sub,
    Int.cast_neg, dot_val hdotUS, dot_val hdotSU] at hcBounds
  have hqBounds := floor_scaled_real hq hqFloor
  simp only [mul_val hqNum, add_val hqGram, mul_val hq2, mul_val hq3, Int.cast_mul,
    Int.cast_add, show ((-3)#i128).val = -3 by rfl, Int.cast_neg, Int.cast_ofNat] at hqBounds
  have huBounds := floor_scaled_real hu huFloor
  simp only [mul_val huNum, neg_val hnegGap, add_val huGram, mul_val hu0, mul_val hu1,
    Int.cast_mul, Int.cast_neg, Int.cast_add] at huBounds
  have hbBounds := floor_scaled_real hb hbFloor
  simp only [mul_val hbNum, neg_val hnegGap, add_val hbGram, mul_val hb2, mul_val hb3,
    Int.cast_mul, Int.cast_neg, Int.cast_add] at hbBounds
  have hgrid : (grid.val : ℝ) - offset.val = (cFloor.val : ℝ) + qFloor.val + uFloor.val +
      bFloor.val := by
    simp only [add_val h, add_val huOffset, add_val hqOffset, add_val hcOffset, Int.cast_add]
    ring
  rw [hgrid, pencilRational]
  constructor
  · linarith only [hcBounds.1, hqBounds.1, huBounds.1, hbBounds.1]
  · linarith only [hcBounds.2, hqBounds.2, huBounds.2, hbBounds.2]

/-- Error of a storage entry measured in grid units after removing its integer shift. -/
def StorageEntryError (u d sign : I128) (shift : ℤ) (grid : I128) : Prop :=
  |(grid.val : ℝ) - (shift : ℝ) - 268435456 * ((sign.val : ℝ) * u.val / d.val)| ≤ 1

/-- The storage grid uses a common signed ratio and shifts only the diagonal. -/
structure StorageGridSpec (u grid : Symmetric4) (d sign diagonal : I128) : Prop where
  a00 : StorageEntryError u.a00 d sign diagonal.val grid.a00
  a01 : StorageEntryError u.a01 d sign 0 grid.a01
  a02 : StorageEntryError u.a02 d sign 0 grid.a02
  a03 : StorageEntryError u.a03 d sign 0 grid.a03
  a11 : StorageEntryError u.a11 d sign diagonal.val grid.a11
  a12 : StorageEntryError u.a12 d sign 0 grid.a12
  a13 : StorageEntryError u.a13 d sign 0 grid.a13
  a22 : StorageEntryError u.a22 d sign diagonal.val grid.a22
  a23 : StorageEntryError u.a23 d sign 0 grid.a23
  a33 : StorageEntryError u.a33 d sign diagonal.val grid.a33

private theorem storage_entry_spec {d sign u n rounded grid : I128} {shift : ℤ}
    (hd : 0 < d.val) (hmul : sign * u = ok n) (hfloor : floor_scaled n d = ok rounded)
    (hshift : grid.val = rounded.val + shift) : StorageEntryError u d sign shift grid := by
  have h := floor_scaled_real hd hfloor
  rw [mul_val hmul, Int.cast_mul] at h
  rw [StorageEntryError, hshift, Int.cast_add, add_sub_cancel_right, abs_le]
  exact ⟨by linarith only [h.2], by linarith only [h.1]⟩

/-- Every entry of the extracted storage grid lies within one unit of its exact scaled ratio
after removing the integer diagonal shift. -/
theorem storage_grid_spec {u grid : Symmetric4} {d sign diagonal : I128}
    (hd : 0 < d.val) (h : storage_grid u d sign diagonal = ok grid) :
    StorageGridSpec u grid d sign diagonal := by
  unfold storage_grid at h
  obtain ⟨_, hmul00, h⟩ := bind_eq_ok h
  obtain ⟨_, hfloor00, h⟩ := bind_eq_ok h
  obtain ⟨_, hshift00, h⟩ := bind_eq_ok h
  obtain ⟨_, hmul01, h⟩ := bind_eq_ok h
  obtain ⟨_, hfloor01, h⟩ := bind_eq_ok h
  obtain ⟨_, hmul02, h⟩ := bind_eq_ok h
  obtain ⟨_, hfloor02, h⟩ := bind_eq_ok h
  obtain ⟨_, hmul03, h⟩ := bind_eq_ok h
  obtain ⟨_, hfloor03, h⟩ := bind_eq_ok h
  obtain ⟨_, hmul11, h⟩ := bind_eq_ok h
  obtain ⟨_, hfloor11, h⟩ := bind_eq_ok h
  obtain ⟨_, hshift11, h⟩ := bind_eq_ok h
  obtain ⟨_, hmul12, h⟩ := bind_eq_ok h
  obtain ⟨_, hfloor12, h⟩ := bind_eq_ok h
  obtain ⟨_, hmul13, h⟩ := bind_eq_ok h
  obtain ⟨_, hfloor13, h⟩ := bind_eq_ok h
  obtain ⟨_, hmul22, h⟩ := bind_eq_ok h
  obtain ⟨_, hfloor22, h⟩ := bind_eq_ok h
  obtain ⟨_, hshift22, h⟩ := bind_eq_ok h
  obtain ⟨_, hmul23, h⟩ := bind_eq_ok h
  obtain ⟨_, hfloor23, h⟩ := bind_eq_ok h
  obtain ⟨_, hmul33, h⟩ := bind_eq_ok h
  obtain ⟨_, hfloor33, h⟩ := bind_eq_ok h
  obtain ⟨_, hshift33, h⟩ := bind_eq_ok h
  cases h
  exact ⟨storage_entry_spec hd hmul00 hfloor00 (add_val hshift00),
    storage_entry_spec hd hmul01 hfloor01 (by simp),
    storage_entry_spec hd hmul02 hfloor02 (by simp),
    storage_entry_spec hd hmul03 hfloor03 (by simp),
    storage_entry_spec hd hmul11 hfloor11 (add_val hshift11),
    storage_entry_spec hd hmul12 hfloor12 (by simp),
    storage_entry_spec hd hmul13 hfloor13 (by simp),
    storage_entry_spec hd hmul22 hfloor22 (add_val hshift22),
    storage_entry_spec hd hmul23 hfloor23 (by simp),
    storage_entry_spec hd hmul33 hfloor33 (add_val hshift33)⟩

end Mhd.RankOneKypWitnessArithmetic
