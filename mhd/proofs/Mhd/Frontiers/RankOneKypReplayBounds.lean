import Mhd.Frontiers.RankOneKypReplay
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Real semantics of the unsigned grid and signed differences used in the cover. -/

namespace Mhd.RankOneKypReplay

def Span.Holds (i : Span) (x : ℝ) : Prop := (i.lo : ℝ) ≤ x ∧ x ≤ (i.hi : ℝ)

def Signed.Holds (d : Signed) (x : ℝ) : Prop :=
  ∃ p n : ℝ, d.pos.Holds p ∧ d.neg.Holds n ∧ x = p - n

variable {i j : Span} {u v w : Signed} {x y z : ℝ}

theorem point (n : Nat) : (pt n).Holds n := ⟨le_rfl, le_rfl⟩

theorem Span.Holds.nonneg (h : i.Holds x) : 0 ≤ x :=
  le_trans (Nat.cast_nonneg _) h.1

theorem Span.Holds.add (hx : i.Holds x) (hy : j.Holds y) : (i.add j).Holds (x + y) := by
  simp only [Span.add, Holds, Nat.cast_add]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem Span.Holds.mul (hx : i.Holds x) (hy : j.Holds y) : (i.mul j).Holds (x * y) := by
  simp only [Span.mul, Holds, Nat.cast_mul]
  exact ⟨mul_le_mul hx.1 hy.1 (Nat.cast_nonneg _) hx.nonneg,
    mul_le_mul hx.2 hy.2 hy.nonneg (Nat.cast_nonneg _)⟩

theorem Span.Holds.scale (hx : i.Holds x) (n : Nat) : (i.scale n).Holds (x * n) :=
  hx.mul (point n)

theorem Span.Holds.sq (hx : i.Holds x) : i.sq.Holds (x ^ 2) := by
  rw [pow_two]
  exact hx.mul hx

private theorem cast_sub (l h : Nat) : ((l - h : Nat) : ℝ) = max ((l : ℝ) - h) 0 := by
  rcases le_total h l with hl | hl
  · rw [Nat.cast_sub hl, max_eq_left (sub_nonneg.mpr (by exact_mod_cast hl))]
  · rw [Nat.sub_eq_zero_of_le hl, Nat.cast_zero,
      max_eq_right (sub_nonpos.mpr (by exact_mod_cast hl))]

theorem Span.Holds.sub (hx : i.Holds x) (hy : j.Holds y) : (i.sub j).Holds (max (x - y) 0) := by
  simp only [Span.sub, Holds, cast_sub]
  exact ⟨max_le_max (sub_le_sub hx.1 hy.2) le_rfl, max_le_max (sub_le_sub hx.2 hy.1) le_rfl⟩

theorem difference (hx : i.Holds x) (hy : j.Holds y) : (Signed.mk i j).Holds (x - y) :=
  ⟨_, _, hx, hy, rfl⟩

theorem Span.Holds.lift (hx : i.Holds x) : (RankOneKypReplay.lift i).Holds x :=
  ⟨_, _, hx, point 0, by simp⟩

theorem Signed.Holds.add (hx : u.Holds x) (hy : v.Holds y) : (u.add v).Holds (x + y) := by
  obtain ⟨_, _, hp, hn, rfl⟩ := hx
  obtain ⟨_, _, hq, hm, rfl⟩ := hy
  exact ⟨_, _, hp.add hq, hn.add hm, by ring⟩

theorem Signed.Holds.sub (hx : u.Holds x) (hy : v.Holds y) : (u.sub v).Holds (x - y) := by
  obtain ⟨_, _, hp, hn, rfl⟩ := hx
  obtain ⟨_, _, hq, hm, rfl⟩ := hy
  exact ⟨_, _, hp.add hm, hn.add hq, by ring⟩

theorem Signed.Holds.plus (hx : u.Holds x) : u.plus.Holds (max x 0) := by
  obtain ⟨_, _, hp, hn, rfl⟩ := hx
  exact hp.sub hn

theorem Signed.Holds.minus (hx : u.Holds x) : u.minus.Holds (max (-x) 0) := by
  obtain ⟨_, _, hp, hn, rfl⟩ := hx
  rw [neg_sub]
  exact hn.sub hp

theorem Signed.Holds.sq (hx : u.Holds x) : u.sq.Holds (x ^ 2) := by
  unfold Signed.sq
  have h := hx.plus.sq.add hx.minus.sq
  rcases le_total 0 x with hp | hn
  · simpa only [max_eq_left hp, max_eq_right (neg_nonpos.mpr hp), zero_pow (by decide : 2 ≠ 0),
      add_zero] using h
  · simpa only [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn), zero_pow (by decide : 2 ≠ 0),
      zero_add, neg_sq] using h

theorem Signed.Holds.mul (hx : u.Holds x) (hy : j.Holds y) : (u.mul j).Holds (x * y) := by
  refine ⟨_, _, hx.plus.mul hy, hx.minus.mul hy, ?_⟩
  rcases le_total 0 x with hp | hn
  · rw [max_eq_left hp, max_eq_right (neg_nonpos.mpr hp), zero_mul, sub_zero]
  · rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn), zero_mul, neg_mul, sub_neg_eq_add, zero_add]

private theorem diagonal (hx : u.Holds x) (h : 0 ≤ x) :
    u.neg.lo ≤ u.pos.hi ∧ x ≤ (u.plus.hi : ℝ) := by
  refine ⟨?_, (le_max_left _ _).trans hx.plus.2⟩
  obtain ⟨_, _, hp, hn, rfl⟩ := hx
  exact_mod_cast hn.1.trans ((sub_nonneg.mp h).trans hp.2)

private theorem floor (hx : u.Holds x) (h : 0 ≤ x) : (u.plus.lo : ℝ) ≤ x := by
  simpa only [max_eq_left h] using hx.plus.1

theorem minor_false (hx : u.Holds x) (hy : v.Holds y) (hz : w.Holds z)
    {i' j' : Signed} {a b : ℝ} (ha : i'.Holds a) (hb : j'.Holds b)
    (h : 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ x * y - z ^ 2) (hx' : x ≤ a) (hy' : y ≤ b) :
    minor u v w i' j' = false := by
  obtain ⟨hu, hu'⟩ := diagonal hx h.1
  obtain ⟨hv, hv'⟩ := diagonal hy h.2.1
  obtain ⟨hi, hi'⟩ := diagonal ha (h.1.trans hx')
  obtain ⟨hj, hj'⟩ := diagonal hb (h.2.1.trans hy')
  have xu : x ≤ ((min u.plus.hi i'.plus.hi : Nat) : ℝ) := by
    rw [Nat.cast_min]
    exact le_min hu' (hx'.trans hi')
  have yu : y ≤ ((min v.plus.hi j'.plus.hi : Nat) : ℝ) := by
    rw [Nat.cast_min]
    exact le_min hv' (hy'.trans hj')
  have fu : u.plus.lo ≤ i'.plus.hi := by
    exact_mod_cast (floor hx h.1).trans (hx'.trans hi')
  have fv : v.plus.lo ≤ j'.plus.hi := by
    exact_mod_cast (floor hy h.2.1).trans (hy'.trans hj')
  have hd : w.sq.lo ≤ min u.plus.hi i'.plus.hi * min v.plus.hi j'.plus.hi := by
    exact_mod_cast hz.sq.1.trans ((sub_nonneg.mp h.2.2).trans
      (mul_le_mul xu yu h.2.1 (Nat.cast_nonneg _)))
  simp [minor, hu.not_gt, hv.not_gt, hi.not_gt, hj.not_gt, fu.not_gt, fv.not_gt, hd.not_gt]

end Mhd.RankOneKypReplay
