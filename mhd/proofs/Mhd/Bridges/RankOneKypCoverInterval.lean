import Mhd.Generated.RankOneKypCover
import Mhd.Bridges.RankOneKypScalarArithmetic
import Mathlib.Data.Real.Basic

/-! Successful signed interval operations enclose all real inputs, including shared faces. -/

namespace Mhd.RankOneKypCover

open Aeneas Aeneas.Std Result
open Mhd.Generated.RankOneKypCover.terminal_cover kernel
open RankOneKypWitnessArithmetic (bind_eq_ok)

set_option autoImplicit false

open RankOneKypWitnessArithmetic (add_val sub_val mul_val)

def Contains (s : Span) (x : ℝ) : Prop :=
  (s.lo.val : ℝ) ≤ 10000 * x ∧ 10000 * x ≤ (s.hi.val : ℝ)

def Holds (i : Interval) (x : ℝ) : Prop :=
  (i.lo.val : ℝ) ≤ x ∧ x ≤ (i.hi.val : ℝ)

private theorem widen (x : I16) : (IScalar.cast .I128 x).val = x.val := by
  exact IScalar.cast_inBounds_spec .I128 x (by scalar_tac)

variable {i j k : Interval} {x y : ℝ} {n : I128}

theorem Contains.wide {s : Span} (hx : Contains s x) (h : kernel.wide s = ok i) :
    Holds i (10000 * x) := by
  simp [kernel.wide, lift] at h
  subst i
  simpa only [Holds, widen, Contains] using hx

theorem point_holds (h : point n = ok i) : Holds i (n.val : ℝ) := by
  cases h
  exact ⟨le_rfl, le_rfl⟩

theorem Holds.add (hx : Holds i x) (hy : Holds j y) (h : kernel.add i j = ok k) :
    Holds k (x + y) := by
  unfold kernel.add at h
  obtain ⟨_, hl, h⟩ := bind_eq_ok h
  obtain ⟨_, hu, h⟩ := bind_eq_ok h
  cases h
  simp only [Holds, add_val hl, add_val hu, Int.cast_add]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem Holds.sub (hx : Holds i x) (hy : Holds j y) (h : kernel.sub i j = ok k) :
    Holds k (x - y) := by
  unfold kernel.sub at h
  obtain ⟨_, hl, h⟩ := bind_eq_ok h
  obtain ⟨_, hu, h⟩ := bind_eq_ok h
  cases h
  simp only [Holds, sub_val hl, sub_val hu, Int.cast_sub]
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

private theorem lower {a b c : I128} (h : kernel.min a b = ok c) :
    c.val ≤ a.val ∧ c.val ≤ b.val := by
  unfold kernel.min at h
  split at h <;> cases h
  · exact ⟨le_rfl, le_of_lt (by assumption : a < b)⟩
  · exact ⟨le_of_not_gt (by assumption : ¬ a < b), le_rfl⟩

private theorem upper {a b c : I128} (h : kernel.max a b = ok c) :
    a.val ≤ c.val ∧ b.val ≤ c.val := by
  unfold kernel.max at h
  split at h <;> cases h
  · exact ⟨le_rfl, le_of_lt (by assumption : a > b)⟩
  · exact ⟨le_of_not_gt (by assumption : ¬ a > b), le_rfl⟩

private theorem between {l u : ℝ} (hx : l ≤ x ∧ x ≤ u)
    (hl : Holds k (l * y)) (hu : Holds k (u * y)) : Holds k (x * y) := by
  rcases le_total 0 y with hy | hy
  · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_right hx.1 hy),
      (mul_le_mul_of_nonneg_right hx.2 hy).trans hu.2⟩
  · exact ⟨hu.1.trans (mul_le_mul_of_nonpos_right hx.2 hy),
      (mul_le_mul_of_nonpos_right hx.1 hy).trans hl.2⟩

private theorem corner {a b c : I128} (h : a * b = ok c)
    (hl : k.lo.val ≤ c.val) (hu : c.val ≤ k.hi.val) :
    Holds k ((a.val : ℝ) * b.val) := by
  rw [← Int.cast_mul, ← mul_val h]
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

theorem Holds.mul (hx : Holds i x) (hy : Holds j y) (h : kernel.mul i j = ok k) :
    Holds k (x * y) := by
  unfold kernel.mul at h
  obtain ⟨_, ll, h⟩ := bind_eq_ok h
  obtain ⟨_, lh, h⟩ := bind_eq_ok h
  obtain ⟨_, hl, h⟩ := bind_eq_ok h
  obtain ⟨_, hh, h⟩ := bind_eq_ok h
  obtain ⟨_, la, h⟩ := bind_eq_ok h
  obtain ⟨_, lb, h⟩ := bind_eq_ok h
  obtain ⟨_, lo, h⟩ := bind_eq_ok h
  obtain ⟨_, ua, h⟩ := bind_eq_ok h
  obtain ⟨_, ub, h⟩ := bind_eq_ok h
  obtain ⟨_, hi, h⟩ := bind_eq_ok h
  cases h
  apply between hx
  · rw [mul_comm]
    apply between hy <;> rw [mul_comm]
    · exact corner ll ((lower lo).1.trans (lower la).1) ((upper ua).1.trans (upper hi).1)
    · exact corner lh ((lower lo).1.trans (lower la).2) ((upper ua).2.trans (upper hi).1)
  · rw [mul_comm]
    apply between hy <;> rw [mul_comm]
    · exact corner hl ((lower lo).2.trans (lower lb).1) ((upper ub).1.trans (upper hi).2)
    · exact corner hh ((lower lo).2.trans (lower lb).2) ((upper ub).2.trans (upper hi).2)

theorem Holds.scale (hx : Holds i x) (h : kernel.scale n i = ok k) :
    Holds k ((n.val : ℝ) * x) := by
  unfold kernel.scale at h
  obtain ⟨_, hp, h⟩ := bind_eq_ok h
  exact (point_holds hp).mul hx h

theorem Holds.limit (hx : Holds i x) (hy : Holds j y) (hp : 0 ≤ x) (hu : x ≤ y)
    (h : kernel.limit i j = ok k) : Holds k x := by
  unfold kernel.limit at h
  obtain ⟨_, hl, h⟩ := bind_eq_ok h
  obtain ⟨_, hh, h⟩ := bind_eq_ok h
  cases h
  constructor
  · unfold kernel.max at hl
    split at hl <;> cases hl
    · simpa using hp
    · exact hx.1
  · unfold kernel.min at hh
    split at hh <;> cases hh
    · exact hx.2
    · exact hu.trans hy.2

theorem Holds.nonempty (hx : Holds i x) (h : i.hi < i.lo) : False := by
  have : (i.hi.val : ℝ) < i.lo.val := by exact_mod_cast (show i.hi.val < i.lo.val from h)
  exact (not_lt_of_ge (hx.1.trans hx.2)) this

private theorem Holds.nonnegative (hx : Holds i x) (hp : 0 ≤ x) (hn : i.hi < 0#i128) :
    False := by
  have hu : (i.hi.val : ℝ) < 0 := by exact_mod_cast (show i.hi.val < 0 from hn)
  exact (not_lt_of_ge (hp.trans hx.2)) hu

theorem minor_sound {z : ℝ} (hx : Holds i x) (hy : Holds j y) (hz : Holds k z)
    (hpsd : 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ x * y - z ^ 2)
    (h : negative_minor ⟨i, j, k⟩ = ok true) : False := by
  unfold negative_minor at h
  split at h
  · exact hx.nonnegative hpsd.1 (by assumption)
  split at h
  · exact hy.nonnegative hpsd.2.1 (by assumption)
  obtain ⟨_, hxy, h⟩ := bind_eq_ok h
  obtain ⟨_, hzz, h⟩ := bind_eq_ok h
  obtain ⟨_, hd, h⟩ := bind_eq_ok h
  exact ((hx.mul hy hxy).sub (hz.mul hz hzz) hd).nonnegative
    (by simpa only [sq] using hpsd.2.2) (of_decide_eq_true (Result.ok.inj h))

end Mhd.RankOneKypCover
