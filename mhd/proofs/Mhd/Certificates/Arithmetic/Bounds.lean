import Mathlib.Data.Real.Basic

/-! Closed enclosures with explicit endpoint obligations for signed arithmetic. -/

namespace Mhd.Certificates

structure Bounds (x a b : ℝ) : Prop where
  lo : a ≤ x
  hi : x ≤ b

namespace Bounds

variable {x a b y c d l u m : ℝ}

theorem lit (a : ℝ) : Bounds a a a := ⟨le_rfl, le_rfl⟩

theorem widen (h : Bounds x a b) (hl : l ≤ a) (hu : b ≤ u) : Bounds x l u :=
  ⟨hl.trans h.lo, h.hi.trans hu⟩

theorem add (h : Bounds x a b) (k : Bounds y c d) : Bounds (x + y) (a + c) (b + d) :=
  ⟨add_le_add h.lo k.lo, add_le_add h.hi k.hi⟩

theorem sub (h : Bounds x a b) (k : Bounds y c d) : Bounds (x - y) (a - d) (b - c) :=
  ⟨sub_le_sub h.lo k.hi, sub_le_sub h.hi k.lo⟩

theorem neg (h : Bounds x a b) : Bounds (-x) (-b) (-a) :=
  ⟨neg_le_neg h.hi, neg_le_neg h.lo⟩

private theorem scale (h : Bounds x a b) (t : ℝ)
    (ha : Bounds (t * a) l u) (hb : Bounds (t * b) l u) : Bounds (t * x) l u := by
  rcases le_total 0 t with ht | ht
  · exact ⟨ha.lo.trans (mul_le_mul_of_nonneg_left h.lo ht),
      (mul_le_mul_of_nonneg_left h.hi ht).trans hb.hi⟩
  · exact ⟨hb.lo.trans (mul_le_mul_of_nonpos_left h.hi ht),
      (mul_le_mul_of_nonpos_left h.lo ht).trans ha.hi⟩

theorem mul (h : Bounds x a b) (k : Bounds y c d)
    (lac : l ≤ a*c) (lad : l ≤ a*d) (lbc : l ≤ b*c) (lbd : l ≤ b*d)
    (uac : a*c ≤ u) (uad : a*d ≤ u) (ubc : b*c ≤ u) (ubd : b*d ≤ u) :
    Bounds (x*y) l u := by
  rw [mul_comm]
  apply h.scale
  · rw [mul_comm]
    exact k.scale a ⟨lac, uac⟩ ⟨lad, uad⟩
  · rw [mul_comm]
    exact k.scale b ⟨lbc, ubc⟩ ⟨lbd, ubd⟩

theorem div (h : Bounds x a b) (k : Bounds y c d) (hc : 0 < c)
    (hlc : l*c ≤ a) (hld : l*d ≤ a) (huc : b ≤ u*c) (hud : b ≤ u*d) :
    Bounds (x/y) l u := by
  have hy := hc.trans_le k.lo
  constructor
  · apply (le_div_iff₀ hy).mpr
    apply le_trans _ h.lo
    rcases le_total 0 l with ht | ht
    · exact (mul_le_mul_of_nonneg_left k.hi ht).trans hld
    · exact (mul_le_mul_of_nonpos_left k.lo ht).trans hlc
  · apply (div_le_iff₀ hy).mpr
    apply h.hi.trans
    rcases le_total 0 u with ht | ht
    · exact huc.trans (mul_le_mul_of_nonneg_left k.lo ht)
    · exact hud.trans (mul_le_mul_of_nonpos_left k.hi ht)

theorem abs_le (h : Bounds x a b) (hl : -m ≤ a) (hu : b ≤ m) : |x| ≤ m :=
  _root_.abs_le.mpr ⟨hl.trans h.lo, h.hi.trans hu⟩

end Bounds
end Mhd.Certificates
