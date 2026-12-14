import Mhd.Certificates.Arithmetic.Bounds
import Mathlib.Tactic.NormNum

/-! Closed rational enclosures for nonnegative expressions. Subtraction
requires a nonnegative lower bound and division a positive denominator. -/

namespace Mhd.Certificates

structure NonnegBounds (x a b : ℝ) : Prop where
  nn : 0 ≤ a
  lo : a ≤ x
  hi : x ≤ b

namespace NonnegBounds
variable {x a b y c d : ℝ}

theorem bounds (h : NonnegBounds x a b) : Bounds x a b := ⟨h.lo, h.hi⟩

theorem lit (a : ℝ) (ha : 0 ≤ a := by norm_num) : NonnegBounds a a a :=
  ⟨ha,le_rfl,le_rfl⟩

theorem add (h : NonnegBounds x a b) (k : NonnegBounds y c d) : NonnegBounds (x+y) (a+c) (b+d) :=
  ⟨add_nonneg h.nn k.nn,add_le_add h.lo k.lo,add_le_add h.hi k.hi⟩

theorem sub (h : NonnegBounds x a b) (k : NonnegBounds y c d) (hd : 0 ≤ a-d := by norm_num) :
    NonnegBounds (x-y) (a-d) (b-c) :=
  ⟨hd,sub_le_sub h.lo k.hi,sub_le_sub h.hi k.lo⟩

theorem mul (h : NonnegBounds x a b) (k : NonnegBounds y c d) : NonnegBounds (x*y) (a*c) (b*d) :=
  ⟨mul_nonneg h.nn k.nn,mul_le_mul h.lo k.lo k.nn (h.nn.trans h.lo),
    mul_le_mul h.hi k.hi (k.nn.trans k.lo) (h.nn.trans (h.lo.trans h.hi))⟩

theorem div (h : NonnegBounds x a b) (k : NonnegBounds y c d) (hc : 0 < c := by norm_num) :
    NonnegBounds (x/y) (a/d) (b/c) :=
  ⟨div_nonneg h.nn (k.nn.trans (k.lo.trans k.hi)),
    div_le_div₀ (h.nn.trans h.lo) h.lo (hc.trans_le k.lo) k.hi,
    div_le_div₀ (h.nn.trans (h.lo.trans h.hi)) h.hi hc k.lo⟩

theorem widen (h : NonnegBounds x a b) (hc : 0 ≤ c := by norm_num)
    (hl : c ≤ a := by norm_num) (hu : b ≤ d := by norm_num) : NonnegBounds x c d :=
  ⟨hc,hl.trans h.lo,h.hi.trans hu⟩

theorem sq (h : NonnegBounds x a b) : NonnegBounds (x^2) (a*a) (b*b) := by
  rw [pow_two]
  exact h.mul h

end NonnegBounds

end Mhd.Certificates
