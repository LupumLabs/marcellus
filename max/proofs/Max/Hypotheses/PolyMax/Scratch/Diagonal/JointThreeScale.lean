import Mathlib.Analysis.Real.Hyperreal

/-! # Keeping powers of a prescribed scale in a limit

Take hyperreals bounded by a fixed power of the scale.
A residue vanishes precisely when it is smaller than every
inverse power. The scale itself may grow without bound.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeScale

open Hyperreal Filter
open scoped Classical
set_option autoImplicit false
noncomputable section

structure Scale where
  val : ℕ → ℝ
  low : ∀ i, 2 ≤ val i

namespace Scale

variable (s : Scale)

def base : ℝ* := ofSeq s.val

theorem two : 2 ≤ s.base := by
  rw [← Hyperreal.coe_ofNat 2]
  exact ofSeq_le_ofSeq.mpr (Eventually.of_forall s.low)

theorem pos : 0 < s.base := lt_of_lt_of_le (by norm_num) s.two

theorem one : 1 ≤ s.base := le_trans (by norm_num) s.two

def ring : ValuationSubring ℝ* where
  carrier := {x | ∃ d : ℕ, |x| ≤ s.base^d}
  one_mem' := ⟨0,by simp⟩
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨d,hd⟩ ⟨e,he⟩
    refine ⟨max d e+1,(abs_add_le ..).trans ?_⟩
    rw [pow_succ']
    apply le_trans _ (mul_le_mul_of_nonneg_right s.two (pow_nonneg s.pos.le _))
    rw [two_mul]
    exact add_le_add (hd.trans (pow_le_pow_right₀ s.one (le_max_left ..)))
      (he.trans (pow_le_pow_right₀ s.one (le_max_right ..)))
  neg_mem' := by
    rintro x ⟨d,hd⟩
    exact ⟨d,by rwa [abs_neg]⟩
  mul_mem' := by
    rintro x y ⟨d,hd⟩ ⟨e,he⟩
    refine ⟨d+e,?_⟩
    rw [abs_mul,pow_add]
    exact mul_le_mul hd he (abs_nonneg _) (pow_nonneg s.pos.le _)
  mem_or_inv_mem' x := by
    rcases le_total |x| 1 with h|h
    · exact Or.inl ⟨0,by rwa [pow_zero]⟩
    exact Or.inr ⟨0,by rw [pow_zero,abs_inv]; exact inv_le_one_of_one_le₀ h⟩

def Part := ↥s.ring
deriving CommRing, IsDomain, ValuationRing, LinearOrder, IsStrictOrderedRing

variable {s}

theorem small (x : s.Part) :
    ¬ IsUnit x ↔ ∀ d : ℕ, |x.val| * s.base^d < 1 := by
  constructor
  · intro no d
    by_contra! le
    have nn := pow_pos s.pos d
    have pos := pos_of_mul_pos_left (zero_lt_one.trans_le le) nn.le
    have mem : x.val⁻¹ ∈ s.ring :=
      ⟨d,by rw [abs_inv,inv_le_iff_one_le_mul₀ pos,mul_comm]; exact le⟩
    let y : s.Part := ⟨_,mem⟩
    have h : x * y = 1 := by
      apply Subtype.ext
      exact mul_inv_cancel₀ (abs_pos.mp pos)
    exact no (isUnit_iff_exists_inv.mpr ⟨_,h⟩)
  rintro low unit
  obtain ⟨y,hy⟩ := unit.exists_right_inv
  obtain ⟨d,hd⟩ := y.property
  have eq : x.val*y.val = 1 := congrArg Subtype.val hy
  have lt := (mul_le_mul_of_nonneg_left hd (abs_nonneg x.val)).trans_lt (low d)
  rw [← abs_mul,eq,abs_one] at lt
  exact lt.ne rfl

end Scale
end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointThreeScale
