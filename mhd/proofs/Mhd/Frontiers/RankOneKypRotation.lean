import Mhd.Frontiers.RankOneKypSparseLift

/-! At fixed pencil coefficients the two rotation products have one positive solution. -/

namespace Mhd.RankOneKypRotation

noncomputable section

/-- P = aX, B = bY, H = bZ − aV − Y, K = aZ − bV − X. Here Y = −T. -/
structure Slice where
  Z : ℝ
  V : ℝ
  P : ℝ
  B : ℝ
  H : ℝ
  K : ℝ

namespace Slice

variable (s : Slice)

structure Valid : Prop where
  transverse : |s.V| < s.Z
  left : 0 < s.P
  right : 0 < s.B

def det := s.Z ^ 2 - s.V ^ 2
def linear (y : ℝ) := s.Z * s.K + s.V * (y + s.H)
def constant (y : ℝ) := y * (s.Z * (y + s.H) + s.V * s.K) - s.det * s.B
def slope (y : ℝ) := y * s.V

/-- The unique positive solution of the first product equation with Y fixed. -/
def rootX (y : ℝ) :=
  (Real.sqrt (s.linear y ^ 2 + 4 * s.Z * s.det * s.P) - s.linear y) / (2 * s.Z)

def numerator (y : ℝ) := s.Z * (y + s.H) + s.V * (s.rootX y + s.K)
def residual (y : ℝ) := y * s.numerator y - s.det * s.B

theorem residual_eq (y : ℝ) :
    s.residual y = s.constant y + s.slope y * s.rootX y := by
  unfold residual numerator constant slope
  ring

structure Compatible (x y : ℝ) : Prop where
  x_pos : 0 < x
  y_pos : 0 < y
  first : x * (s.Z * x + s.linear y) = s.det * s.P
  second : s.constant y + s.slope y * x = 0

variable {s} {x y u v : ℝ}

theorem Valid.z (h : s.Valid) : 0 < s.Z := (abs_nonneg _).trans_lt h.transverse

theorem Valid.det_pos (h : s.Valid) : 0 < s.det := by
  obtain ⟨hl, hu⟩ := abs_lt.mp h.transverse
  unfold det
  linarith only [mul_pos (sub_pos.mpr hu) (show 0 < s.Z + s.V by linarith)]

theorem Valid.root (h : s.Valid) (y : ℝ) :
    0 < s.rootX y ∧ s.rootX y * (s.Z * s.rootX y + s.linear y) = s.det * s.P := by
  have hz := h.z
  have hd := h.det_pos
  have hp := h.left
  have hsq := Real.sq_sqrt (show 0 ≤ s.linear y ^ 2 + 4 * s.Z * s.det * s.P by positivity)
  unfold rootX
  constructor
  · apply div_pos _ (by positivity)
    apply sub_pos.mpr
    by_contra! hn
    have h₀ := Real.sqrt_nonneg (s.linear y ^ 2 + 4 * s.Z * s.det * s.P)
    linarith only [hsq, mul_self_le_mul_self h₀ hn,
      (show 0 < 4 * s.Z * s.det * s.P by positivity)]
  · field_simp
    linarith only [hsq]

theorem Valid.eq_root (h : s.Valid) (hx : 0 < x)
    (he : x * (s.Z * x + s.linear y) = s.det * s.P) : x = s.rootX y := by
  obtain ⟨hu, hv⟩ := h.root y
  have hl := pos_of_mul_pos_right (he.symm ▸ mul_pos h.det_pos h.left :
    0 < x * (s.Z * x + s.linear y)) hx.le
  apply mul_right_cancel₀ (add_pos hl (mul_pos h.z hu)).ne'
  linarith only [he, hv]

/-- Secant bound after eliminating X. The slope stays positive for either sign of V. -/
theorem Valid.growth (h : s.Valid) (huv : u ≤ v) :
    s.det * (v - u) ≤ s.Z * (s.numerator v - s.numerator u) := by
  obtain ⟨hu, he⟩ := h.root u
  obtain ⟨hv, hf⟩ := h.root v
  have hd := mul_pos h.det_pos h.left
  have hz := h.z
  have hstep : (s.Z * s.rootX u * s.rootX v + s.det * s.P) *
      (s.rootX v - s.rootX u) = -s.V * (v - u) * s.rootX u * s.rootX v := by
    unfold linear at he hf
    linarith only [congrArg (fun t => t * s.rootX u) hf, congrArg (fun t => t * s.rootX v) he]
  apply le_of_mul_le_mul_left _ (add_pos (mul_pos (mul_pos hz hu) hv) hd)
  have hm := congrArg (fun t => s.Z * s.V * t) hstep
  have hp := mul_nonneg (mul_nonneg (sq_nonneg s.V) hd.le) (sub_nonneg.mpr huv)
  unfold numerator
  unfold det at hm hp ⊢
  linarith only [hm, hp]

theorem Valid.strict (h : s.Valid) : StrictMono s.numerator := by
  intro u v huv
  have hp := (mul_pos h.det_pos (sub_pos.mpr huv)).trans_le (h.growth huv.le)
  exact sub_pos.mp (pos_of_mul_pos_right hp h.z.le)

/-- The residual may decrease below zero. Only its crossing is monotone. -/
theorem Valid.cross (h : s.Valid) (hu : 0 ≤ u) (huv : u < v)
    (hr : 0 ≤ s.residual u) : 0 < s.residual v := by
  have hp : 0 < u * s.numerator u := (mul_pos h.det_pos h.right).trans_le (sub_nonneg.mp hr)
  have hn := pos_of_mul_pos_right hp hu
  have hg := mul_lt_mul_of_pos_right huv hn
  have ht := mul_lt_mul_of_pos_left (h.strict huv) (hu.trans_lt huv)
  unfold residual at hr ⊢
  linarith only [hr, hg, ht]

theorem Valid.exists_root (h : s.Valid) : ∃ y, 0 < y ∧ s.residual y = 0 := by
  have hz := h.z
  have hd := h.det_pos
  have hb := h.right
  let u := 1 + s.Z * (|s.numerator 0| + s.det * s.B) / s.det
  have hu : 1 ≤ u := le_add_of_nonneg_right (by positivity)
  have hu' := (show (0 : ℝ) ≤ 1 by norm_num).trans hu
  have he : s.det * (u - 1) = s.Z * (|s.numerator 0| + s.det * s.B) := by
    dsimp [u]
    field_simp
    ring
  have hn : s.det * s.B ≤ s.numerator u := by
    apply le_of_mul_le_mul_left _ hz
    linarith only [he, h.growth hu', hd, mul_le_mul_of_nonneg_left (neg_le_abs (s.numerator 0)) hz.le]
  have h₀ : s.residual 0 < 0 := by
    simp only [residual, zero_mul, zero_sub, neg_lt_zero]
    exact mul_pos hd hb
  have h₁ : 0 ≤ s.residual u := sub_nonneg.mpr (hn.trans
    (le_mul_of_one_le_left ((mul_pos hd hb).le.trans hn) hu))
  have hc : Continuous s.residual := by
    unfold residual numerator rootX linear
    fun_prop (disch := positivity)
  obtain ⟨y, hy, hr⟩ := intermediate_value_Icc hu' hc.continuousOn ⟨h₀.le, h₁⟩
  exact ⟨y, hy.1.lt_of_ne (by intro e; rw [← e] at hr; exact h₀.ne hr), hr⟩

theorem Valid.exists_compatible (h : s.Valid) : ∃ y, s.Compatible (s.rootX y) y := by
  obtain ⟨y, hy, he⟩ := h.exists_root
  exact ⟨y, (h.root y).1, hy, (h.root y).2, (s.residual_eq y).symm.trans he⟩

theorem Compatible.zero (hc : s.Compatible x y) (h : s.Valid) : s.residual y = 0 := by
  rw [s.residual_eq, ← h.eq_root hc.x_pos hc.first, hc.second]

theorem Compatible.unique (hc : s.Compatible x y) (h : s.Valid)
    (hc' : s.Compatible u v) : x = u ∧ y = v := by
  rcases lt_trichotomy y v with hl | rfl | hg
  · exact ((hc'.zero h).not_gt (h.cross hc.y_pos.le hl (hc.zero h).ge)).elim
  · exact ⟨(h.eq_root hc.x_pos hc.first).trans (h.eq_root hc'.x_pos hc'.first).symm, rfl⟩
  · exact ((hc.zero h).not_gt (h.cross hc'.y_pos.le hg (hc'.zero h).ge)).elim

end Slice
end
end Mhd.RankOneKypRotation
