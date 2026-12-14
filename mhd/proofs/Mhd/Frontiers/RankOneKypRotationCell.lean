import Mhd.Frontiers.RankOneKypRotationBracket

/-! On a nonnegative transverse cell the compatible Y values fill a closed interval. -/

namespace Mhd.RankOneKypRotation

noncomputable section

namespace Slice

/-- Coordinatewise order on the six input coefficients. -/
structure Bounds (s t : Slice) : Prop where
  z : s.Z ≤ t.Z
  v : s.V ≤ t.V
  p : s.P ≤ t.P
  b : s.B ≤ t.B
  h : s.H ≤ t.H
  k : s.K ≤ t.K

variable {s t : Slice} {x y u v : ℝ}

private theorem products (hs : s.Valid) (h : s.Compatible x y) :
    ∃ a b, 0 < a ∧ 0 < b ∧ a * x = s.P ∧ b * y = s.B ∧
      b * s.Z - a * s.V - y = s.H ∧ a * s.Z - b * s.V - x = s.K := by
  obtain ⟨a, b, ha, hb, he⟩ := h.recover hs
  refine ⟨a, b, ha, hb, congrArg Slice.P he, ?_, congrArg Slice.H he, congrArg Slice.K he⟩
  simpa only [encode, storage, mul_neg, neg_neg] using congrArg Slice.B he

/-- If Y fell, b would rise. The H equation would then force a to rise too,
so X would fall. Adding the two cross equations rules this out. -/
theorem Compatible.y_mono (h : s.Compatible x y) (h' : t.Compatible u v)
    (hs : s.Valid) (ht : t.Valid) (hn : 0 ≤ t.V)
    (hz : s.Z ≤ t.Z) (hv : t.V ≤ s.V) (hp : t.P ≤ s.P)
    (hb : s.B ≤ t.B) (hh : t.H ≤ s.H) (hk : t.K ≤ s.K) : y ≤ v := by
  obtain ⟨a, b, ha, hb₀, hax, hby, hH, hK⟩ := products hs h
  obtain ⟨c, d, hc, hd, hcu, hdv, hH', hK'⟩ := products ht h'
  by_contra! hy
  have hbd : b < d := by
    apply lt_of_mul_lt_mul_right _ h'.y_pos.le
    linarith only [hby, hdv, hb, mul_lt_mul_of_pos_left hy hb₀]
  have hac : a < c := by
    by_contra! hca
    have h₁ := mul_le_mul hbd.le hz hs.z.le hd.le
    have h₂ := mul_le_mul hca hv hn ha.le
    linarith only [h₁, h₂, hh, hH, hH', hy]
  have hux : u < x := by
    apply lt_of_mul_lt_mul_left _ hc.le
    linarith only [hax, hcu, hp, mul_lt_mul_of_pos_right hac h.x_pos]
  have hgap := sub_nonneg.mpr (abs_lt.mp hs.transverse).2.le
  have hsum := mul_le_mul (add_le_add hac.le hbd.le) (sub_le_sub hz hv)
    hgap (add_pos hc hd).le
  linarith only [hsum, hH, hK, hH', hK', hh, hk, hux, hy]

end Slice

structure Cell where
  lo : Slice
  hi : Slice

namespace Cell

variable (c : Cell)

structure Valid : Prop where
  ordered : c.lo.Bounds c.hi
  nonneg : 0 ≤ c.lo.V
  gap : c.hi.V < c.lo.Z
  left : 0 < c.lo.P
  right : 0 < c.lo.B

def Contains (s : Slice) := c.lo.Bounds s ∧ s.Bounds c.hi

def minimum := { c.hi with Z := c.lo.Z, B := c.lo.B }
def maximum := { c.lo with Z := c.hi.Z, B := c.hi.B }

def Attains (y : ℝ) := ∃ s, c.Contains s ∧ ∃ x, s.Compatible x y

variable {c} {s : Slice} {x y l r a b : ℝ}

theorem Valid.slice (h : c.Valid) (hs : c.Contains s) : s.Valid := by
  have hn := h.nonneg.trans hs.1.v
  exact ⟨by rw [abs_of_nonneg hn]; exact hs.2.v.trans_lt (h.gap.trans_le hs.1.z),
    h.left.trans_le hs.1.p, h.right.trans_le hs.1.b⟩

theorem Valid.minimum_mem (h : c.Valid) : c.Contains c.minimum :=
  ⟨⟨le_rfl, h.ordered.v, h.ordered.p, le_rfl, h.ordered.h, h.ordered.k⟩,
    ⟨h.ordered.z, le_rfl, le_rfl, h.ordered.b, le_rfl, le_rfl⟩⟩

theorem Valid.maximum_mem (h : c.Valid) : c.Contains c.maximum :=
  ⟨⟨h.ordered.z, le_rfl, le_rfl, h.ordered.b, le_rfl, le_rfl⟩,
    ⟨le_rfl, h.ordered.v, h.ordered.p, le_rfl, h.ordered.h, h.ordered.k⟩⟩

theorem Valid.bounds (h : c.Valid) (hl : c.minimum.Compatible a l)
    (hr : c.maximum.Compatible b r) (hs : c.Contains s) (hc : s.Compatible x y) :
    l ≤ y ∧ y ≤ r :=
  ⟨hl.y_mono hc (h.slice h.minimum_mem) (h.slice hs) (h.nonneg.trans hs.1.v)
      hs.1.z hs.2.v hs.2.p hs.1.b hs.2.h hs.2.k,
    hc.y_mono hr (h.slice hs) (h.slice h.maximum_mem) h.nonneg
      hs.2.z hs.1.v hs.1.p hs.2.b hs.1.h hs.1.k⟩

private def blend (θ x y : ℝ) := (1 - θ) * x + θ * y

private def segment (s t : Slice) (θ : ℝ) : Slice :=
  ⟨blend θ s.Z t.Z, blend θ s.V t.V, blend θ s.P t.P,
    blend θ s.B t.B, blend θ s.H t.H, blend θ s.K t.K⟩

private theorem on_segment {t : Slice} (hs : c.Contains s) (ht : c.Contains t)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : c.Contains (segment s t θ) := by
  have low {a x y : ℝ} (hx : a ≤ x) (hy : a ≤ y) : a ≤ blend θ x y := by
    unfold blend
    linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hθ.2),
      mul_le_mul_of_nonneg_left hy hθ.1]
  have high {a x y : ℝ} (hx : x ≤ a) (hy : y ≤ a) : blend θ x y ≤ a := by
    unfold blend
    linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hθ.2),
      mul_le_mul_of_nonneg_left hy hθ.1]
  exact ⟨⟨low hs.1.z ht.1.z, low hs.1.v ht.1.v, low hs.1.p ht.1.p,
    low hs.1.b ht.1.b, low hs.1.h ht.1.h, low hs.1.k ht.1.k⟩,
    ⟨high hs.2.z ht.2.z, high hs.2.v ht.2.v, high hs.2.p ht.2.p,
      high hs.2.b ht.2.b, high hs.2.h ht.2.h, high hs.2.k ht.2.k⟩⟩

/-- Apply continuity to the residual at a fixed cut, so no implicit-function
regularity of the compatible solution is needed. -/
theorem Valid.attains_iff (h : c.Valid) (hl : c.minimum.Compatible a l)
    (hr : c.maximum.Compatible b r) : c.Attains y ↔ l ≤ y ∧ y ≤ r := by
  constructor
  · rintro ⟨s, hs, x, hc⟩
    exact h.bounds hl hr hs hc
  rintro ⟨hly, hyr⟩
  have hy := hl.y_pos.trans_le hly
  let path := segment c.maximum c.minimum
  have hpath {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : c.Contains (path θ) :=
    on_segment h.maximum_mem h.minimum_mem hθ
  have hh : c.maximum.residual y ≤ 0 := by
    rcases hyr.eq_or_lt with rfl | hlt
    · exact (hr.zero (h.slice h.maximum_mem)).le
    · exact le_of_not_gt fun hg => (hr.zero (h.slice h.maximum_mem)).not_gt
        ((h.slice h.maximum_mem).cross hy.le hlt hg.le)
  have ht : 0 ≤ c.minimum.residual y := by
    rcases hly.eq_or_lt with rfl | hlt
    · exact (hl.zero (h.slice h.minimum_mem)).ge
    · exact ((h.slice h.minimum_mem).cross hl.y_pos.le hlt
        (hl.zero (h.slice h.minimum_mem)).ge).le
  have hc : ContinuousOn (fun θ => (path θ).residual y) (Set.Icc 0 1) := by
    have hz : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 2 * (path θ).Z ≠ 0 :=
      fun _ hθ => (mul_pos (by norm_num) (h.slice (hpath hθ)).z).ne'
    simp only [path, segment, blend, Slice.residual, Slice.numerator, Slice.rootX,
      Slice.linear, Slice.det] at hz ⊢
    fun_prop (disch := exact hz)
  have h₀ : (path 0).residual y ≤ 0 := by simpa [path, segment, blend] using hh
  have h₁ : 0 ≤ (path 1).residual y := by simpa [path, segment, blend] using ht
  obtain ⟨θ, hθ, he⟩ := intermediate_value_Icc zero_le_one hc ⟨h₀, h₁⟩
  have hx := (h.slice (hpath hθ)).root y
  exact ⟨path θ, hpath hθ, _, hx.1, hy, hx.2, ((path θ).residual_eq y).symm.trans he⟩

end Cell
end
end Mhd.RankOneKypRotation
