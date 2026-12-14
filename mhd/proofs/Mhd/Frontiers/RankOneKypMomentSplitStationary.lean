import Mhd.Frontiers.RankOneKypMomentSplitWeights
import Mhd.Frontiers.RankOneKypJointDualData

/-!
The six total prices are proportional to the joint collision
multiplier. Five stationarity equations determine the ray, so stationarity
also holds in the missing transverse direction.
-/

namespace Mhd.RankOneKypMomentRigidity.Split

open RankOneKypCollisionBase RankOneKypJointDualData Survivors

noncomputable section

/-- Pull back through w = tz, holding W and t fixed. -/
private structure Fixed (c : Root) (t : ℝ) (d : Dual) : Prop where
  X : 4 * c.A * (d.a - d.f) = 2 * c.W * d.g
  A : 4 * c.x * (d.a - d.f) = 2 * c.z * (t * d.e - d.g)
  B : -4 * c.y * (d.j - d.b) = 2 * c.z * (d.e - t * d.g)
  Y : -(15/2) * c.y * (d.b + d.j) + 15/4 * c.z * (d.e + t*d.g) - 2*c.W*d.e =
    4*c.B*(d.j-d.b)
  Z : (4*c.W - 15/2*c.z)*d.a - 15/2*t^2*c.z*d.f - 4*c.W*d.j + 15/4*c.y*(d.e+t*d.g) =
    2*(c.B-t*c.A)*d.e + 2*(c.A-t*c.B)*d.g

variable {c : Root} {t v : ℝ} {d : Dual}

private theorem Fixed.zero (h : Fixed c t d) (ht : 0 < t) (hu : t ≤ 1) (he : d.a = d.f) :
    d.a = 0 ∧ d.e = 0 ∧ d.b = 0 ∧ d.f = 0 ∧ d.g = 0 ∧ d.j = 0 := by
  have hg : d.g = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left c.W_pos.ne'
    linear_combination 2*c.A * he - h.X/2
  have hf : d.e = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left (mul_pos c.z_pos ht).ne'
    linear_combination 2*c.x * he + c.z * hg - h.A/2
  have hb : d.j - d.b = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left c.y_neg.ne
    linear_combination -h.B/4 - c.z/2 * hf + c.z*t/2 * hg
  have hj : d.b + d.j = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left c.y_neg.ne
    linear_combination -2/15 * h.Y + (c.z/2 - 4/15*c.W) * hf + c.z*t/2 * hg - 8/15*c.B * hb
  have hb' : d.b = 0 := by linarith only [hb, hj]
  have hj' : d.j = 0 := by linarith only [hb, hj]
  have hs : 0 < 4*c.W - 15/2*c.z - 15/2*t^2*c.z := by
    linarith only [c.W_bounds.1, c.z_bounds.2,
      mul_le_mul_of_nonneg_right (pow_le_one₀ ht.le hu (n := 2)) c.z_pos.le]
  have hz := h.Z
  rw [← he, hj', hf, hg] at hz
  have ha : d.a = 0 := (mul_eq_zero.mp
    (show (4*c.W - 15/2*c.z - 15/2*t^2*c.z) * d.a = 0 by linarith only [hz])).resolve_left hs.ne'
  exact ⟨ha, hf, hb', he.symm.trans ha, hg, hj'⟩

private theorem Fixed.transverse (h : Fixed c t d) (ht : 0 < t) (hu : t ≤ 1)
    (hw : c.w = t * c.z) :
    -(15/2)*t*c.z*d.f + 15/4*c.y*d.g + 2*c.A*d.e + 2*c.B*d.g = 0 := by
  obtain ⟨hx,hz,hw',hy,hA,hB,_⟩ := combined_stationary c
  rw [hw] at hw' hy hA hB
  let L := combined c
  let r : Dual := ⟨L 0, -L 4, L 3, L 1, -L 5, L 2, 0⟩
  have hr : Fixed c t r := by
    constructor <;> dsimp only [r, L]
    · linarith only [hx]
    · linarith only [hA]
    · linarith only [hB]
    · linarith only [hy]
    · linear_combination hz + t * hw'
  have ha : r.a - r.f ≠ 0 := by
    intro he
    have h₀ := (hr.zero ht hu (sub_eq_zero.mp he)).1
    have hh : 1409/1000 < r.a := (combined_bounds c).1
    linarith only [h₀, hh]
  let k := (d.a - d.f) / (r.a - r.f)
  let u : Dual := ⟨d.a-k*r.a, d.e-k*r.e, d.b-k*r.b, d.f-k*r.f, d.g-k*r.g, d.j-k*r.j, 0⟩
  have hdiff : Fixed c t u := by
    constructor <;> dsimp only [u]
    · linear_combination h.X - k * hr.X
    · linear_combination h.A - k * hr.A
    · linear_combination h.B - k * hr.B
    · linear_combination h.Y - k * hr.Y
    · linear_combination h.Z - k * hr.Z
  have he : u.a = u.f := by
    change d.a-k*r.a = d.f-k*r.f
    have hk : k * (r.a - r.f) = d.a - d.f := div_mul_cancel₀ _ ha
    linarith only [hk]
  obtain ⟨_,he',_,hf,hg,_⟩ := hdiff.zero ht hu he
  have hv : -(15/2)*t*c.z*r.f + 15/4*c.y*r.g + 2*c.A*r.e + 2*c.B*r.g = 0 := by
    dsimp only [r, L]
    linarith only [hw']
  dsimp only [u] at he' hf hg
  linear_combination k * hv - 15/2*t*c.z * hf + (15/4*c.y + 2*c.B) * hg + 2*c.A * he'

private theorem fixed_of_balanced (hd : d.Balanced (collision c) t v)
    (hw : c.w = t * c.z) (hv : v * c.W ^ 2 = 15 / 4) : Fixed c t d := by
  obtain ⟨hx, hh, hk, hp, hb, hy, hz⟩ := hd
  simp only [collision, hw] at hx hh hk hp hb hy hz
  constructor
  · linear_combination -c.A * hp + c.W * hx + c.W * hk
  · linear_combination -c.x * hp + t*c.z * hh - c.z * hk
  · linear_combination c.y * hb + c.z * hh - c.z*t * hk
  · linear_combination -c.W * hy + c.W * hh + c.B * hb +
      (2*c.y*(d.b+d.j)-c.z*(d.e+t*d.g)) * hv
  · linear_combination -c.W * hz + (c.B-t*c.A) * hh + (c.A-t*c.B) * hk +
      (2*c.z*d.a+2*t^2*c.z*d.f-c.y*(d.e+t*d.g)) * hv

/-- Linear coefficient of the frozen residual in the transverse ratio. -/
def slope (p : Point ℝ) (t v : ℝ) (d : Dual) : ℝ :=
  p.X*(p.Y+p.H) + 2*t*p.Z*p.P - d.μ*(p.Y*(p.X+p.K)+2*t*p.Z*p.B) +
  2*v*t*p.Z^2*(d.f+5*p.Y) + v*d.g*p.Z*p.Y

private theorem total_zero (hd : d.Balanced (collision c) t v)
    (hw : c.w = t * c.z) (hv : v * c.W ^ 2 = 15 / 4) (ht : 0 < t) (hu : t ≤ 1) :
    let p := collision c
    p.X*(p.Y+p.H) + 2*t*p.Z*p.P - d.μ*(p.Y*(p.X+p.K)+2*t*p.Z*p.B) +
    2*v*t*p.Z^2*d.f + v*d.g*p.Z*p.Y = 0 := by
  have he := (fixed_of_balanced hd hw hv).transverse ht hu hw
  have hh := hd.H
  have hk := hd.K
  simp only [collision, hw] at hh hk ⊢
  linear_combination -c.z * he - c.z*c.A * hh - c.z*c.B * hk +
    (2*t*c.z^2*d.f - d.g*c.z*c.y) * hv

theorem slope_zero (hd : d.Valid (collision c) t v) (hw : c.w = t * c.z)
    (hv : v * c.W ^ 2 = 15 / 4) : slope (collision c) t v d = 0 := by
  have h := total_zero hd.balanced hw hv (by linarith only [hd.ratio.1])
    (by linarith only [hd.ratio.2])
  simp only [Dual.total] at h
  unfold slope
  linarith only [h]

end
end Mhd.RankOneKypMomentRigidity.Split
