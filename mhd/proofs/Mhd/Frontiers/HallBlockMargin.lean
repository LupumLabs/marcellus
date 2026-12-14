import Mhd.Frontiers.HallRateInterpolation

/-! A fast-mode margin pays for a small movement toward a strict slow
anchor and for the rank-one penalty. The movement preserves every
coordinate shared by the two modes. -/

namespace Mhd.HallContrast
noncomputable section
variable {B C : Block} {c r t ε : ℝ}

def Margin (B : Block) (m : ℝ) : Prop :=
  ∀ u v, m*(u^2+v^2) ≤ B.eval u v

private theorem Margin.weak (h : Margin B t) (ht : 0 ≤ t) : B.Weak :=
  fun u v => (mul_nonneg ht (add_nonneg (sq_nonneg u) (sq_nonneg v))).trans (h u v)

private theorem Margin.mix {a b : ℝ} (h : Margin B a) (k : Margin C b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hm : t/20 ≤ (1-t)*a + t*b) :
    Margin (B.blend C t) (t/20) := by
  intro u v
  rw [Block.eval_blend]
  linarith only [mul_le_mul_of_nonneg_right hm (add_nonneg (sq_nonneg u) (sq_nonneg v)),
    mul_le_mul_of_nonneg_left (h u v) (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left (k u v) ht]

private theorem Margin.strict_penalty {x y : ℝ}
    (h : Margin (B.penalize 0 x y) t)
    (hx : x^2 ≤ 1) (hy : y^2 ≤ 1) (he : 0 < ε) (ht : 8*ε < t) :
    (B.penalize ε x y).Strict := by
  apply Block.strict_of_positive
  intro u v huv
  have hpos : 0 < u^2+v^2 := by
    rcases huv with hu|hv
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg v)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_ne_zero hv)
  have hh : (x*u+y*v)^2 ≤ 2*(u^2+v^2) := by
    linarith only [sq_nonneg (x*u-y*v), mul_le_mul_of_nonneg_right hx (sq_nonneg u),
      mul_le_mul_of_nonneg_right hy (sq_nonneg v)]
  have hm := h u v
  rw [Block.eval_penalize] at hm ⊢
  linarith only [hm, mul_lt_mul_of_pos_right ht hpos,
    mul_le_mul_of_nonneg_left hh he.le, mul_pos he hpos]

def anchor : Design := ⟨3/10,-3/10,3/5,3/10⟩

private theorem anchor_slow :
    Margin (left anchor 1 0) (1/15) ∧ Margin (right anchor 1 0) (1/15) := by
  constructor <;> intro u v <;>
    norm_num [anchor, left, right, Block.penalize, Block.eval] <;>
    linarith only [sq_nonneg u]

private theorem anchor_fast (hr : 1 ≤ r) (hr' : r ≤ 7/5) :
    Margin (left anchor r 0) (-2) ∧ Margin (right anchor r 0) (-2) := by
  have h : ∀ B : Block, -1 ≤ B.a → -1 ≤ B.b → -1 ≤ B.d → B.d ≤ 1 → Margin B (-2) := by
    intro D ha hb hd hd' u v
    unfold Block.eval
    linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg u),
      mul_le_mul_of_nonneg_right hb (sq_nonneg v),
      mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg (u+v)),
      mul_nonneg (sub_nonneg.mpr hd') (sq_nonneg (u-v))]
  constructor <;> apply h <;> norm_num [anchor, left, right, Block.penalize] <;>
    linarith only [hr,hr']

theorem eval_margin (h : B.Weak) (ht : B.a+B.b ≤ 4)
    (hd : 80*t ≤ B.det) (u v : ℝ) : 20*t*(u^2+v^2) ≤ B.eval u v := by
  have he := mul_le_mul_of_nonneg_right ht (h u v)
  have hm := mul_le_mul_of_nonneg_right hd (add_nonneg (sq_nonneg u) (sq_nonneg v))
  unfold Block.det at hm
  unfold Block.eval at he ⊢
  linarith only [he, hm, sq_nonneg (B.a*u+B.d*v), sq_nonneg (B.d*u+B.b*v)]

/-- Slow feasibility and two fast margins imply strict feasibility
after mixing. The same weight is used for both modes. -/
theorem SplitDesign.strict_of_margins {P : SplitDesign}
    (hp : (left P.slow 1 0).Weak ∧ (right P.slow 1 0).Weak)
    (ma : Margin (left P.fast (ratio c) 0) (20*t))
    (mb : Margin (right P.fast (ratio c) 0) (20*t))
    (hr : 1 ≤ ratio c) (hr' : ratio c ≤ 7/5)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (he : 0 < ε) (hm : 8*ε < t/20) :
    (P.mix (.common anchor) t).Strict c ε := by
  have h₁ : t ≤ 1 := by linarith only [ht']
  have hs : t/20 ≤ (1-t)*0 + t*(1/15) := by linarith only [ht]
  have hf : t/20 ≤ (1-t)*(20*t) + t*(-2) := by
    linarith only [ht, mul_le_mul_of_nonneg_right ht' ht]
  have hslow : ∀ B : Block, B.Weak → Margin B 0 := by
    intro D hd u v
    simpa only [zero_mul] using hd u v
  obtain ⟨ka,kb⟩ := anchor_fast hr hr'
  let q := blend P.slow anchor t
  have ha : Margin (left q 1 0) (t/20) := by
    unfold q
    rw [left_blend]
    exact (hslow _ hp.1).mix anchor_slow.1 ht h₁ hs
  have hb : Margin (right q 1 0) (t/20) := by
    unfold q
    rw [right_blend]
    exact (hslow _ hp.2).mix anchor_slow.2 ht h₁ hs
  let f := blend P.fast anchor t
  have hd : Margin (left f (ratio c) 0) (t/20) := by
    unfold f
    rw [left_blend]
    exact ma.mix ka ht h₁ hf
  have hf' : Margin (right f (ratio c) 0) (t/20) := by
    unfold f
    rw [right_blend]
    exact mb.mix kb ht h₁ hf
  have ho : 0 ≤ t/20 := by linarith only [ht]
  have hw : (P.mix (.common anchor) t).Weak c 0 :=
    ⟨ha.weak ho,hb.weak ho,hd.weak ho,hf'.weak ho⟩
  have hzq : 1/2 ≤ q.Z := hw.slow.bounds.2.2.2.2.1
  have hyf : (2*f.Y/3)^2 ≤ 1 := by
    have h₁ := (hd.weak ho).diagonal.2
    have h₂ := (hf'.weak ho).diagonal.2
    norm_num [left,right,Block.penalize] at h₁ h₂
    have hz' : 1/2 ≤ f.Z := hzq
    simpa using sq_le_sq' (a := 2*f.Y/3) (b := (1:ℝ)) (by linarith only [h₁])
      (by linarith only [h₂,mul_le_mul hr hz' (by norm_num) (by linarith only [hr])])
  have hs : HallContrast.Weak q 0 0 := hw.slow
  obtain ⟨_,_,hy,hY,hz,hZ,hw',hW⟩ := hs.bounds
  have hy2 : (2*q.Y/3)^2 ≤ 1 := by
    simpa using sq_le_sq' (a := 2*q.Y/3) (b := (1:ℝ))
      (by linarith only [hy]) (by linarith only [hY])
  have hz2 : (4*q.Z/3)^2 ≤ 1 := by
    simpa using sq_le_sq' (a := 4*q.Z/3) (b := (1:ℝ))
      (by linarith only [hz]) (by linarith only [hZ])
  have hw2 : (4*q.Z/3-q.L)^2 ≤ 1 := by
    simpa using sq_le_sq' (a := 4*q.Z/3-q.L) (b := (1:ℝ))
      (by linarith only [hz,hW]) (by linarith only [hZ,hw'])
  exact ⟨ha.strict_penalty hz2 hy2 he hm,hb.strict_penalty hw2 hy2 he hm,
    hd.strict_penalty hz2 hyf he hm,hf'.strict_penalty hw2 hyf he hm⟩

end
end Mhd.HallContrast
