import Mhd.Frontiers.HallBlockMargin
import Mhd.Frontiers.HallContrastContact

/-!
# Uniform inverse-square bounds on the contrast gap

The left determinant is a quadratic in the rate. At either endpoint a
small determinant forces a large derivative, which the positive penalty
controls by a square. The resulting margin permits a simultaneous change
of design and increase of contrast. Constants here are deliberately coarse.
-/

namespace Mhd.HallContrast
noncomputable section

variable {p : Design} {B C : Block} {r s ε c t l : ℝ}

private theorem penalty_le_one (he : 0 < ε) (h : Weak p c ε) : ε ≤ 1 := by
  obtain ⟨hx,_,_,_,hz,hZ,_⟩ := (h.relax he.le).bounds
  have ha := h.1.diagonal.1
  norm_num [left, Block.penalize] at ha
  have hsq := mul_nonneg he.le (sq_nonneg (p.Z-1/2))
  linarith only [ha,hx,hZ,hsq,mul_nonneg he.le (sub_nonneg.mpr hz)]

private def tangent (p : Design) (r : ℝ) : ℝ :=
  4*p.Z*(left p r 0).b - 2*p.Y*(left p r 0).d

/-- Test the penalized block on the first column of the adjugate,
the vector (b,-d). -/
private theorem tangent_bound (h : (left p r ε).Weak) :
    5/12*ε*(tangent p r)^2 ≤ (left p r 0).b * (left p r 0).det := by
  let B := left p r 0
  have htest := h B.b (-B.d)
  have eq : (left p r ε).eval B.b (-B.d) =
      B.b*B.det - 5/12*ε*(tangent p r)^2 := by
    unfold tangent
    change _ = _ - 5/12*ε*(4*p.Z*B.b - 2*p.Y*B.d)^2
    have hrel : left p r ε = B.penalize ε (4*p.Z/3) (2*p.Y/3) := by
      simp [B,left,Block.penalize]
    rw [hrel,Block.eval_penalize]
    unfold Block.det Block.eval
    ring
  rw [eq] at htest
  exact sub_nonneg.mp htest

private theorem det_change (p : Design) (r s : ℝ) :
    (left p s 0).det = (left p r 0).det + (s-r)*tangent p r - ((s-r)*p.Y)^2 := by
  unfold tangent left Block.det Block.penalize
  ring

private theorem scalar_margin {D F y δ : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1) (hy : y ≤ -(3/20)) (hδ : 1/9 ≤ δ^2)
    (hδ' : δ^2 ≤ 1) (hchange : 0 ≤ D + δ*F - (δ*y)^2)
    (htest : 5/12*ε*F^2 ≤ D) : ε/10^7 ≤ D := by
  have hy2 : 9/400 ≤ y^2 := by linarith only [hy,sq_nonneg (y+3/20)]
  have ht : 1/400 ≤ (δ*y)^2 := by
    rw [mul_pow]
    linarith only [mul_le_mul hδ hy2 (by norm_num) (sq_nonneg δ)]
  by_cases hd : 1/1000 ≤ D
  · linarith only [he',hd]
  have hf : 1/1000 ≤ δ*F := by linarith only [ht,hchange,hd]
  have hsq : 1/10^6 ≤ F^2 := by
    have hh := mul_self_le_mul_self (by norm_num) hf
    linarith only [hh, mul_le_mul_of_nonneg_right hδ' (sq_nonneg F)]
  linarith only [htest, mul_le_mul_of_nonneg_left hsq he.le, he]

private theorem det_margin (he : 0 < ε) (he' : ε ≤ 1) (h : Weak p c ε)
    (hr : (left p r ε).Weak) (hs : (left p s 0).Weak)
    (hδ : 1/9 ≤ (s-r)^2) (hδ' : (s-r)^2 ≤ 1) :
    ε/10^7 ≤ (left p r 0).det := by
  have hy := (h.relax he.le).bounds.2.2.2.1
  have hb : (left p r 0).b ≤ 1 := by
    norm_num [left, Block.penalize]
    linarith only [hy]
  have hn := hs.det_nonneg
  rw [det_change p r s] at hn
  have hw : (left p r 0).Weak := Block.Weak.relax hr he.le
  exact scalar_margin he he' hy hδ hδ' hn
    ((tangent_bound hr).trans (mul_le_of_le_one_left hw.det_nonneg hb))

private theorem transfer {k : ℝ} (hm : ∀ u v, k*(u^2+v^2) ≤ B.eval u v)
    (ha : B.a+t ≤ C.a+k) (hb : B.b+t ≤ C.b+k)
    (hd : -t ≤ C.d-B.d) (hd' : C.d-B.d ≤ t) : C.Weak := by
  intro u v
  have hh := hm u v
  unfold Block.eval at hh ⊢
  linarith only [hh, mul_le_mul_of_nonneg_right ha (sq_nonneg u),
    mul_le_mul_of_nonneg_right hb (sq_nonneg v),
    mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg (u+v)),
    mul_nonneg (sub_nonneg.mpr hd') (sq_nonneg (u-v))]

private def shift (p : Design) (t : ℝ) : Design :=
  ⟨p.X+t,p.Y-4*t,p.Z,p.L⟩

/-- Raising X and lowering Y increases the right diagonal entries and
costs at most the available margin in the left block. -/
private theorem shift_pair {δ : ℝ} (h : Weak p c 0)
    (ha : (left p r 0).Weak) (hb : (right p r 0).Weak)
    (hd : 80*t ≤ (left p r 0).det) (hr : 1 ≤ r) (hr' : r ≤ 7/5)
    (ht : 0 ≤ t) (ht' : t ≤ 1/10) (hδ : 0 ≤ δ) (hδ' : δ ≤ t) :
    (left (shift p t) (r+δ) 0).Weak ∧ (right (shift p t) (r+δ) 0).Weak := by
  obtain ⟨hx,hX,hy,hY,hz,hZ,_⟩ := h.bounds
  have htr : (left p r 0).a + (left p r 0).b ≤ 4 := by
    norm_num [left, Block.penalize]
    linarith only [hx,hY,mul_le_mul hr' hZ (by linarith only [hz]) (by norm_num)]
  have hrt := mul_le_mul_of_nonneg_right hr ht
  have hrT := mul_le_mul_of_nonneg_right hr' ht
  have hdt := mul_nonneg hδ ht
  have hdT := mul_le_mul hδ' ht' ht ht
  have hdy := mul_le_mul_of_nonneg_left hy hδ
  have hdY := mul_le_mul_of_nonneg_left hY hδ
  have hdx := mul_le_mul_of_nonneg_left hx hδ
  have hdX := mul_le_mul_of_nonneg_left hX hδ
  have hdz := mul_le_mul_of_nonneg_left hz hδ
  have hdZ := mul_le_mul_of_nonneg_left hZ hδ
  constructor
  · apply transfer (t := 10*t) (eval_margin ha htr hd)
    all_goals
      norm_num [left, Block.penalize, shift]
      linarith only [ht,hδ,hδ',hrt,hrT,hdt,hdT,hdy,hdY,hdz]
  · have hm : ∀ u v, 0*(u^2+v^2) ≤ (right p r 0).eval u v := by
      simpa only [Block.Weak, zero_mul] using hb
    apply transfer (t := 3*t) hm
    all_goals
      norm_num [right, Block.penalize, shift]
      linarith only [ht,hδ,hδ',hrt,hrT,hdt,hdT,hdx,hdX,hdZ]

theorem penalty_gap (hc : 1/2 ≤ c) (he : 0 < ε) (h : Weak p c ε) :
    ε/10^12 ≤ critical-c := by
  have hc0 : 0 ≤ c := by linarith only [hc]
  have hw := h.relax he.le
  have he' := penalty_le_one he h
  have hr : 1 ≤ ratio c := by unfold ratio; linarith only [hc]
  have hr' : ratio c ≤ 7/5 := by unfold ratio; linarith only [hw.contrast_bound hc0]
  have hδ : 1/9 ≤ (ratio c-1)^2 := by
    have hh : 1/3 ≤ ratio c-1 := by unfold ratio; linarith only [hc]
    linarith only [mul_self_le_mul_self (by norm_num) hh]
  have hδ' : (ratio c-1)^2 ≤ 1 := by
    have hh : ratio c-1 ≤ 1 := by linarith only [hr']
    linarith only [mul_self_le_mul_self (sub_nonneg.mpr hr) hh]
  let t := ε/10^12
  have ht : 0 ≤ t := by unfold t; linarith only [he]
  have ht' : t ≤ 1/10 := by unfold t; linarith only [he']
  have hsmall : 80*t ≤ ε/10^7 := by unfold t; linarith only [he]
  have h₁ := hsmall.trans (det_margin he he' h h.1 hw.2.2.1 hδ hδ')
  have h₂ := hsmall.trans (det_margin he he' h h.2.2.1 hw.1
    (by linarith only [hδ]) (by linarith only [hδ']))
  have hl := shift_pair hw hw.1 hw.2.1 h₁ le_rfl (by norm_num) ht ht' le_rfl ht
  have hu := shift_pair (δ := 2*t/3) hw hw.2.2.1 hw.2.2.2 h₂ hr hr' ht ht'
    (by linarith only [ht]) (by linarith only [ht])
  rw [add_zero] at hl
  rw [show ratio c+2*t/3 = ratio (c+t) by unfold ratio; ring] at hu
  have hnew : Weak (shift p t) (c+t) 0 := ⟨hl.1,hl.2,hu.1,hu.2⟩
  have hle := (weak_iff_le_critical (add_nonneg hc0 ht)).mp ⟨_,hnew⟩
  exact le_sub_iff_add_le'.mpr hle

theorem rate_gap (hc : 1/2 ≤ c) (hl : 0 < l) (h : Weak p c (l^2)⁻¹) :
    1 ≤ 10^12*l^2*(critical-c) := by
  have hgap := penalty_gap hc (inv_pos.mpr (sq_pos_of_pos hl)) h
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 10^12),
      inv_le_iff_one_le_mul₀ (sq_pos_of_pos hl)] at hgap
  linarith only [hgap]

theorem rates_diverge (M : ℝ) :
    ∃ d > 0, ∀ {c l : ℝ} {p : Design}, critical-d < c → 0 < l →
      Weak p c (l^2)⁻¹ → M < l := by
  have hc : 1/2 < critical := lt_trans (by norm_num [lo]) critical_bracket.1
  have hM : 0 < 10^12*(M^2+1) := by
    exact mul_pos (by norm_num) (by linarith only [sq_nonneg M])
  refine ⟨min (critical-1/2) (10^12*(M^2+1))⁻¹,
    lt_min (sub_pos.mpr hc) (inv_pos.mpr hM),?_⟩
  intro c l p h hl hw
  have hlower := min_le_left (critical-1/2) (10^12*(M^2+1))⁻¹
  have hupper := min_le_right (critical-1/2) (10^12*(M^2+1))⁻¹
  have hc' : 1/2 ≤ c := by linarith only [h,hlower]
  have hgap := rate_gap hc' hl hw
  have hd : critical-c < (10^12*(M^2+1))⁻¹ := by linarith only [h,hupper]
  have hn := mul_lt_mul_of_pos_left hd (mul_pos (by norm_num : (0:ℝ) < 10^12)
    (sq_pos_of_pos hl))
  by_contra! hle
  have ht : 10^12*l^2*(10^12*(M^2+1))⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hM]
    linarith only [mul_self_le_mul_self hl.le hle]
  exact lt_irrefl (1:ℝ) (hgap.trans_lt (hn.trans ht))

/-!
For sufficiency, the determinant parabolas of the critical design have
known roots at both endpoints. At an interior rate their values therefore
give a linear margin in the contrast gap. Mixing with a design strict at
the slow rate gives a comparable margin for all four blocks.
-/

private theorem critical_margins (hp : Weak p critical 0) (hc : 1/2 ≤ c)
    (h : c ≤ critical) (ht : t = (critical-c)/10^5) :
    Margin (left p (ratio c) 0) (20*t) ∧ Margin (right p (ratio c) 0) (20*t) := by
  have hc0 : 0 ≤ c := by linarith only [hc]
  have hw := hp.interpolate hc0 h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := critical_determinants hp
  obtain ⟨hx,hX,hy,hY,_,_,_⟩ := hp.bounds
  have hleft := hw.2.2.1.diagonal
  have hright := hw.2.2.2.diagonal
  have htr : (left p (ratio c) 0).a + 3*(left p (ratio c) 0).b +
      (right p (ratio c) 0).a + 3*(right p (ratio c) 0).b = 4/5 := by
    unfold left right Block.penalize
    ring
  have hdet : ∀ x : ℝ, 9/400 ≤ x^2 →
      80*t ≤ 4/9*c*(critical-c)*x^2 := by
    intro x hx'
    have ha := mul_le_mul hc hx' (by norm_num) hc0
    linarith only [ht,h,mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr h)]
  constructor
  · apply eval_margin hw.2.2.1
    · linarith only [htr,hleft.2,hright.1,hright.2]
    · apply (hdet p.Y (by linarith only [hY,sq_nonneg (p.Y+3/20)])).trans
      apply le_of_eq
      apply mul_left_cancel₀ critical_pos.ne'
      have a := congrArg (fun x => (critical-c)*x) h₁
      have b := congrArg (fun x => c*x) h₃
      simp only [Block.det, left, ratio, Block.penalize] at a b ⊢
      linarith only [a,b]
  · apply eval_margin hw.2.2.2
    · linarith only [htr,hleft.1,hleft.2,hright.2]
    · apply (hdet p.X (by linarith only [hx,sq_nonneg (p.X-1/4)])).trans
      apply le_of_eq
      apply mul_left_cancel₀ critical_pos.ne'
      have a := congrArg (fun x => (critical-c)*x) h₂
      have b := congrArg (fun x => c*x) h₄
      simp only [Block.det, right, ratio, Block.penalize] at a b ⊢
      linarith only [a,b]

private theorem strict_near (hc : 1/2 ≤ c) (he : 0 < ε)
    (h : 10^9*ε ≤ critical-c) : ∃ q, Strict q c ε := by
  obtain ⟨p,hp⟩ := critical_weak
  have hc0 : 0 ≤ c := by linarith only [hc]
  have hc' : c ≤ critical := by linarith only [h,he]
  have hub := hp.contrast_bound critical_nonneg
  have hr : 1 ≤ ratio c := by unfold ratio; linarith only [hc]
  have hr' : ratio c ≤ 7/5 := by unfold ratio; linarith only [hub,hc']
  let t := (critical-c)/10^5
  have ht : 0 ≤ t := by unfold t; linarith only [hc']
  have ht' : t ≤ 1/2 := by unfold t; linarith only [hc,hub]
  have hm : 8*ε < t/20 := by unfold t; linarith only [he,h]
  obtain ⟨ma,mb⟩ := critical_margins hp hc hc' (show t = _ from rfl)
  exact ⟨blend p anchor t,SplitDesign.strict_of_margins (P := .common p)
    ⟨hp.1,hp.2.1⟩ ma mb hr hr' ht ht' he hm⟩

theorem Strict.interpolate (h : Strict p c ε) (hc : 0 < c) (ht : 0 ≤ t)
    (htc : t ≤ c) : Strict p t ε := by
  refine ⟨h.1,h.2.1,Block.strict_of_positive ?_,Block.strict_of_positive ?_⟩
  · intro u v huv
    apply pos_of_mul_pos_right _ hc.le
    have h₁ := h.1.positive u v huv
    have h₂ := h.2.2.1.positive u v huv
    have hm := mul_nonneg ht h₂.le
    have hp : 0 < (c-t)*(left p 1 ε).eval u v + t*(left p (ratio c) ε).eval u v := by
      rcases htc.eq_or_lt with eq|lt
      · rw [eq,sub_self,zero_mul,zero_add]
        exact mul_pos hc h₂
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr lt) h₁) hm
    simp only [left, Block.penalize, Block.eval, ratio] at hp ⊢
    linarith only [hp]
  · intro u v huv
    apply pos_of_mul_pos_right _ hc.le
    have h₁ := h.2.1.positive u v huv
    have h₂ := h.2.2.2.positive u v huv
    have hp : 0 < (c-t)*(right p 1 ε).eval u v + t*(right p (ratio c) ε).eval u v := by
      rcases htc.eq_or_lt with eq|lt
      · rw [eq,sub_self,zero_mul,zero_add]
        exact mul_pos hc h₂
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr lt) h₁) (mul_nonneg ht h₂.le)
    simp only [right, Block.penalize, Block.eval, ratio] at hp ⊢
    linarith only [hp]

/-- An explicit sufficient rate over the entire subcritical interval.
Together with rate_gap this gives the inverse-square-root order near
the endpoint, without asserting an optimal multiplicative constant. -/
theorem strict_at_rate (hc : 0 ≤ c) (hl : 0 < l) (h : 10^12 ≤ l^2*(critical-c)) :
    ∃ p, Strict p c (l^2)⁻¹ := by
  have hl2 := sq_pos_of_pos hl
  have he := inv_pos.mpr hl2
  have hlower : 52/100 < critical := lt_trans (by norm_num [lo]) critical_bracket.1
  have hupper : critical < 1 := lt_trans critical_bracket.2 (by norm_num [hi])
  have hlarge : 10^12 ≤ l^2 := by
    linarith only [h,mul_le_mul_of_nonneg_left (show critical-c ≤ 1 by linarith only [hc,hupper]) hl2.le]
  have hs : 10^9*(l^2)⁻¹ ≤ critical-max c (1/2) := by
    rw [← div_eq_mul_inv, div_le_iff₀ hl2]
    rcases le_total c (1/2) with hle|hle
    · rw [max_eq_right hle]
      linarith only [hlarge,mul_le_mul_of_nonneg_right hlower.le hl2.le]
    · rw [max_eq_left hle]
      linarith only [h]
  obtain ⟨p,hp⟩ := strict_near (le_max_right c (1/2)) he hs
  have hp' := hp.interpolate (lt_of_lt_of_le (by norm_num) (le_max_right c (1/2)))
    hc (le_max_left _ _)
  exact ⟨p,hp'⟩

end
end Mhd.HallContrast
