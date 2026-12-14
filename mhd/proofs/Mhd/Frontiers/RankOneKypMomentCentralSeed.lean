import Mhd.Frontiers.RankOneKypMomentNeighborhood
import Mhd.Frontiers.RankOneKypMomentCentralData

/-! Tighter seed enclosures for the joint speed and transverse quadratic. -/

namespace Mhd.RankOneKypMomentRigidity.Continuation.Central

open RankOneKypCollisionBase RankOneKypCostSaturation Survivors Matrix
open scoped RealInnerProductSpace

noncomputable section

private def Ival (x l u : ℝ) := l ≤ x ∧ x ≤ u

private theorem val (x : ℝ) : Ival x x x := ⟨le_rfl, le_rfl⟩

namespace Ival

variable {x y l u a b : ℝ}

private theorem add (h : Ival x l u) (k : Ival y a b) : Ival (x+y) (l+a) (u+b) :=
  ⟨add_le_add h.1 k.1, add_le_add h.2 k.2⟩

private theorem sub (h : Ival x l u) (k : Ival y a b) : Ival (x-y) (l-b) (u-a) :=
  ⟨sub_le_sub h.1 k.2, sub_le_sub h.2 k.1⟩

private theorem mul (h : Ival x l u) (k : Ival y a b)
    (hl : 0 ≤ l := by norm_num) (ha : 0 ≤ a := by norm_num) : Ival (x*y) (l*a) (u*b) :=
  ⟨mul_le_mul h.1 k.1 ha (hl.trans h.1), mul_le_mul h.2 k.2 (ha.trans k.1) (hl.trans (h.1.trans h.2))⟩

private theorem div (h : Ival x l u) (k : Ival y a b)
    (hl : 0 ≤ l := by norm_num) (ha : 0 < a := by norm_num) : Ival (x/y) (l/b) (u/a) :=
  ⟨div_le_div₀ (hl.trans h.1) h.1 (ha.trans_le k.1) k.2,
    div_le_div₀ (hl.trans (h.1.trans h.2)) h.2 ha k.1⟩

private theorem narrow (h : Ival x l u) (a b : ℝ)
    (ha : a ≤ l := by norm_num) (hb : u ≤ b := by norm_num) : Ival x a b :=
  ⟨ha.trans h.1, h.2.trans hb⟩

end Ival

set_option maxHeartbeats 1800000 in
private theorem construct (p : Point ℝ) (t v : ℝ)
    (hX : Ival p.X 0.34974 0.34976) (hY : Ival p.Y 0.41966 0.41967)
    (hZ : Ival p.Z 0.60781 0.60782) (hP : Ival p.P 0.26113 0.26114)
    (hB : Ival p.B 0.30390 0.30392) (hH : Ival (-p.H) 0.13350 0.13352)
    (hK : Ival (-p.K) 0.04530 0.04532) (ht : Ival t 0.33936 0.33937)
    (hv : Ival v 1.04680 1.04681) :
    let d := seed p t v
    Ival d.a 2.079 2.084 ∧ Ival d.b 0.246 0.249 ∧ Ival d.e 0.341 0.343 ∧
    Ival d.f 1.806 1.812 ∧ Ival d.g 0.381 0.383 ∧ Ival d.j 1.007 1.010 ∧ Ival d.μ 5.274 5.276 := by
  unfold seed
  extract_lets μ D E G gy gz J B δ A F d
  have hμ : Ival μ 5.27485 5.27568 :=
    ((((((val 2).mul hX).add (ht.mul hY)).sub hK).sub (ht.mul hH)).div (ht.mul hY)).narrow _ _
  have hD : Ival D 0.884828 0.884835 := ((val 1).sub (ht.mul ht)).narrow _ _
  have hE : Ival E 1.04747 1.04768 := (((hμ.mul hY).sub (ht.mul hX)).div (val 2)).narrow _ _
  have hG : Ival G 0.20072 0.20083 := ((((hμ.mul ht).mul hY).sub hX).div (val 2)).narrow _ _
  have hy := (hμ.mul (((((val 2).mul hY).add (ht.mul hX)).sub hH).sub (ht.mul hK))).sub (ht.mul hX)
  have hz := hD.mul ((hμ.mul hB).sub hP)
  have he := hE.add (ht.mul hG)
  have hj := (((hμ.mul hD).mul hZ).div (val 4))
  have hJ : Ival J 2.31175 2.31259 :=
    (((((hy.sub ((hv.mul hZ).mul he)).div (((val 2).mul hv).mul hY))).add hj).div (val 2)).narrow _ _
  have hB' : Ival B 1.6023 1.6035 := (hJ.sub hj).narrow _ _
  have hδ : Ival δ 2.58089 2.58095 :=
    ((val 4).sub ((((val 2).mul hv).mul hZ).mul ((val 1).add (ht.mul ht)))).narrow _ _
  have hA : Ival A 4.225 4.2268 :=
    ((((hz.add ((val 4).mul hJ)).add ((hv.mul hY).mul he)).sub
      ((((((hv.mul ht).mul ht).mul hZ).mul hD).mul hZ).div (val 2))).div hδ).narrow _ _
  have hF := hA.sub ((hD.mul hZ).div (val 4))
  have ha : Ival d.a 2.079 2.084 :=
    ((hA.sub ((val 5).mul hY)).sub (((hv.mul hY).mul hY).div (val 4))).narrow _ _
  have hb : Ival d.b 0.246 0.249 :=
    ((hB'.sub ((val 3).mul hY)).sub (((hv.mul hZ).mul hZ).div (val 4))).narrow _ _
  have he' : Ival d.e 0.341 0.343 :=
    ((hE.add (((hv.mul hY).mul hZ).div (val 2))).sub ((val 2).mul hY)).narrow _ _
  have hf : Ival d.f 1.806 1.812 :=
    ((hF.sub ((val 5).mul hY)).sub ((hv.mul hY).mul hY)).narrow _ _
  have hg : Ival d.g 0.381 0.383 :=
    (hG.add (((((val 2).mul hv).mul ht).mul hY).mul hZ)).narrow _ _
  have hj' : Ival d.j 1.007 1.010 :=
    ((hJ.sub ((val 3).mul hY)).sub ((hv.mul (ht.mul hZ)).mul (ht.mul hZ))).narrow _ _
  have hμ' : Ival d.μ 5.27485 5.27568 := hμ
  exact ⟨ha, hb, he', hf, hg, hj', hμ'.narrow _ _⟩

private theorem seed_boxes (c : Root) :
    let w := SplitSeed.anchor c
    Ival w.p.X 0.34974 0.34976 ∧ Ival w.p.Y 0.41966 0.41967 ∧
    Ival w.p.Z 0.60781 0.60782 ∧ Ival w.p.P 0.26113 0.26114 ∧
    Ival w.p.B 0.30390 0.30392 ∧ Ival (-w.p.H) 0.13350 0.13352 ∧
    Ival (-w.p.K) 0.04530 0.04532 ∧ Ival w.t₀ 0.33936 0.33937 ∧
    Ival w.v 1.04680 1.04681 := by
  let p := collision c
  let t := c.w/c.z
  let v := 15/(4*c.W^2)
  have hW : Ival c.W (1892703/10^6) (1892704/10^6) := ⟨c.W_bounds.1.le, c.W_bounds.2.le⟩
  have hA : Ival c.A (1413155/10^6) (1413156/10^6) := ⟨c.A_bounds.1.le, c.A_bounds.2.le⟩
  have hB : Ival c.B (1370641/10^6) (1370642/10^6) := ⟨c.B_bounds.1.le, c.B_bounds.2.le⟩
  have hx : Ival c.x (184788/10^6) (184789/10^6) := ⟨c.x_bounds.1.le, c.x_bounds.2.le⟩
  have hy : Ival (-c.y) (221727/10^6) (221728/10^6) :=
    ⟨by linarith only [c.y_bounds.2], by linarith only [c.y_bounds.1]⟩
  have hz : Ival c.z (321137/10^6) (321138/10^6) := ⟨c.z_bounds.1.le, c.z_bounds.2.le⟩
  have hw : Ival c.w (108982/10^6) (108983/10^6) := ⟨c.w_bounds.1.le, c.w_bounds.2.le⟩
  have ht : Ival t 0.33936 0.33937 := (hw.div hz).narrow _ _
  have hv : Ival v 1.04680 1.04681 := by
    unfold v
    rw [sq]
    exact ((val 15).div ((val 4).mul (hW.mul hW))).narrow _ _
  have hY : Ival p.Y 0.41966 0.41967 := by
    change Ival (-(c.W*c.y)) _ _
    rw [← mul_neg]
    exact (hW.mul hy).narrow _ _
  have hZ : Ival p.Z 0.60781 0.60782 := (hW.mul hz).narrow _ _
  have hn := c.W_pos
  have hinv : v*(4*c.W^2/15) = 1 := by unfold v; field_simp
  have hh : -p.H = v*p.Y*p.Z/2 := by
    have h : (4*c.W^2/15)*(2*1*p.H) = p.Z*(-p.Y) := (collision_zero c).off14
    linear_combination p.H * hinv - v/2 * h
  have hk : -p.K = t*v*p.Y*p.Z/2 := by
    have h : (4*c.W^2/15)*(2*1*p.K) = (t*p.Z)*(-p.Y) := (collision_zero c).off23
    linear_combination p.K * hinv - v/2 * h
  refine ⟨(hW.mul hx).narrow _ _, hY, hZ, (hA.mul hx).narrow _ _, ?_, ?_, ?_, ht, hv⟩
  · change Ival (-(c.B*c.y)) _ _
    rw [← mul_neg]
    exact (hB.mul hy).narrow _ _
  · change Ival (-p.H) _ _
    rw [hh]
    exact (((hv.mul hY).mul hZ).div (val 2)).narrow _ _
  · change Ival (-p.K) _ _
    rw [hk]
    exact ((((ht.mul hv).mul hY).mul hZ).div (val 2)).narrow _ _


def params (w : SplitSeed) (ρ t β d : ℝ) : Params :=
  ⟨w.p.X, w.p.Y, w.p.Z, w.p.P, w.p.B, w.p.H, w.p.K, w.v, w.t₀,
    w.d.a, w.d.b, w.d.e, w.d.f, w.d.g, w.d.j, w.d.μ,
    β, β⁻¹, 1.5+2.5*(ρ-1), t-w.t₀, ρ-1, d⟩

private theorem pivot_bounds {C ρ : ℝ} (c : Root) (hl : 1 ≤ ρ) (hu : ρ ≤ 503/500)
    (hc : c.point.cost ≤ C) (hk : C ≤ ceiling) :
    Ival (pivot C ρ) 0.95528 0.9642 ∧ Ival (pivot C ρ)⁻¹ 1.037 1.047 := by
  have h₁ : 237.8184 ≤ 120*ρ*(7-5*ρ) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ ρ-0.394 by linarith only [hl])]
  have h₂ : 120*ρ*(7-5*ρ) ≤ 240 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hl)
      (show 0 ≤ ρ-0.4 by linarith only [hl])]
  have hd : 0 < 120*ρ*(7-5*ρ) := by linarith only [h₁]
  have he : 120*ρ*(7-5*ρ)*pivot C ρ = C := cost_at_pivot hl (by linarith only [hu])
  have hp : 0.95528 ≤ pivot C ρ := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [h₂, he, hc, c.cost_bounds.1]
  have hq : pivot C ρ ≤ 0.9642 := by
    apply le_of_mul_le_mul_left _ hd
    unfold ceiling at hk
    linarith only [h₁, he, hk]
  have hn : 0 < pivot C ρ := by linarith only [hp]
  exact ⟨⟨hp,hq⟩, (by rw [← one_div]; exact (le_div_iff₀ hn).mpr (by linarith only [hq])),
    (inv_le_iff_one_le_mul₀ hn).mpr (by linarith only [hp])⟩

set_option maxHeartbeats 1100000 in
theorem params_ok {ρ t C : ℝ} (c : Root) (hl : 1 ≤ ρ) (hu : ρ ≤ 503/500)
    (ht : |t-c.w/c.z| ≤ 1/25) (hc : c.point.cost ≤ C) (hk : C ≤ ceiling) :
    (params (SplitSeed.anchor c) ρ t (pivot C ρ) ((C-c.point.cost)/240)).Ok := by
  obtain ⟨hX,hY,hZ,hP,hB,hH,hK,ht₀,hv⟩ := seed_boxes c
  obtain ⟨ha,hb,he,hf,hg,hj,hm⟩ := construct _ _ _ hX hY hZ hP hB hH hK ht₀ hv
  have heq : seed (SplitSeed.anchor c).p (SplitSeed.anchor c).t₀ (SplitSeed.anchor c).v =
      (SplitSeed.anchor c).d := rfl
  rw [heq] at ha hb he hf hg hj hm
  obtain ⟨hβ,hγ⟩ := pivot_bounds c hl hu hc hk
  have hs : |t-(SplitSeed.anchor c).t₀| ≤ 1/25 := ht
  obtain ⟨hs₁,hs₂⟩ := abs_le.mp hs
  unfold ceiling at hk
  constructor <;> simp only [params, Box, Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
  · constructor <;> linarith only [hX.1, hX.2]
  · constructor <;> linarith only [hY.1, hY.2]
  · constructor <;> linarith only [hZ.1, hZ.2]
  · constructor <;> linarith only [hP.1, hP.2]
  · constructor <;> linarith only [hB.1, hB.2]
  · constructor <;> linarith only [hH.1, hH.2]
  · constructor <;> linarith only [hK.1, hK.2]
  · constructor <;> linarith only [hv.1, hv.2]
  · constructor <;> linarith only [ht₀.1, ht₀.2]
  · constructor <;> linarith only [ha.1, ha.2]
  · constructor <;> linarith only [hb.1, hb.2]
  · constructor <;> linarith only [he.1, he.2]
  · constructor <;> linarith only [hf.1, hf.2]
  · constructor <;> linarith only [hg.1, hg.2]
  · constructor <;> linarith only [hj.1, hj.2]
  · constructor <;> linarith only [hm.1, hm.2]
  · constructor <;> linarith only [hβ.1, hβ.2]
  · constructor <;> linarith only [hγ.1, hγ.2]
  · constructor <;> linarith only [hl, hu]
  · constructor <;> linarith only [hs₁, hs₂]
  · constructor <;> linarith only [hl, hu]
  · constructor <;> linarith only [hc, hk, c.cost_bounds.1]

end
end Mhd.RankOneKypMomentRigidity.Continuation.Central
