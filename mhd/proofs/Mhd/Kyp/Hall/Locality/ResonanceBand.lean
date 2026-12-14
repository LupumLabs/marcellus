import Mhd.Kyp.Hall.Locality.ResonanceRate

/-!
# A numerical rate barrier from contrast one onwards

The two parity ramps in the perturbed tests have explicit moments. Bounding
the coefficients of the resulting quadratic polynomials in `c - 1` gives
one inverse-distance obstruction over the entire ray `1 ≤ c`.
-/

namespace Mhd.Kyp.Hall.Locality.DefectResonance
noncomputable section

open Matrix Mhd.HallCycle Mhd.Kyp.Hall.Model

private def moment (q b d e : ℝ) : ℝ := q * (16*q + 12*b + 8*d + 4*e)

private theorem residual_first (c p u v w q b d e : ℝ) :
    (∑ i, (4*scale c*(H 1 (shape p u v w) i - H 0 (shape p u v w) i) -
      ramp (shape q b d e) i)^2) =
    8*(scale c*p + 4*q)^2 + 112*q^2 := by
  simp only [H, Cycle.H, Cycle.C, Fin.add_def, Fin.sub_def, Pi.neg_apply]
  norm_num [Fin.sum_univ_succ, Cycle.coefficient, ramp, shape]
  ring

private theorem residual_second (q b d e : ℝ) :
    (∑ i, (4*C (ramp (shape q b d e)) i)^2) = 1152*q^2 := by
  simp only [C, Cycle.C, Fin.add_def, Fin.sub_def]
  norm_num [Fin.sum_univ_succ, ramp, shape]
  ring

private theorem ramp_moments (q b d e : ℝ) :
    (∑ i, shape q b d e i * ramp (shape q b d e) i) = -moment q b d e ∧
    (∑ i, (ramp (shape q b d e) i)^2) = 240*q^2 := by
  constructor <;> norm_num [Fin.sum_univ_succ, ramp, shape, moment] <;> ring

private theorem supply_deform (a c : ℝ) (x : State 9) :
    let f : Field := fun i => x (2,i)
    supply (deform a c x) = (scale c)^2 * supply x +
      7/5 * (2*scale c*(c-a)*(∑ i, f i * ramp f i) +
        (c-a)^2*(∑ i, (ramp f i)^2)) := by
  simp only [supply, Cycle.supply, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [deform, correction, Matrix.cons_val]
  ring

private theorem residual_formula (z c p u v w q b d e : ℝ) (x y : State 9)
    (hx : (fun i => x (0,i)) = shape p u v w) (hx' : (fun i => x (2,i)) = 0)
    (hy : (fun i => y (0,i)) = 0) (hy' : (fun i => y (2,i)) = shape q b d e) :
    let r := drift c x - correction y
    let s := drift c y + z • correction x
    z * (r ⬝ᵥ r) + s ⬝ᵥ s =
      z * (8*(scale c*p + 4*q)^2 + 112*q^2) + 1152*q^2 := by
  have h0 : ramp 0 = 0 := by ext; simp [ramp]
  have h1 (k : ℝ) : H k 0 = 0 := by ext; simp [H, Cycle.H, Cycle.C]
  have h2 : C 0 = 0 := by ext; simp [C, Cycle.C]
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four]
  simp [drift, correction, Matrix.cons_val, hx, hx', hy, hy', h0, h1, h2, ← sq]
  rw [residual_first, residual_second]

private theorem supply_formula (a z c q b d e : ℝ) (x y : State 9)
    (hx' : (fun i => x (2,i)) = 0) (hy' : (fun i => y (2,i)) = shape q b d e) :
    z * supply (deform a c x) + supply (deform a c y) =
      (scale c)^2 * (z*supply x + supply y) +
        7/5*(-2*scale c*(c-a)*moment q b d e + (c-a)^2*(240*q^2)) := by
  have h0 : ramp 0 = 0 := by ext; simp [ramp]
  obtain ⟨h,k⟩ := ramp_moments q b d e
  have hs (v : State 9) (f : Field) (hv : (fun i => v (2,i)) = f) :
      supply (deform a c v) = (scale c)^2 * supply v +
        7/5 * (2*scale c*(c-a)*(∑ i, f i * ramp f i) +
          (c-a)^2*(∑ i, (ramp f i)^2)) := by
    subst f
    exact supply_deform a c v
  rw [hs x _ hx', hs y _ hy', h, k, h0]
  simp
  ring

private theorem residual_bound {c z p q : ℝ} (hc : 1 ≤ c) (hz : z ≤ 14/5)
    (hp : -13 ≤ p) (hp' : p ≤ -129/10) (hq : 62 ≤ q) (hq' : q ≤ 626/10) :
    z * (8*(scale c*p + 4*q)^2 + 112*q^2) + 1152*q^2 ≤
    5770000 + 250000*(c-1)^2 := by
  have hq2 := pow_le_pow_left₀ (by linarith only [hq]) hq' 2
  have h1 : 0 ≤ 17*p + 4*q := by linarith only [hp,hq]
  have h2 : 17*p + 4*q ≤ 32 := by linarith only [hp',hq']
  have h3 : p^2 ≤ 13^2 := by
    nlinarith only [hp,hp']
  have h4 : 0 ≤ -p*(c-1) :=
    mul_nonneg (by linarith only [hp']) (sub_nonneg.mpr hc)
  have h5 : (scale c*p + 4*q)^2 ≤ 32^2 + 104^2*(c-1)^2 := by
    unfold scale
    linarith only [pow_le_pow_left₀ h1 h2 2, mul_nonneg h1 h4,
      mul_le_mul_of_nonneg_right h3 (sq_nonneg (c-1))]
  have h6 := mul_le_mul_of_nonneg_right hz
    (show 0 ≤ 8*(scale c*p + 4*q)^2 + 112*q^2 by positivity)
  linarith only [h6,h5,hq2,sq_nonneg (c-1)]

private theorem moment_bounds {q b d e : ℝ}
    (hq : 62 ≤ q) (hq' : q ≤ 626/10) (hb : 0 ≤ b) (hb' : b ≤ 78)
    (hd : 0 ≤ d) (hd' : d ≤ 45) (he : 0 ≤ e) (he' : e ≤ 12) :
    61000 ≤ moment q b d e ∧ moment q b d e ≤ 147000 := by
  have hq0 : 0 ≤ q := by linarith only [hq]
  have h1 : 992 ≤ 16*q + 12*b + 8*d + 4*e := by linarith only [hq,hb,hd,he]
  have h2 : 16*q + 12*b + 8*d + 4*e ≤ 2346 := by linarith only [hq',hb',hd',he']
  unfold moment
  constructor
  · linarith only [mul_le_mul hq h1 (by norm_num) hq0]
  · linarith only [mul_le_mul hq' h2 (by positivity) (by norm_num)]

private theorem supply_bound {a c q K S : ℝ} (ha : 1 ≤ a) (ha' : a ≤ 1021/1000)
    (hc : 1 ≤ c) (hq : 62 ≤ q) (hq' : q ≤ 626/10)
    (hk : 61000 ≤ K) (hk' : K ≤ 147000) (hs : S < -18767) :
    (scale c)^2 * S + 7/5*(-2*scale c*(c-a)*K + (c-a)^2*(240*q^2)) ≤
    -5270000 - 1000000*(c-1)^2 := by
  have hq2 := pow_le_pow_left₀ (by linarith only [hq]) hq' 2
  have hu := sub_nonneg.mpr hc
  have hv := sub_nonneg.mpr ha
  have hv' : a-1 ≤ 21/1000 := by linarith only [ha']
  have hd : (c-a)^2 ≤ (c-1)^2 + (21/1000)^2 := by
    linarith only [mul_nonneg hu hv, pow_le_pow_left₀ hv hv' 2]
  have hd' := mul_le_mul hd hq2 (sq_nonneg _) (by positivity)
  have ht : 0 ≤ scale c := by unfold scale; linarith only [hc]
  have hu' := mul_le_mul_of_nonneg_left hk (mul_nonneg ht hu)
  have hv'' := mul_le_mul_of_nonneg_left
    (mul_le_mul hv' hk' (by linarith only [hk]) (by norm_num)) ht
  have hs' := mul_le_mul_of_nonneg_left hs.le (sq_nonneg (scale c))
  unfold scale at hu' hv'' hs' ⊢
  linarith only [hs',hd',hu',hv'',hu,sq_nonneg (c-1)]

/-- A sharp change in the necessary rate occurs near the resonant contrast.
The numerical constant is uniform over the entire half-line from one. -/
theorem rate_lower_bound {z c l : ℝ} (hz : z ∈ window) (hp : polynomial z = 0)
    (hc : 1 ≤ c) {B : Storage 9} (hs : LiveSymm B) (hw : Weak c l B) :
    37/10 < |l| * |c - contrast z| := by
  obtain ⟨x,y,p,u,v,w,q,b,d,e,hx,hy,gx,gy,hn,hx₀,hx₂,hy₀,hy₂,
    hp₁,hp₂,hq,hq',hb,hb',hd,hd',he,he'⟩ := amplitude_separator hz hp
  have hz₀ : 0 ≤ z := by linarith only [hz.1]
  have hz₁ : z ≤ 14/5 := by linarith only [hz.2]
  obtain ⟨ha,ha'⟩ := contrast_bounds hz
  obtain ⟨hk,hk'⟩ := moment_bounds hq hq' hb hb' hd hd' he he'
  have h := certificate_nonneg hz₀ hx hy gx gy hs hw
  unfold certificate at h
  dsimp only at h
  rw [residual_formula z c p u v w q b d e x y hx₀ hx₂ hy₀ hy₂,
    supply_formula _ _ _ _ _ _ _ _ _ hx₂ hy₂] at h
  have hr := residual_bound hc hz₁ hp₁ hp₂ hq hq'
  have ht := supply_bound (by linarith only [ha] : 1 ≤ contrast z)
    (by linarith only [ha']) hc hq hq' hk hk' hn
  rw [← abs_mul]
  by_contra! hle
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
  rw [sq_abs] at hsq
  have hm := mul_le_mul_of_nonneg_left hr (sq_nonneg (l*(c-contrast z)))
  have hm' := mul_le_mul_of_nonneg_right hsq
    (show 0 ≤ 5770000 + 250000*(c-1)^2 by positivity)
  linarith only [h,ht,hm,hm',sq_nonneg (c-1)]

/-- Dense weak feasibility at contrast one on the eighteen-site cycle
requires rate magnitude greater than 176. -/
theorem contrast_one_rate {l : ℝ} {B : Storage 9} (hs : LiveSymm B) (hw : Weak 1 l B) :
    176 < |l| := by
  obtain ⟨z,hz,hp⟩ := root_unique.exists
  obtain ⟨ha,ha'⟩ := contrast_bounds hz
  have h := rate_lower_bound hz hp le_rfl hs hw
  rw [abs_of_neg (by linarith only [ha] : 1 - contrast z < 0)] at h
  by_contra! hl
  have hu := mul_le_mul hl
    (by linarith only [ha'] : -(1 - contrast z) ≤ 21/1000)
    (by linarith only [ha]) (by norm_num)
  linarith only [hu,h]

/-- At any prescribed rate budget `L`, the band of half-width `3.7/L`
around one fixed algebraic contrast is excluded, restricted to `c ≥ 1`. -/
theorem forbidden_band :
    ∃ a : ℝ, IsAlgebraic ℚ a ∧ 10209803/10^7 < a ∧ a < 10209804/10^7 ∧
      ∀ L : ℝ, 0 < L → ∀ c : ℝ, 1 ≤ c → |c-a| ≤ (37/10)/L →
        ∀ l : ℝ, |l| ≤ L → ∀ B : Storage 9, LiveSymm B → ¬ Weak c l B := by
  obtain ⟨z,hz,hp⟩ := root_unique.exists
  obtain ⟨lo,hi⟩ := contrast_bounds hz
  refine ⟨contrast z,algebraic hp,lo,hi,?_⟩
  intro L hL c hc hd l hl B hs hw
  have h := mul_le_mul_of_nonneg_right hl (abs_nonneg (c-contrast z))
  rw [mul_comm L] at h
  exact (rate_lower_bound hz hp hc hs hw).not_ge (h.trans ((le_div_iff₀ hL).mp hd))

end
end Mhd.Kyp.Hall.Locality.DefectResonance
