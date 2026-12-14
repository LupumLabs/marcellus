import Mhd.Frontiers.RankOneKypMomentIndependence
import Mhd.Frontiers.RankOneKypMomentSplit
import Mhd.Frontiers.RankOneKypMomentSurvivorsModel

/-! At any higher price the full relaxation allows X variance at the
collision ratios. The other six coordinates stay deterministic. -/

namespace Mhd.RankOneKypMomentRigidity.Ceiling

open Matrix RankOneKypCollisionBase Filter
open Mixture (Plane)
open scoped RealInnerProductSpace MatrixOrder Kronecker Topology

noncomputable section

open Noise (pair dot)

/-- Only X receives independent noise. -/
def noise (p : Point ℝ) (e : ℝ) := Noise.perturb p e 0 0

variable {p : Point ℝ} {e d β γ t : ℝ}

theorem rank_two (p : Point ℝ) (he : 0 < e) : (noise p e).S.rank = 2 := by
  apply Mixture.rank_two_of_minor _ ![0,1]
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_fin_two]
  change ⟪pair 1 0, pair 1 0⟫ * ⟪pair p.X e, pair p.X e⟫ -
    ⟪pair 1 0, pair p.X e⟫ * ⟪pair p.X e, pair 1 0⟫ ≠ 0
  simp only [dot, zero_mul, mul_zero, add_zero, one_mul, mul_one, add_sub_cancel_left]
  exact (mul_pos he he).ne'

private def lift (M : Pencil ℝ) : Pencil Plane := Matrix.of fun i j => pair (M i j) 0

private theorem left (p : Point ℝ) (e β : ℝ) :
    (noise p e).L14 β 1 = lift (p.M14 β 1) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [Moments.L14,noise, Noise.perturb, lift,Point.M14,block,cons_val_two,Noise.sub,Noise.scale,Noise.neg]

private theorem right (p : Point ℝ) (e β t : ℝ) :
    (noise p e).L23 β 1 t = lift (p.M23 β 1 t) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [Moments.L23,noise, Noise.perturb, lift,Point.M23,block,cons_val_two,Noise.sub,Noise.scale,Noise.neg]

private theorem tensor_psd {M N : Pencil ℝ} (hm : M.PosSemidef) (hn : N.PosSemidef) :
    (tensor (lift M) (lift N)).PosSemidef := by
  have h : tensor (lift M) (lift N) = M ⊗ₖ N := by
    ext i j
    simp [tensor,lift,dot,kroneckerMap_apply]
  rw [h]
  exact hm.kronecker hn

private theorem weighted {M : Pencil ℝ} (hm : M.PosSemidef) {a b : ℝ} (ha : 0 ≤ a) :
    (Moments.weighted (pair a b) (lift M)).PosSemidef := by
  have h : Moments.weighted (pair a b) (lift M) = a • M := by
    ext i j
    simp [Moments.weighted,lift,dot]
  rw [h]
  exact hm.smul ha

private theorem schur {a b f x y : ℝ} (hb : 0 < β)
    (h : (block a f b x y β).PosSemidef) :
    (Moments.schur (lift (block a f b x y β))).PosSemidef := by
  let D : Matrix (Fin 2) (Fin 3) ℝ := !![β,0,-x; 0,β,-y]
  have he : Moments.schur (lift (block a f b x y β)) =
      β⁻¹ • (D * block a f b x y β * Dᴴ) := by
    ext i j
    apply mul_left_cancel₀ hb.ne'
    rw [Matrix.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ hb.ne']
    fin_cases i <;> fin_cases j <;>
      simp [Moments.schur,lift,block,dot,D,Matrix.mul_apply,Fin.sum_univ_three,cons_val_two] <;>
      ring
  rw [he]
  exact (h.mul_mul_conjTranspose_same D).smul (by positivity)

/-- Split the extra Schur slack between (x,-y) and (x,y). Only the latter
changes the off-diagonal. The pivot stays fixed at its new value γ. -/
private theorem open_block {a b f x y k : ℝ} (hb : 0 < β) (hg : β < γ)
    (ha : β*a = x^2) (hd : β*b = (-y)^2) (hf : β*f = x*(-y))
    (hk : 0 ≤ k) (hk' : k ≤ β⁻¹ - γ⁻¹) :
    (block a (f + 2*k*x*y) b x (-y) γ).PosSemidef := by
  let u := ![x,-y,γ]
  let v := ![x,-y,(0:ℝ)]
  let w := ![x,y,(0:ℝ)]
  have hγ := hb.trans hg
  have h₁ : a = β⁻¹*x^2 := by rw [← ha,inv_mul_cancel_left₀ hb.ne']
  have h₂ : b = β⁻¹*(-y)^2 := by rw [← hd,inv_mul_cancel_left₀ hb.ne']
  have h₃ : f = β⁻¹*(x*(-y)) := by rw [← hf,inv_mul_cancel_left₀ hb.ne']
  have he : block a (f + 2*k*x*y) b x (-y) γ =
      γ⁻¹ • vecMulVec u (star u) + (β⁻¹ - γ⁻¹ - k) • vecMulVec v (star v) +
      k • vecMulVec w (star w) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [block,vecMulVec,u,v,w,cons_val_two,h₁,h₂,h₃] <;>
      field_simp <;> ring
  rw [he]
  exact (((posSemidef_vecMulVec_self_star u).smul (by positivity)).add
    ((posSemidef_vecMulVec_self_star v).smul (sub_nonneg.mpr hk'))).add
    ((posSemidef_vecMulVec_self_star w).smul hk)

/-- Lower X by d and raise H by td. The second product is unchanged. -/
def shift (p : Point ℝ) (t d : ℝ) : Point ℝ :=
  {p with X := p.X-d, H := p.H+t*d}

private theorem pencils (hp : p.ZeroBlocks β 1 t) (hb : 0 < β) (hg : β < γ)
    (ht : 0 < t) (hz : 0 < p.Z) (hy : 0 < p.Y) (hd : 0 < d)
    (hk : t*d/(p.Z*p.Y) ≤ β⁻¹ - γ⁻¹) :
    ((shift p t d).M14 γ 1).PosSemidef ∧ ((shift p t d).M23 γ 1 t).PosSemidef := by
  constructor
  · have he : 2*1*(p.H+t*d) = 2*1*p.H+2*(t*d/(p.Z*p.Y))*p.Z*p.Y := by
      field_simp
    simp only [Point.M14,shift,he]
    exact open_block hb hg hp.top14 hp.bot14 hp.off14 (by positivity) hk
  · simpa only [Point.M23,shift,mul_zero,zero_mul,add_zero] using
      open_block hb hg hp.top23 hp.bot23 hp.off23 (le_refl 0) (sub_nonneg.mpr (inv_anti₀ hb hg.le))

private def cone (u : Plane) := |u 1| ≤ u 0

private theorem cone_pair (a b : ℝ) : cone (pair a b) ↔ |b| ≤ a := Iff.rfl

private theorem cone_inner {u v : Plane} (hu : cone u) (hv : cone v) : 0 ≤ ⟪u,v⟫ := by
  have h := mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)
  rw [← abs_mul] at h
  have hd : ⟪u,v⟫ = u 0 * v 0 + u 1 * v 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct,Fin.sum_univ_two,mul_comm]
  rw [hd]
  linarith only [(abs_le.mp h).1]

private theorem cone_weighted {u : Plane} {M : Pencil ℝ} (hu : cone u) (hm : M.PosSemidef) :
    (Moments.weighted u (lift M)).PosSemidef := by
  have h : u = pair (u 0) (u 1) := by ext i; fin_cases i <;> rfl
  rw [h]
  exact weighted hm ((abs_nonneg _).trans hu)

def m₁ (p : Point ℝ) (t : ℝ) := p.X+p.K+t*(p.Y+p.H)
def m₂ (p : Point ℝ) (t : ℝ) := p.Y+p.H+t*(p.X+p.K)

private def room (p : Point ℝ) (W t : ℝ) :=
  min p.X (min (m₁ p t) (min (m₂ p t) (min (3*W/4-p.X) (1/5-p.H-p.K))))

private theorem room_pos (c : Root) :
    0 < room (collision c) c.W (c.w/c.z) := by
  let p := collision c
  let t := c.w/c.z
  have ht : 0 < t := div_pos c.w_pos c.z_pos
  have ht' : t < 1 := (div_lt_one c.z_pos).mpr (by linarith only [c.w_bounds.2,c.z_bounds.1])
  have hX : 0 < p.X := mul_pos c.W_pos c.x_pos
  have hY : 0 < p.Y := neg_pos.mpr (mul_neg_of_pos_of_neg c.W_pos c.y_neg)
  have hZ : 0 < p.Z := mul_pos c.W_pos c.z_pos
  have hP : 0 < p.P := mul_pos c.A_pos c.x_pos
  have hB : 0 < p.B := neg_pos.mpr (mul_neg_of_pos_of_neg c.B_pos c.y_neg)
  have hd : 0 < 1-t^2 := by linarith only [ht',mul_lt_mul_of_pos_left ht' ht]
  have h₁ : 0 < m₁ p t := pos_of_mul_pos_right
    ((sub_eq_zero.mp (collision_products c).1).trans_gt (mul_pos (mul_pos hd hZ) hP)) hX.le
  have h₂ : 0 < m₂ p t := pos_of_mul_pos_right
    ((sub_eq_zero.mp (collision_products c).2).trans_gt (mul_pos (mul_pos hd hZ) hB)) hY.le
  have hb : 0 < 4*c.W^2/15 := by have := c.W_pos; positivity
  have hH : p.H ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ hb
    have h : 4*c.W^2/15*(2*1*p.H) = p.Z*(-p.Y) := (collision_zero c).off14
    linarith only [h,mul_pos hZ hY]
  have hK : p.K ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ hb
    have h : 4*c.W^2/15*(2*1*p.K) = t*p.Z*(-p.Y) := (collision_zero c).off23
    linarith only [h,mul_pos (mul_pos ht hZ) hY]
  have hu : 0 < 3*c.W/4-p.X := by
    change 0 < 3*c.W/4-c.W*c.x
    linarith only [mul_lt_mul_of_pos_left c.x_bounds.2 c.W_pos,c.W_pos]
  exact lt_min hX (lt_min h₁ (lt_min h₂ (lt_min hu (by linarith only [hH,hK]))))

private theorem scalar {W : ℝ} (c : Root) (hw : c.W < W)
    (hd : 0 < d) (he : 0 < e) (hr : d+e < room (collision c) c.W (c.w/c.z)) :
    ∀ a ∈ (noise (shift (collision c) (c.w/c.z) d) e).scalars W (c.w/c.z), cone a := by
  let p := collision c
  let t := c.w/c.z
  have ht : 0 < t := div_pos c.w_pos c.z_pos
  have ht' : t ≤ 1 := (div_le_one c.z_pos).mpr (by linarith only [c.w_bounds.2,c.z_bounds.1])
  have hc : ∀ a ∈ (pointMass p).scalars c.W t, 0 ≤ a := by
    intro a ha
    have hs := (full_attainment c).scalar _ ha 1 (by simp [Moments.scalars,pointMass])
    simpa using hs
  simp only [Moments.scalars,pointMass,smul_eq_mul,mul_one,abs_of_pos ht,List.forall_mem_cons] at hc
  obtain ⟨_,_,hy,_,_,hz,hz',hp,hp',hb,hb',_,hu,hv,hw',_⟩ := hc
  change d+e < room p c.W t at hr
  simp only [room,lt_min_iff,m₁,m₂] at hr
  obtain ⟨hX,hm,hn,huX,hHK⟩ := hr
  change ∀ a ∈ (noise (shift p t d) e).scalars W t, cone a
  simp only [Moments.scalars,noise, Noise.perturb, shift,Noise.sub,Noise.add,Noise.scale,abs_of_pos ht,List.forall_mem_cons,
    cone_pair,mul_one,mul_zero,sub_zero,add_zero,zero_add,abs_zero,abs_of_pos he,
    abs_of_pos (mul_pos ht he),zero_sub,abs_neg]
  refine ⟨zero_le_one,by linarith only [hX],?_,?_,?_,hz,hz',hp,hp',hb,hb',?_,?_,?_,?_,?_,by simp⟩
  · exact hy
  · linarith only [hm,mul_pos (mul_pos ht ht) hd]
  · linarith only [hn,hd,mul_le_mul_of_nonneg_right ht' he.le]
  · linarith only [huX,hd,hw]
  · linarith only [hu,hw]
  · linarith only [hv,hw]
  · linarith only [hw',hw]
  · linarith only [hHK,mul_le_mul_of_nonneg_right ht' hd.le,he]

/-- The drop in the first product is exactly the variance to inject. -/
def variance (p : Point ℝ) (t d : ℝ) := d * (m₁ p t + (1-t^2)*(p.X-d))

theorem second (p : Point ℝ) (t d : ℝ) : (shift p t d).g₂ t = p.g₂ t := by
  simp only [Point.g₂,shift]
  ring

private theorem products (h₁ : p.g₁ t = 0) (h₂ : p.g₂ t = 0)
    (he : e^2 = variance p t d) :
    (noise (shift p t d) e).g₁ t = 0 ∧ (noise (shift p t d) e).g₂ t = 0 := by
  simp only [Moments.g₁,Moments.g₂,noise, Noise.perturb, shift,Noise.add,Noise.scale,dot]
  unfold Point.g₁ at h₁
  unfold Point.g₂ at h₂
  unfold variance m₁ at he
  constructor <;> linarith only [h₁,h₂,he]

theorem first_pos (c : Root) : 0 < m₁ (collision c) (c.w/c.z) :=
  (room_pos c).trans_le ((min_le_right _ _).trans (min_le_left _ _))

/-- The admissible size of the shift is uniform except for the explicit
condition on the increase in the pivot. -/
theorem uniform (c : Root) :
    let p := collision c
    let t := c.w/c.z
    ∀ᶠ d in 𝓝[>] (0 : ℝ),
      let e := Real.sqrt (variance p t d)
      let s := noise (shift p t d) e
      0 < d ∧ d*m₁ p t ≤ variance p t d ∧ 0 < e ∧ s.S.rank = 2 ∧
        ∀ W : ℝ, c.W < W → W^2 < 11000^2 →
          t*d/(p.Z*p.Y) ≤ (4*c.W^2/15)⁻¹ - (4*W^2/15)⁻¹ → s.Full W t := by
  intro p t
  have ht : 0 < t := div_pos c.w_pos c.z_pos
  have ht' : t < 1 := (div_lt_one c.z_pos).mpr (by linarith only [c.w_bounds.2,c.z_bounds.1])
  have hsmall : ∀ᶠ d in 𝓝 (0 : ℝ), d + Real.sqrt (variance p t d) < room p c.W t := by
    apply (show ContinuousAt (fun d => d + Real.sqrt (variance p t d)) 0 by
      unfold variance; fun_prop).eventually_lt continuousAt_const
    simpa [variance] using room_pos c
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0),
    hsmall.filter_mono nhdsWithin_le_nhds] with d hd hr
  have hd' : 0 < d := hd
  have hx : d < p.X := (lt_of_le_of_lt (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hr).trans_le
    (min_le_left _ _)
  have h : 0 < 1-t^2 := by linarith only [ht',mul_lt_mul_of_pos_left ht' ht]
  have hlower : d*m₁ p t ≤ variance p t d :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_pos h (sub_pos.mpr hx)).le) hd'.le
  have hv := (mul_pos hd' (first_pos c)).trans_le hlower
  let e := Real.sqrt (variance p t d)
  let q := shift p t d
  have he : 0 < e := Real.sqrt_pos.mpr hv
  refine ⟨hd',hlower,he,rank_two q he,?_⟩
  intro W hw hu hk
  let β := 4*c.W^2/15
  let γ := 4*W^2/15
  have hw' := c.W_pos.trans hw
  have hw₂ := pow_lt_pow_left₀ hw c.W_pos.le (by decide : (2:ℕ) ≠ 0)
  have hb : 0 < β := by have := c.W_pos; unfold β; positivity
  have hg : β < γ := by unfold β γ; linarith only [hw₂]
  have hy : 0 < p.Y := neg_pos.mpr (mul_neg_of_pos_of_neg c.W_pos c.y_neg)
  have hz : 0 < p.Z := mul_pos c.W_pos c.z_pos
  have ha : ∀ a ∈ (noise q e).scalars W t, cone a := scalar c hw hd he hr
  obtain ⟨hl,hr'⟩ := pencils (collision_zero c) hb hg ht hz hy hd hk
  obtain ⟨h₁,h₂⟩ := products (collision_products c).1 (collision_products c).2 (Real.sq_sqrt hv.le)
  have hc := full_attainment c
  have hcost := hc.cost
  simp only [pointMass,Real.inner_apply] at hcost
  refine ⟨hw',⟨hc.frequency.1.trans hw₂.le,hu⟩,
    ⟨hc.transverse.1,hc.transverse.2.trans (by linarith only [hw₂])⟩,?_,?_,?_,h₁,h₂,?_,
    fun a h b k => cone_inner (ha a h) (ha b k),?_,?_⟩
  · simp only [noise, Noise.perturb, shift,dot,mul_zero,add_zero]
    exact hcost.trans (by linarith only [hw₂])
  · rw [left]
    exact schur (hb.trans hg) hl
  · rw [right]
    exact schur (hb.trans hg) hr'
  · constructor
    · rw [left]; exact tensor_psd hl hl
    · rw [left,right]; exact tensor_psd hl hr'
    · rw [right]; exact tensor_psd hr' hr'
  · rw [left]
    exact fun a h => cone_weighted (ha a h) hl
  · rw [right]
    exact fun a h => cone_weighted (ha a h) hr'

/-- At every permitted higher frequency, every sufficiently small positive
shift gives a rank-two solution of full R. Only X has nonzero variance. -/
theorem full_above (c : Root) {W : ℝ} (hw : c.W < W) (hu : W^2 < 11000^2) :
    let p := collision c
    let t := c.w/c.z
    ∀ᶠ d in 𝓝[>] (0 : ℝ),
      let e := Real.sqrt (variance p t d)
      let s := noise (shift p t d) e
      0 < d ∧ 0 < e ∧ s.Full W t ∧ s.S.rank = 2 := by
  intro p t
  let β := 4*c.W^2/15
  let γ := 4*W^2/15
  have hb : 0 < β := by have := c.W_pos; unfold β; positivity
  have hg : β < γ := by
    unfold β γ
    linarith only [pow_lt_pow_left₀ hw c.W_pos.le (by decide : (2:ℕ) ≠ 0)]
  have hk : ∀ᶠ d in 𝓝 (0 : ℝ), t*d/(p.Z*p.Y) < β⁻¹ - γ⁻¹ := by
    apply (show ContinuousAt (fun d => t*d/(p.Z*p.Y)) 0 by fun_prop).eventually_lt continuousAt_const
    simpa using sub_pos.mpr ((inv_lt_inv₀ (hb.trans hg) hb).mpr hg)
  filter_upwards [uniform c,hk.filter_mono nhdsWithin_le_nhds] with d h hk
  exact ⟨h.1,h.2.2.1,h.2.2.2.2 W hw hu hk.le,h.2.2.2.1⟩

end
end Mhd.RankOneKypMomentRigidity.Ceiling
