import Mhd.Frontiers.RankOneKypMomentCeiling
import Mathlib.Analysis.Convex.Topology

/-! A linear cut separating full moments from the closed convex hull
of compatible point masses. No pencil or sign assumptions on the atoms. -/

namespace Mhd.RankOneKypMomentRigidity.Ceiling

open Matrix RankOneKypCollisionBase Filter
open Mixture (Plane)
open Noise (pair dot)
open scoped RealInnerProductSpace MatrixOrder Topology

noncomputable section

variable {p q : Point ℝ} {t : ℝ}

private def tail (q : Point ℝ) := q.Y^2 + q.Z^2 + q.P^2 + q.B^2 + q.H^2 + q.K^2
private def size (p : Point ℝ) := p.X^2 + tail p

private def dist (p q : Point ℝ) :=
  (q.Y-p.Y)^2 + (q.Z-p.Z)^2 + (q.P-p.P)^2 + (q.B-p.B)^2 + (q.H-p.H)^2 + (q.K-p.K)^2

private theorem tail_le (p q : Point ℝ) : tail q ≤ 2 * (dist p q + tail p) := by
  unfold tail dist
  linarith only [sq_nonneg (q.Y-2*p.Y),sq_nonneg (q.Z-2*p.Z),sq_nonneg (q.P-2*p.P),
    sq_nonneg (q.B-2*p.B),sq_nonneg (q.H-2*p.H),sq_nonneg (q.K-2*p.K)]

private theorem four (a b c d : ℝ) : (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  linarith only [sq_nonneg (a+b-c-d),sq_nonneg (a-b),sq_nonneg (c-d)]

private theorem scale_sq (ht : t^2 ≤ 1) (x : ℝ) : (t*x)^2 ≤ x^2 := by
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) ht

private theorem scale_diff (ht : t^2 ≤ 1) (x : ℝ) : ((1-t^2)*x)^2 ≤ x^2 :=
  scale_sq (pow_le_one₀ (sub_nonneg.mpr ht) (sub_le_self _ (sq_nonneg _))) x

/-- The first equation bounds X by the other coordinates, even far from p. -/
private theorem control (ht : t^2 ≤ 1) (hq : q.g₁ t = 0) :
    q.X^2 ≤ 4*tail q ∧ (m₂ q t)^2 ≤ 20*tail q := by
  have h : q.X^2 + (m₁ q t)^2 + ((1-t^2)*q.Z-q.P)^2 =
      (q.K+t*(q.Y+q.H))^2 + ((1-t^2)*q.Z)^2 + q.P^2 := by
    unfold m₁
    unfold Point.g₁ at hq
    linear_combination 2 * hq
  have hx : q.X^2 ≤ 4*tail q := by
    unfold tail
    linarith only [h,sq_nonneg (m₁ q t),sq_nonneg ((1-t^2)*q.Z-q.P),
      four q.K (t*q.Y) (t*q.H) 0,scale_sq ht q.Y,scale_sq ht q.H,scale_diff ht q.Z,
      sq_nonneg q.Z,sq_nonneg q.P,sq_nonneg q.B]
  refine ⟨hx,?_⟩
  unfold m₂ tail at *
  linarith only [hx,four q.Y q.H (t*q.X) (t*q.K),scale_sq ht q.X,scale_sq ht q.K,
    sq_nonneg q.Z,sq_nonneg q.P,sq_nonneg q.B]

private def coeff (p q : Point ℝ) (t : ℝ) :=
  (m₂ q t+p.Y)^2 + ((1-t^2)*q.B)^2 + ((1-t^2)*p.Z)^2 + p.Y^2 + (t*p.Y)^2

private theorem coeff_le (ht : t^2 ≤ 1) (hm : (m₂ q t)^2 ≤ 20*tail q) :
    coeff p q t ≤ 86*(dist p q + size p) := by
  have hl : coeff p q t ≤ 41*tail q + 4*tail p := by
    unfold coeff tail at *
    linarith only [hm,sq_nonneg (m₂ q t-p.Y),scale_diff ht q.B,scale_diff ht p.Z,scale_sq ht p.Y,
      sq_nonneg q.Y,sq_nonneg q.Z,sq_nonneg q.P,sq_nonneg q.H,sq_nonneg q.K,
      sq_nonneg p.Z,sq_nonneg p.P,sq_nonneg p.B,sq_nonneg p.H,sq_nonneg p.K]
  unfold size
  linarith only [hl,tail_le p q,sq_nonneg p.X,show 0 ≤ dist p q by unfold dist; positivity]

/-- Subtract the two second equations. The coefficient of ΔX is fixed,
and the other five coefficients have controlled squared norm. -/
private theorem control_diff (hp : p.g₂ t = 0) (hq : q.g₂ t = 0) :
    (p.Y*t)^2*(q.X-p.X)^2 ≤ coeff p q t * dist p q := by
  let f := ![-(m₂ q t+p.Y),(1-t^2)*q.B,(1-t^2)*p.Z,-p.Y,-(t*p.Y)]
  let g := ![q.Y-p.Y,q.Z-p.Z,q.B-p.B,q.H-p.H,q.K-p.K]
  have he : p.Y*t*(q.X-p.X) = ∑ i, f i * g i := by
    simp [Fin.sum_univ_five,f,g,m₂,cons_val_two,cons_val_three,cons_val_four]
    unfold Point.g₂ at hp hq
    linear_combination hq - hp
  have hf : ∑ i, f i ^ 2 = coeff p q t := by
    simp [Fin.sum_univ_five,f,coeff,cons_val_two,cons_val_three,cons_val_four]
    ring
  have hg : ∑ i, g i ^ 2 ≤ dist p q := by
    simp [Fin.sum_univ_five,g,dist,cons_val_two,cons_val_three,cons_val_four]
    linarith only [sq_nonneg (q.P-p.P)]
  rw [← mul_pow,he,← hf]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ f g).trans
    (mul_le_mul_of_nonneg_left hg (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private def bound (p : Point ℝ) (t : ℝ) := (86+16*(p.Y*t)^2)*(1+size p)

private theorem estimate (ht : t^2 ≤ 1) (hp : p.g₂ t = 0)
    (h₁ : q.g₁ t = 0) (h₂ : q.g₂ t = 0) :
    (p.Y*t)^2*(q.X-p.X)^2 ≤ bound p t * dist p q := by
  obtain ⟨hx,hm⟩ := control ht h₁
  have hd : 0 ≤ dist p q := by unfold dist; positivity
  have hs : 0 ≤ size p := by unfold size tail; positivity
  unfold bound
  rcases le_total (dist p q) 1 with h|h
  · apply (control_diff hp h₂).trans
    apply mul_le_mul_of_nonneg_right _ hd
    apply (coeff_le ht hm).trans
    exact mul_le_mul (by linarith only [sq_nonneg (p.Y*t)]) (add_le_add_left h _)
      (add_nonneg hd hs) (by positivity)
  · have hx' : (q.X-p.X)^2 ≤ 16*(1+size p)*dist p q := by
      have hsize := mul_le_mul_of_nonneg_left h hs
      unfold size at *
      linarith only [sq_nonneg (q.X+p.X),hx,tail_le p q,hsize,sq_nonneg p.X]
    apply (mul_le_mul_of_nonneg_left hx' (sq_nonneg _)).trans
    linarith only [mul_nonneg (add_nonneg zero_le_one hs) hd]

abbrev Mat8 := Matrix (Fin 8) (Fin 8) ℝ

/-- Point masses satisfying only the two compatibility equations. -/
def atoms (t : ℝ) : Set Mat8 :=
  {S | ∃ q : Point ℝ, q.g₁ t = 0 ∧ q.g₂ t = 0 ∧ S = vecMulVec q.vec q.vec}

private def err (S : Mat8) (i : Fin 8) (x : ℝ) := S i i - 2*x*S i 0 + x^2*S 0 0

private def rest (S : Mat8) (p : Point ℝ) :=
  err S 2 p.Y + err S 3 p.Z + err S 4 p.P + err S 5 p.B + err S 6 p.H + err S 7 p.K

/-- A family of linear cuts indexed by a point satisfying just g₂ = 0.
All the constants are independent of the support of a putative mixture. -/
def cut (p : Point ℝ) (t : ℝ) (S : Mat8) :=
  bound p t * rest S p - (p.Y*t)^2 * err S 1 p.X

private theorem err_vec (q : Point ℝ) (i : Fin 8) (x : ℝ) :
    err (vecMulVec q.vec q.vec) i x = (q.vec i-x)^2 := by
  change q.vec i*q.vec i - 2*x*(q.vec i*1) + x^2*(1*1) = _
  ring

private theorem valid_atom (ht : t^2 ≤ 1) (hp : p.g₂ t = 0) :
    atoms t ⊆ {S | 0 ≤ cut p t S} := by
  rintro _ ⟨q,h₁,h₂,rfl⟩
  change 0 ≤ cut _ _ _
  simp only [cut,rest,err_vec]
  exact sub_nonneg.mpr (estimate ht hp h₁ h₂)

private theorem err_add (S T : Mat8) (a b : ℝ) (i : Fin 8) (x : ℝ) :
    err (a • S + b • T) i x = a * err S i x + b * err T i x := by
  simp only [err,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

private theorem cut_add (S T : Mat8) (a b : ℝ) :
    cut p t (a • S + b • T) = a * cut p t S + b * cut p t T := by
  simp only [cut,rest,err_add]
  ring

theorem valid_cut (ht : t^2 ≤ 1) (hp : p.g₂ t = 0) {S : Mat8}
    (h : S ∈ closedConvexHull ℝ (atoms t)) : 0 ≤ cut p t S := by
  refine closedConvexHull_min (valid_atom ht hp) ?_ ?_ h
  · intro U hU V hV a b ha hb _
    change 0 ≤ cut p t _
    rw [cut_add]
    exact add_nonneg (mul_nonneg ha hU) (mul_nonneg hb hV)
  · apply isClosed_le continuous_const
    unfold cut rest err
    fun_prop

theorem cut_shift (p : Point ℝ) (t d e : ℝ) :
    cut p t (noise (shift p t d) e).S =
      bound p t * (t*d)^2 - (p.Y*t)^2 * (d^2+e^2) := by
  let r (x y z : ℝ) := ⟪pair x y,pair x y⟫ - 2*z*⟪pair x y,pair 1 0⟫ +
    z^2*⟪pair 1 0,pair 1 0⟫
  change bound p t * (r p.Y 0 p.Y + r p.Z 0 p.Z + r p.P 0 p.P + r p.B 0 p.B +
    r (p.H+t*d) 0 p.H + r p.K 0 p.K) - (p.Y*t)^2 * r (p.X-d) e p.X = _
  simp only [r,dot]
  ring

theorem x_variance (p : Point ℝ) (e : ℝ) :
    let s := noise p e
    ⟪s.X,s.X⟫ - s.mean s.X ^ 2 = e^2 := by
  simp only [Moments.mean,noise,Noise.perturb,dot]
  ring

/-- The cut at the original anchor already separates. Its positive term
is quadratic in d and the X variance is at least d times m₁. -/
theorem separated (c : Root) :
    let p := collision c
    let t := c.w/c.z
    ∀ᶠ d in 𝓝[>] (0 : ℝ),
      let e := Real.sqrt (variance p t d)
      let s := noise (shift p t d) e
      0 < d ∧ d*m₁ p t ≤ ⟪s.X,s.X⟫ - s.mean s.X ^ 2 ∧ s.S.rank = 2 ∧
        cut p t s.S < 0 ∧ s.S ∉ closedConvexHull ℝ (atoms t) ∧
        ∀ W : ℝ, c.W < W → W^2 < 11000^2 →
          t*d/(p.Z*p.Y) ≤ (4*c.W^2/15)⁻¹ - (4*W^2/15)⁻¹ → s.Full W t := by
  intro p t
  have ht : 0 < t := div_pos c.w_pos c.z_pos
  have ht' : t ≤ 1 := (div_le_one c.z_pos).mpr (by linarith only [c.w_bounds.2,c.z_bounds.1])
  have hy : 0 < p.Y := neg_pos.mpr (mul_neg_of_pos_of_neg c.W_pos c.y_neg)
  have hm : 0 < m₁ p t := first_pos c
  have hk : ∀ᶠ d in 𝓝 (0 : ℝ), bound p t * t^2 * d < (p.Y*t)^2 * m₁ p t := by
    apply (show ContinuousAt (fun d => bound p t * t^2 * d) 0 by fun_prop).eventually_lt
      continuousAt_const
    simp only [mul_zero]
    positivity
  filter_upwards [uniform c,hk.filter_mono nhdsWithin_le_nhds] with d h hk
  obtain ⟨hd,hv,_,hr,hf⟩ := h
  let e := Real.sqrt (variance p t d)
  let s := noise (shift p t d) e
  have he : d*m₁ p t ≤ e^2 := hv.trans_eq (Real.sq_sqrt ((mul_pos hd hm).le.trans hv)).symm
  have hc : cut p t s.S < 0 := by
    unfold s
    rw [cut_shift]
    linarith only [mul_lt_mul_of_pos_right hk hd,
      mul_le_mul_of_nonneg_left (he.trans (le_add_of_nonneg_left (sq_nonneg d))) (sq_nonneg (p.Y*t))]
  refine ⟨hd,?_,hr,hc,?_,hf⟩
  · exact he.trans_eq (x_variance _ _).symm
  · exact fun h => hc.not_ge (valid_cut (pow_le_one₀ ht.le ht') (collision_products c).2 h)

/-- Full R and the nine-test subsystem at the price C, with a fixed
separating cut and the exact trace. -/
structure Witness (c : Root) (C : ℝ) (s : Moments Plane) : Prop where
  full : s.Full (Real.sqrt (C/64)) (c.w/c.z)
  nine : s.Nine (C/240) 1 (c.w/c.z)
  rank : s.S.rank = 2
  negative : cut (collision c) (c.w/c.z) s.S < 0
  outside : s.S ∉ closedConvexHull ℝ (atoms (c.w/c.z))
  trace : s.tau (C/240) (c.w/c.z) = 4/5 * (C-c.point.cost)/C

private theorem price (c : Root) : 4*c.W^2/15 = c.point.cost/240 := by
  change 4*c.W^2/15 = (32*c.W^2*1*(7-5*1))/240
  ring

private theorem trace (c : Root) {C : ℝ} (hC : 0 < C) (d e : ℝ) :
    (noise (shift (collision c) (c.w/c.z) d) e).tau (C/240) (c.w/c.z) =
      4/5 * (C-c.point.cost)/C := by
  have h : (1+(c.w/c.z)^2)*(collision c).Z^2 + 2*(collision c).Y^2 =
      4/5 * (c.point.cost/240) := by
    rw [← price]
    linarith only [(collision_zero c).budgets.1,(collision_zero c).budgets.2]
  simp only [Moments.tau,noise,Noise.perturb,shift,dot,mul_zero,add_zero]
  simp only [← sq,h]
  field_simp

private theorem pivot_gap {β γ : ℝ} (hb : 0 < β) (hg : β < γ) (hu : γ < 1) :
    γ-β ≤ β⁻¹ - γ⁻¹ := by
  have hγ := hb.trans hg
  have h : β*γ ≤ 1 := mul_le_one₀ (hg.trans hu).le hγ.le hu.le
  apply le_of_mul_le_mul_left _ (mul_pos hb hγ)
  rw [show β*γ*(β⁻¹-γ⁻¹) = γ-β by field_simp]
  exact mul_le_of_le_one_left (sub_nonneg.mpr hg.le) h

/-- The X variance can be at least a fixed positive multiple of the price
increase. In particular a uniform little-o bound is impossible. -/
theorem sharp (c : Root) :
    ∃ a : ℝ, 0 < a ∧ ∀ C : ℝ, c.point.cost < C → C < 240 →
      ∃ s : Moments Plane, Witness c C s ∧ a*(C-c.point.cost) ≤ ⟪s.X,s.X⟫ - s.mean s.X ^ 2 := by
  let p := collision c
  let t := c.w/c.z
  have ht : 0 < t := div_pos c.w_pos c.z_pos
  have hy : 0 < p.Y := neg_pos.mpr (mul_neg_of_pos_of_neg c.W_pos c.y_neg)
  have hz : 0 < p.Z := mul_pos c.W_pos c.z_pos
  obtain ⟨δ,hδ,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (separated c)
  change 0 < δ at hδ
  let k := min δ (p.Z*p.Y/t)
  have hk : 0 < k := lt_min hδ (by positivity)
  have hm : 0 < m₁ p t := first_pos c
  refine ⟨k*m₁ p t/240,by positivity,?_⟩
  intro C hl hu
  let β := c.point.cost/240
  let γ := C/240
  let W := Real.sqrt (C/64)
  have hC : 0 < C := by linarith only [c.cost_bounds.1,hl]
  have hb : 0 < β := by unfold β; linarith only [c.cost_bounds.1]
  have hg : β < γ := by unfold β γ; linarith only [hl]
  have hγ : γ < 1 := by unfold γ; linarith only [hu]
  have hw₂ : W^2 = C/64 := Real.sq_sqrt (by positivity)
  have hw : c.W < W := by
    apply (Real.lt_sqrt c.W_pos.le).mpr
    linarith only [hl,price c]
  have hw' : W^2 < 11000^2 := by linarith only [hw₂,hu]
  have hp : 4*W^2/15 = γ := by unfold γ; rw [hw₂]; ring
  let d := k*(γ-β)
  have hd : 0 < d := mul_pos hk (sub_pos.mpr hg)
  have hd' : d < δ := (mul_lt_of_lt_one_right hk
    (show γ-β < 1 by linarith only [hγ,hb])).trans_le (min_le_left _ _)
  obtain ⟨_,hv,hr,hneg,hout,hf⟩ := hs (a := d) ⟨hd,hd'⟩
  have hgap : t*d/(p.Z*p.Y) ≤ β⁻¹ - γ⁻¹ := by
    apply le_trans _ (pivot_gap hb hg hγ)
    apply (div_le_iff₀ (mul_pos hz hy)).mpr
    have h := (le_div_iff₀ ht).mp (show k ≤ p.Z*p.Y/t from min_le_right _ _)
    unfold d
    linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hg.le)]
  have hfull := hf W hw hw' (by rw [price c,hp]; exact hgap)
  have h₉ := hfull.nine
  rw [hp] at h₉
  refine ⟨_,⟨hfull,h₉,hr,hneg,hout,trace c hC _ _⟩,le_trans ?_ hv⟩
  change k*m₁ p t/240*(C-c.point.cost) ≤ d*m₁ p t
  unfold d γ β
  exact le_of_eq (by ring)

/-- At the rational ceiling the separated solution has strictly positive
variance and trace, but still lies strictly below the remote cutoff. -/
theorem at_ceiling (c : Root) :
    let C : ℝ := 229268907503/10^9
    ∃ s : Moments Plane, Witness c C s ∧ s.mean s.X ^ 2 < ⟪s.X,s.X⟫ ∧
      0 < s.tau (C/240) (c.w/c.z) ∧ s.tau (C/240) (c.w/c.z) < 1/50000000 := by
  intro C
  have hl : c.point.cost < C := by unfold C; linarith only [c.cost_bounds.2]
  have hc : 0 < C := by unfold C; norm_num
  obtain ⟨a,ha,h⟩ := sharp c
  obtain ⟨s,hs,hv⟩ := h C hl (by unfold C; norm_num)
  refine ⟨s,hs,sub_pos.mp ((mul_pos ha (sub_pos.mpr hl)).trans_le hv),?_⟩
  rw [hs.trace]
  refine ⟨div_pos (mul_pos (by norm_num) (sub_pos.mpr hl)) hc,(div_lt_iff₀ hc).mpr ?_⟩
  unfold C
  linarith only [c.cost_bounds.1]

end
end Mhd.RankOneKypMomentRigidity.Ceiling
