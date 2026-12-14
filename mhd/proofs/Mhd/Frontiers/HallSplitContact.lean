import Mhd.Certificates.Arithmetic.NonnegBounds
import Mhd.Frontiers.HallContrastContact
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination

/-!
# The exceptional contact for split Hall designs

The two slow null directions are (1,u) and (1,-v). Dependence of the
mixed-coordinate gradients fixes v as a function of u. The slow null
equations then determine both trailing diagonals, hence Z and L.
Requiring the fast right block to vanish fixes the fast design and rate.
Only the fast left determinant remains to be solved.
-/

namespace Mhd.HallContrast
open Mhd.Certificates (NonnegBounds)
noncomputable section

structure SplitContact where
  p : Design
  q : Design
  r : ℝ
  u : ℝ
  v : ℝ
  t : ℝ
  hz : p.Z = q.Z
  hl : p.L = q.L
  hx : q.X = 1/4
  hy : q.Y = 7/20 - r*q.Z
  hw : q.L = r/4
  hZ : 5068/10000 ≤ q.Z ∧ q.Z ≤ 507/1000
  hr : 13539/10000 ≤ r ∧ r ≤ 1354/1000
  hu : 61/1000 ≤ u ∧ u ≤ 62/1000
  hv : 335/1000 ≤ v ∧ v ≤ 336/1000
  ht : 637/100 ≤ t ∧ t ≤ 639/100
  dependent : (u^2+3*u/2)*(1+v/2) = v^2
  slowLeft : (left p 1 0).RankOne
  slowRight : (right p 1 0).RankOne
  fastLeft : (left q r 0).RankOne
  fastRight : right q r 0 = ⟨0,0,0⟩
  slowLeft_zero : (left p 1 0).eval 1 u = 0
  slowRight_zero : (right p 1 0).eval 1 (-v) = 0
  fastLeft_zero : (left q r 0).eval 1 t = 0

namespace SplitContact

theorem hp (A : SplitContact) : (left A.p 1 0).Weak ∧ (right A.p 1 0).Weak :=
  ⟨A.slowLeft.1,A.slowRight.1⟩

theorem hq (A : SplitContact) : (left A.q A.r 0).Weak ∧ (right A.q A.r 0).Weak := by
  refine ⟨A.fastLeft.1,?_⟩
  rw [A.fastRight]
  intro x y
  simp [Block.eval]

private def slope (u : ℝ) :=
  let w := u*(u+3/2)
  (w + Real.sqrt (w^2+16*w))/4

private def den (u v : ℝ) := (3/4+u)*(3+v*v)-(3+u*u)*(v+v*v/4)
private def B (u v : ℝ) := (3-v*v-8*v)/(10*den u v)
private def H (u v : ℝ) := (3+8*u-u*u)/(10*den u v)
private def Z (u v : ℝ) := 1/2+(u*u*B u v+v*v*H u v)/4
private def R (u v : ℝ) := 1+v*(4+v)*H u v

private def residual (u : ℝ) :=
  let v := slope u
  let r := R u v
  let m := r*Z u v
  (4*m-2)*((14/5-4*m)/3)-(r*(m-3/5))*(r*(m-3/5))

private def loU : ℝ := 0.06172264769370069025071545293713624490408241
private def hiU : ℝ := 0.06172264769370069025071545293713624490408242

private theorem slope_eq {u : ℝ} (hu : 0 ≤ u) :
    (u^2+3*u/2)*(1+slope u/2) = (slope u)^2 := by
  have h := Real.sq_sqrt (show 0 ≤ (u*(u+3/2))^2+16*(u*(u+3/2)) by positivity)
  unfold slope
  dsimp only
  linarith only [h]

private theorem slope_mono : MonotoneOn slope (Set.Ici 0) := by
  intro a ha b _ hab
  change 0 ≤ a at ha
  have h : a*(a+3/2) ≤ b*(b+3/2) :=
    mul_le_mul hab (by linarith) (by linarith) (ha.trans hab)
  have h' : 0 ≤ a*(a+3/2) := by positivity
  exact div_le_div_of_nonneg_right (add_le_add h (Real.sqrt_le_sqrt
    (add_le_add (pow_le_pow_left₀ h' h 2) (by linarith only [h])))) (by norm_num)

private theorem slope_lo :
    NonnegBounds (slope loU)
      0.335505527706230243519195548658581153793072772087 0.335505527706230243519195548658581153793072772088 := by
  unfold slope loU
  dsimp only
  refine ⟨by norm_num,?_,?_⟩
  · rw [le_div_iff₀ (by norm_num), ← sub_le_iff_le_add']
    apply Real.le_sqrt_of_sq_le
    norm_num
  · rw [div_le_iff₀ (by norm_num), ← le_sub_iff_add_le', Real.sqrt_le_iff]
    norm_num

private theorem slope_hi :
    NonnegBounds (slope hiU)
      0.335505527706230243519195548658581153793072802526 0.335505527706230243519195548658581153793072802527 := by
  unfold slope hiU
  dsimp only
  refine ⟨by norm_num,?_,?_⟩
  · rw [le_div_iff₀ (by norm_num), ← sub_le_iff_le_add']
    apply Real.le_sqrt_of_sq_le
    norm_num
  · rw [div_le_iff₀ (by norm_num), ← le_sub_iff_add_le', Real.sqrt_le_iff]
    norm_num

open Mhd.Certificates.NonnegBounds

private theorem slope_window {u : ℝ} (hu : u ∈ Set.Icc loU hiU) :
    NonnegBounds u loU hiU ∧
      NonnegBounds (slope u)
        (0.335505527706230243519195548658581153793072772087)
        (0.335505527706230243519195548658581153793072802527) := by
  have ha : 0 ≤ loU := by norm_num [loU]
  have hb := ha.trans hu.1
  exact ⟨⟨ha,hu.1,hu.2⟩,⟨by norm_num,slope_lo.lo.trans (slope_mono ha hb hu.1),
    (slope_mono hb (hb.trans hu.2) hu.2).trans slope_hi.hi⟩⟩

local macro "slow_bounds " u:ident v:ident hD:ident hB:ident hH:ident hZ:ident hR:ident : tactic =>
  `(tactic| (
    have uu := ($u).mul $u
    have vv := ($v).mul $v
    have $hD := (((lit (3/4)).add $u).mul ((lit 3).add vv)).sub
      (((lit 3).add uu).mul (($v).add (vv.div (lit 4))))
    have $hB := (((lit 3).sub vv).sub ((lit 8).mul $v)).div ((lit 10).mul $hD)
    have $hH := (((lit 3).add ((lit 8).mul $u)).sub uu).div ((lit 10).mul $hD)
    have $hZ := (lit (1/2)).add (((uu.mul $hB).add (vv.mul $hH)).div (lit 4))
    have $hR := (lit 1).add ((($v).mul ((lit 4).add $v)).mul $hH)
    ))

/-- The data needed to evaluate the asymptotic coefficient. -/
structure ContactBounds (a b r₀ z₀ y₀ t₀ : ℝ) : Prop where
  u : NonnegBounds a 0.06172264769370069025071545293713624 0.06172264769370069025071545293713625
  v : NonnegBounds b 0.33550552770623024351919554865858115 0.33550552770623024351919554865858116
  r : NonnegBounds r₀ 1.35395449285129646773361289786933204 1.35395449285129646773361289786933205
  z : NonnegBounds z₀ 0.50686124843714066888699097652488828 0.50686124843714066888699097652488829
  y : NonnegBounds y₀ 0.3393639377749138141357589422440028 0.33936393777491381413575894224400281
  t : NonnegBounds t₀ 6.37891732750778455902331769525772455 6.37891732750778455902331769525772456

set_option maxHeartbeats 1600000 in
private theorem window {u : ℝ} (hu : u ∈ Set.Icc loU hiU) :
    let v := slope u
    0 < den u v ∧ 0 < B u v ∧ 0 < H u v ∧
    (5068/10000 ≤ Z u v ∧ Z u v ≤ 507/1000) ∧
    (13539/10000 ≤ R u v ∧ R u v ≤ 1354/1000) ∧
    (686266/10^6 ≤ R u v*Z u v ∧ R u v*Z u v ≤ 686268/10^6) ∧
    (0.530931739276944701600419346803998067866 < 3*(R u v-1)/2 ∧
      3*(R u v-1)/2 < 0.530931739276944701600419346803998067867) ∧
    ContactBounds u v (R u v) (Z u v) (7/20-3*B u v/4)
      (R u v*(R u v*Z u v-3/5) / ((14/5-4*(R u v*Z u v))/3)) := by
  obtain ⟨s,w⟩ := slope_window hu
  unfold loU hiU at s
  slow_bounds s w hd hb hh hz hr
  have hm := hr.mul hz
  refine ⟨lt_of_lt_of_le (by norm_num) hd.lo,lt_of_lt_of_le (by norm_num) hb.lo,
    lt_of_lt_of_le (by norm_num) hh.lo,
    ⟨le_trans (by norm_num) hz.lo,le_trans hz.hi (by norm_num)⟩,
    ⟨le_trans (by norm_num) hr.lo,le_trans hr.hi (by norm_num)⟩,
    ⟨le_trans (by norm_num) hm.lo,le_trans hm.hi (by norm_num)⟩,⟨?_,?_⟩,⟨s.widen,w.widen,?_,?_,?_,?_⟩⟩
  · exact lt_of_lt_of_le (by norm_num) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub hr.lo (le_refl (1:ℝ))) (by norm_num)) (by norm_num))
  · exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub hr.hi (le_refl (1:ℝ))) (by norm_num)) (by norm_num))
      (by norm_num)
  · exact hr.widen
  · exact hz.widen
  · exact ((lit (7/20)).sub (((lit 3).mul hb).div (lit 4))).widen
  · exact ((hr.mul (hm.sub (lit (3/5)))).div
      (((lit (14/5)).sub ((lit 4).mul hm)).div (lit 3))).widen

local macro "fast_bounds " hz:ident hr:ident a:ident b:ident : tactic =>
  `(tactic| (
    have m := ($hr).mul $hz
    have d := ($hr).mul (m.sub (lit (3/5)))
    have $a := (((lit 4).mul m).sub (lit 2)).mul
      (((lit (14/5)).sub ((lit 4).mul m)).div (lit 3))
    have $b := d.mul d))

set_option maxHeartbeats 1200000 in
private theorem residual_lo : 0 ≤ residual loU := by
  have s : NonnegBounds loU loU loU := lit _ (by norm_num [loU])
  unfold loU at s
  have w := slope_lo
  slow_bounds s w hd hb hh hz hr
  fast_bounds hz hr a b
  exact sub_nonneg.mpr (b.hi.trans (le_trans (by norm_num) a.lo))

set_option maxHeartbeats 1200000 in
private theorem residual_hi : residual hiU ≤ 0 := by
  have s : NonnegBounds hiU hiU hiU := lit _ (by norm_num [hiU])
  unfold hiU at s
  have w := slope_hi
  slow_bounds s w hd hb hh hz hr
  fast_bounds hz hr a b
  exact sub_nonpos.mpr (a.hi.trans (le_trans (by norm_num) b.lo))

private theorem root : ∃ u ∈ Set.Icc loU hiU, residual u = 0 := by
  apply intermediate_value_Icc' (show loU ≤ hiU by norm_num [loU,hiU])
    (f := residual) _ ⟨residual_hi,residual_lo⟩
  have hs : Continuous slope := by unfold slope; fun_prop
  have hd : ∀ u ∈ Set.Icc loU hiU, 10 * den u (slope u) ≠ 0 :=
    fun u hu => (mul_pos (by norm_num) (window hu).1).ne'
  have hb : ContinuousOn (fun u => B u (slope u)) (Set.Icc loU hiU) := by
    unfold B
    exact ContinuousOn.div (by fun_prop) (by unfold den; fun_prop) hd
  have hh : ContinuousOn (fun u => H u (slope u)) (Set.Icc loU hiU) := by
    unfold H
    exact ContinuousOn.div (by fun_prop) (by unfold den; fun_prop) hd
  unfold residual R Z
  dsimp only; fun_prop

private theorem slow_equations {u v : ℝ} (hd : 0 < den u v) :
    (3+u^2)*B u v+(3+v^2)*H u v = 4/5 ∧
    (3/4+u)*B u v+(v+v^2/4)*H u v = 1/10 := by
  unfold B H
  constructor <;> field_simp <;> unfold den <;> ring

private theorem factor {M : Block} {b t : ℝ}
    (hb : 0 < b) (ha : M.a = b*t^2) (hc : M.b = b) (hd : M.d = -b*t) :
    M.RankOne ∧ M.eval 1 t = 0 := by
  refine ⟨⟨?_,?_,Or.inr (hc.symm ▸ hb)⟩,?_⟩
  · intro x y
    unfold Block.eval
    rw [ha,hc,hd]
    linarith only [mul_nonneg hb.le (sq_nonneg (t*x-y))]
  · unfold Block.det
    rw [ha,hc,hd]
    ring
  · unfold Block.eval
    rw [ha,hc,hd]
    ring

private def slow (u v : ℝ) : Design :=
  ⟨1/4+v*v*H u v/4, -7/20+3*B u v/4, Z u v, R u v/4⟩

private def fast (u v : ℝ) : Design :=
  ⟨1/4, 7/20-R u v*Z u v, Z u v, R u v/4⟩

private theorem slow_factor {u v : ℝ} (hd : 0 < den u v) (hb : 0 < B u v) (hh : 0 < H u v) :
    ((left (slow u v) 1 0).RankOne ∧ (left (slow u v) 1 0).eval 1 u = 0) ∧
    ((right (slow u v) 1 0).RankOne ∧ (right (slow u v) 1 0).eval 1 (-v) = 0) := by
  obtain ⟨a,b⟩ := slow_equations hd
  exact ⟨factor hb (by simp [left,slow,Block.penalize,Z]; ring)
    (by simp [left,slow,Block.penalize]; ring)
    (by simp [left,slow,Block.penalize,R]; linarith only [b]),
    factor hh (by simp [right,slow,Block.penalize]; ring)
    (by simp [right,slow,Block.penalize,Z]; linarith only [a])
    (by simp [right,slow,Block.penalize,R]; ring)⟩

private theorem fast_factor {q : Design} {r : ℝ}
    (hx : q.X = 1/4) (hy : q.Y = 7/20-r*q.Z) (hw : q.L = r/4)
    (hr : 13539/10000 ≤ r ∧ r ≤ 1354/1000)
    (hm : 686266/10^6 ≤ r*q.Z ∧ r*q.Z ≤ 686268/10^6)
    (he : (4*(r*q.Z)-2)*((14/5-4*(r*q.Z))/3) =
      r*(r*q.Z-3/5)*(r*(r*q.Z-3/5))) :
    let t := r*(r*q.Z-3/5) / ((14/5-4*(r*q.Z))/3)
    (637/100 ≤ t ∧ t ≤ 639/100) ∧ (left q r 0).RankOne ∧
      (left q r 0).eval 1 t = 0 := by
  let j := (14/5-4*(r*q.Z))/3
  let e := r*(r*q.Z-3/5)
  have hj : 0 < j := by unfold j; linarith only [hm.2]
  have heq : e = j*(e/j) := (mul_div_cancel₀ _ hj.ne').symm
  refine ⟨⟨?_,?_⟩,factor (t := e/j) hj ?_ ?_ ?_⟩
  · rw [le_div_iff₀ hj]
    unfold j
    linarith only [hm.1, mul_le_mul hr.1 (le_refl (r*q.Z-3/5))
      (by linarith only [hm.1]) (by linarith only [hr.1])]
  · rw [div_le_iff₀ hj]
    unfold j
    linarith only [hm.2,mul_le_mul hr.2 (le_refl (r*q.Z-3/5))
      (by linarith only [hm.1]) (by norm_num)]
  · rw [show (left q r 0).a = 4*(r*q.Z)-2 by simp [left,Block.penalize,hx]; ring]
    apply mul_right_cancel₀ hj.ne'
    change (4*(r*q.Z)-2)*j = e*e at he
    rw [he]
    conv_lhs => rw [heq]
    ring
  · simp [left,Block.penalize,hy,j]
    ring
  · simp [left,Block.penalize,hy,hw]
    linarith only [show r*(r*q.Z-3/5) = j*(e/j) from heq]

abbrev Enclosure (A : SplitContact) :=
  ContactBounds A.u A.v A.r A.q.Z (-A.p.Y) A.t

end SplitContact

open SplitContact in
theorem splitContact_bracket : ∃ A : SplitContact,
    (0.530931739276944701600419346803998067866 < 3*(A.r-1)/2 ∧
    3*(A.r-1)/2 < 0.530931739276944701600419346803998067867) ∧ A.Enclosure := by
  obtain ⟨u,hu,he⟩ := root
  let v := slope u
  obtain ⟨hd,hb,hh,hz,hr,hm,hc,box⟩ := window hu
  obtain ⟨⟨a,a'⟩,⟨b,b'⟩⟩ := slow_factor hd hb hh
  obtain ⟨ht,d,d'⟩ := fast_factor (q := fast u v) rfl rfl rfl hr hm (sub_eq_zero.mp he)
  obtain ⟨s,w⟩ := slope_window hu
  unfold loU hiU at s
  refine ⟨⟨slow u v,fast u v,R u v,u,v,_,rfl,rfl,rfl,rfl,rfl,hz,hr,
    ⟨le_trans (by norm_num) s.lo,le_trans s.hi (by norm_num)⟩,
    ⟨le_trans (by norm_num) w.lo,le_trans w.hi (by norm_num)⟩,ht,slope_eq (s.nn.trans s.lo),
    a,b,d,?_,a',b',d'⟩,hc,?_⟩
  · simp [right,Block.penalize,fast]
    constructor <;> ring
  · rw [show 7/20-3*B u (slope u)/4 = -(slow u v).Y by unfold slow v; simp; ring] at box
    exact box

theorem splitContact_exists : Nonempty SplitContact :=
  ⟨splitContact_bracket.choose⟩

end
end Mhd.HallContrast
