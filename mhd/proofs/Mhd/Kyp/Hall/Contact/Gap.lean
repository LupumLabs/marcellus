import Mhd.Kyp.Hall.Contact.DualBounds
import Mhd.Certificates.Arithmetic.Enclosure

/-! Bound the quadratic support loss directly using the three rank-one blocks.
All secants are evaluated without dividing by the contrast gap. -/

namespace Mhd.HallContrast.Continuation

open Mhd.Certificates
noncomputable section

private theorem velocity (v : Vec) (hv : InBox v) (i : Fin 7) :
    Bounds (v i) (center i - 0.001) (center i + 0.001) := by
  obtain ⟨hl,hu⟩ := abs_le.mp (hv i)
  constructor <;> linarith

private structure Speeds (v : Vec) : Prop where
  x : Band.Holds ⟨272,293,10000⟩ (v 0)
  y : Band.Holds ⟨15,36,10000⟩ (v 1)
  j : Band.Holds ⟨407,428,10000⟩ (v 2)
  h : Band.Holds ⟨165,186,10000⟩ (v 3)
  z : Band.Holds ⟨1947,1968,10000⟩ (v 4)
  l : Band.Holds ⟨-2222,-2201,10000⟩ (v 5)
  e : Band.Holds ⟨3904,3925,10000⟩ (v 6)

private theorem speeds (v : Vec) (hv : InBox v) : Speeds v := by
  have h0 : center 0 = 0.0282668 := rfl
  have h1 : center 1 = 0.0025733 := rfl
  have h2 : center 2 = 0.0417561 := rfl
  have h3 : center 3 = 0.0175392 := rfl
  have h4 : center 4 = 0.1957544 := rfl
  have h5 : center 5 = -0.2211308 := rfl
  have h6 : center 6 = 0.3914248 := rfl
  constructor <;> refine ⟨by norm_num, (velocity v hv _).widen ?_ ?_⟩ <;>
    norm_num [h0,h1,h2,h3,h4,h5,h6]

private structure Weights (A : SplitContact) : Prop where
  u : Band.Holds ⟨617,618,10000⟩ A.u
  v : Band.Holds ⟨3355,3356,10000⟩ A.v
  t : Band.Holds ⟨6378,6379,1000⟩ A.t
  a : Band.Holds ⟨1167,1168,1000⟩ (1+A.v/2)
  c : Band.Holds ⟨494,495,10000⟩ A.C
  d : Band.Holds ⟨142,143,10000⟩ A.D
  e : Band.Holds ⟨2652,2653,1000⟩ A.E
  f : Band.Holds ⟨519,520,10000⟩ A.F

private theorem weights (A : SplitContact) (ha : A.Enclosure) : Weights A := by
  have hw := SplitContact.weights ha
  constructor <;> refine ⟨by norm_num, ?_⟩
  · exact ha.u.bounds.widen (by norm_num) (by norm_num)
  · exact ha.v.bounds.widen (by norm_num) (by norm_num)
  · exact ha.t.bounds.widen (by norm_num) (by norm_num)
  · constructor <;> norm_num <;> linarith only [ha.v.lo,ha.v.hi]
  · exact hw.c.bounds.widen (by norm_num) (by norm_num)
  · exact hw.d.bounds.widen (by norm_num) (by norm_num)
  · exact hw.e.bounds.widen (by norm_num) (by norm_num)
  · exact hw.f.bounds.widen (by norm_num) (by norm_num)

private structure Coordinates (P : SplitDesign) : Prop where
  z : Band.Holds ⟨6758,6759,10000⟩ (4*P.slow.Z/3)
  l : Band.Holds ⟨3373,3374,10000⟩ (4*P.slow.Z/3-P.slow.L)
  y : Band.Holds ⟨-2263,-2262,10000⟩ (2*P.slow.Y/3)
  h : Band.Holds ⟨-2242,-2241,10000⟩ (2*P.fastY/3)

private theorem coordinates {P : SplitDesign} {c ε : ℝ} (h : PointBounds P c ε) :
    Coordinates P := by
  constructor <;> refine ⟨by norm_num, ?_⟩ <;> constructor <;> norm_num <;>
    linarith only [h.z.lo,h.z.hi,h.l.lo,h.l.hi,h.y.lo,h.y.hi,h.h.lo,h.h.hi]

private def gainSlope (A : SplitContact) (v : Vec) :=
  2/3 * ((4/3*A.E-4*A.C)*v 4 - 2*A.C*A.t*v 3 - 2*A.F*v 2)

private def costSlope (A : SplitContact) (P : SplitDesign) (v : Vec) :=
  let z := 4/3 * v 4
  let l := z - v 5
  let y := 2/3 * v 1
  let h := 2/3 * v 3
  let Z := 4*P.slow.Z/3 + 4*A.p.Z/3
  let L := (4*P.slow.Z/3-P.slow.L) + (4*A.p.Z/3-A.p.L)
  let Y := 2*P.slow.Y/3 + 2*A.p.Y/3
  let H := 2*P.fastY/3 + 2*A.q.Y/3
  15/4 * ((1+A.v/2)*((z+y*A.u)*(Z+Y*A.u)) + (l-y*A.v)*(L-Y*A.v) +
    A.C*((z+h*A.t)*(Z+H*A.t)) + A.D*(l*L) + A.E*(h*H) - A.F*(l*H+h*L))

private theorem slopes (A : SplitContact) (v : Vec) (δ : ℝ) :
    let P := design A δ v
    A.contrastGain P = A.contrastGain A.design + δ*gainSlope A v ∧
    A.cost P = A.cost A.design + δ*costSlope A P v := by
  dsimp only [gainSlope,costSlope,design,SplitContact.contrastGain,SplitContact.gain,
    SplitContact.cost,SplitContact.design,SplitDesign.fast,SplitContact.weight,
    Block.eval,SplitContact.penaltyBlock]
  constructor <;> ring

private theorem twoThirds : (Band.pt 2 3).Holds (2/3) := by
  simpa using Band.point 2 3 (by decide)

private theorem fourThirds : (Band.pt 4 3).Holds (4/3) := by
  simpa using Band.point 4 3 (by decide)

private theorem penalty : (Band.pt 15 4).Holds (15/4) := by
  simpa using Band.point 15 4 (by decide)

private theorem slope_bounds {A : SplitContact} {P : SplitDesign} {v : Vec}
    (w : Weights A) (s : Speeds v) (p : Coordinates P) (a : Coordinates A.design) :
    Bounds (gainSlope A v) 0.4 0.45 ∧ Bounds (costSlope A P v) 2.8 3.1 := by
  have two : (Band.pt 2).Holds 2 := by simpa using Band.point 2 1 (by decide)
  have four : (Band.pt 4).Holds 4 := by simpa using Band.point 4 1 (by decide)
  have dg := twoThirds.mul (((((fourThirds.mul w.e).sub (four.mul w.c)).mul s.z).sub
    (((two.mul w.c).mul w.t).mul s.h)).sub ((two.mul w.f).mul s.j))
  have z := fourThirds.mul s.z
  have l := z.sub s.l
  have y := twoThirds.mul s.y
  have h := twoThirds.mul s.h
  have zz := p.z.add a.z
  have ll := p.l.add a.l
  have yy := p.y.add a.y
  have hh := p.h.add a.h
  have b := w.a.mul ((z.add (y.mul w.u)).mul (zz.add (yy.mul w.u)))
  have g := (l.sub (y.mul w.v)).mul (ll.sub (yy.mul w.v))
  have i := w.c.mul ((z.add (h.mul w.t)).mul (zz.add (hh.mul w.t)))
  have j := w.f.mul ((l.mul hh).add (h.mul ll))
  have dp := penalty.mul (((((b.add g).add i).add (w.d.mul (l.mul ll))).add
    (w.e.mul (h.mul hh))).sub j)
  have hg : Band.Holds ⟨40,45,100⟩ (gainSlope A v) := dg.widen (by decide +kernel)
  have hp : Band.Holds ⟨28,31,10⟩ (costSlope A P v) := dp.widen (by decide +kernel)
  exact ⟨hg.bounds.widen (by norm_num) (by norm_num), hp.bounds.widen (by norm_num) (by norm_num)⟩

private def slowLeft (A : SplitContact) (P : SplitDesign) (v : Vec) :=
  let y := 2*P.slow.Y/3
  let k := 15/4 * v 6
  (v 5 + v 1 - k*(4*P.slow.Z/3)*y) + (4/3*v 1 - k*y^2)*A.u

private def slowRight (A : SplitContact) (P : SplitDesign) (v : Vec) :=
  let y := 2*P.slow.Y/3
  let k := 15/4 * v 6
  (v 5 - v 0 - k*(4*P.slow.Z/3-P.slow.L)*y) + (-(4/3*(v 4+v 1)) - k*y^2)*(-A.v)

private def fastLeft (A : SplitContact) (P : SplitDesign) (v : Vec) :=
  let y := 2*P.fastY/3
  let k := 15/4 * v 6
  (v 5 + A.r*v 3 - 2/3*P.fastY - k*(4*P.slow.Z/3)*y) + (4/3*v 3 - k*y^2)*A.t

private theorem row_bounds {A : SplitContact} {P : SplitDesign} {c ε : ℝ} {v : Vec}
    (w : Weights A) (s : Speeds v) (a : BaseBounds A) (p : PointBounds P c ε) :
    |slowLeft A P v| ≤ 0.006 ∧ |slowRight A P v| ≤ 0.03 ∧ |fastLeft A P v| ≤ 0.1 := by
  have q := coordinates p
  have r : Band.Holds ⟨13539,13540,10000⟩ A.r :=
    ⟨by norm_num, a.r.widen (by norm_num) (by norm_num)⟩
  have k := penalty.mul s.e
  have ky := k.mul q.y.sq
  have b := ((s.l.add s.y).sub ((k.mul q.z).mul q.y)).add (((fourThirds.mul s.y).sub ky).mul w.u)
  have g := ((s.l.sub s.x).sub ((k.mul q.l).mul q.y)).add
    ((((fourThirds.mul (s.z.add s.y)).neg).sub ky).mul w.v.neg)
  have i := (((s.l.add (r.mul s.h)).sub q.h).sub ((k.mul q.z).mul q.h)).add
    (((fourThirds.mul s.h).sub (k.mul q.h.sq)).mul w.t)
  have hb : Band.Holds ⟨-6,6,1000⟩ (slowLeft A P v) := b.widen (by decide +kernel)
  have hg : Band.Holds ⟨-3,3,100⟩ (slowRight A P v) := g.widen (by decide +kernel)
  have hi : Band.Holds ⟨-1,1,10⟩ (fastLeft A P v) := by
    unfold fastLeft
    rw [show 2/3*P.fastY = 2*P.fastY/3 by ring]
    exact i.widen (by decide +kernel)
  exact ⟨hb.bounds.abs_le (by norm_num) (by norm_num), hg.bounds.abs_le (by norm_num) (by norm_num),
    hi.bounds.abs_le (by norm_num) (by norm_num)⟩

private theorem rows (A : SplitContact) (δ : ℝ) (v : Vec) :
    let P := design A δ v
    let B := left P.slow 1 (δ * v 6)
    let G := right P.slow 1 (δ * v 6)
    let I := left P.fast (ratio (A.contrast - δ)) (δ * v 6)
    B.d + B.b*A.u = δ*slowLeft A P v ∧ G.d + G.b*(-A.v) = δ*slowRight A P v ∧
      I.d + I.b*A.t = δ*fastLeft A P v := by
  have b := SplitContact.null_row A.slowLeft.1 A.slowLeft_zero
  have g := SplitContact.null_row A.slowRight.1 A.slowRight_zero
  have i := SplitContact.null_row A.fastLeft.1 A.fastLeft_zero
  simp only [design,slowLeft,slowRight,fastLeft,left,right,Block.penalize,ratio,
    SplitContact.contrast,SplitDesign.fast,A.hz,A.hl] at b g i ⊢
  refine ⟨?_,?_,?_⟩
  · linear_combination b
  · linear_combination g
  · linear_combination i

private theorem evaluation {B : Block} {δ t k m u : ℝ}
    (h : B.det = 0) (hp : 0 < B.b) (hr : B.d + B.b*t = δ*k) (hk : |k| ≤ m)
    (hm : m^2 ≤ u*B.b) : Bounds (B.eval 1 t) 0 (u*δ^2) := by
  have he : B.eval 1 t * B.b = δ^2*k^2 := by
    rw [← mul_pow, ← hr]
    unfold Block.eval
    unfold Block.det at h
    linear_combination h
  constructor
  · apply (mul_le_mul_iff_left₀ hp).mp
    rw [zero_mul, he]
    positivity
  · apply (mul_le_mul_iff_left₀ hp).mp
    rw [he, mul_comm u, mul_assoc]
    have hx := pow_le_pow_left₀ (abs_nonneg k) hk 2
    rw [sq_abs] at hx
    exact mul_le_mul_of_nonneg_left (hx.trans hm) (sq_nonneg _)

private theorem support_bounds (A : SplitContact) (ha : A.Enclosure) (δ : ℝ) (v : Vec)
    (w : Weights A) (s : Speeds v)
    (p : PointBounds (design A δ v) (A.contrast - δ) (δ * v 6))
    (hr : residual (design A δ v) (A.contrast - δ) (δ * v 6) = 0) :
    Bounds (δ*A.contrastGain (design A δ v) - δ*v 6*A.cost (design A δ v)) 0 (0.05*δ^2) := by
  let P := design A δ v
  let ε := δ*v 6
  let r := ratio (A.contrast - δ)
  have hb : (left P.slow 1 ε).det = 0 := congrFun hr 0
  have hg : (right P.slow 1 ε).det = 0 := congrFun hr 1
  have hi : (left P.fast r ε).det = 0 := congrFun hr 2
  have hj : right P.fast r ε = ⟨0,0,0⟩ := by
    have a : (right P.fast r ε).a = 0 := congrFun hr 3
    have d : (right P.fast r ε).d = 0 := congrFun hr 4
    have b : (right P.fast r ε).b = 0 := congrFun hr 5
    change Block.mk (right P.fast r ε).a (right P.fast r ε).b (right P.fast r ε).d = _
    rw [a,b,d]
  obtain ⟨rb,rg,ri⟩ := rows A δ v
  obtain ⟨kb,kg,ki⟩ := row_bounds w s (base_bounds A ha) p
  have h := Dual.block_bounds p
  have b := evaluation (u := 0.003) hb (by linarith only [h.ab.lo]) rb kb
    (by linarith only [h.ab.lo])
  have g := evaluation (u := 0.004) hg (by linarith only [h.bb.lo]) rg kg
    (by linarith only [h.bb.lo])
  have i := evaluation (u := 0.56) hi (by linarith only [h.hb.lo]) ri ki
    (by linarith only [h.hb.lo])
  have wb : Bounds ((1+A.v/2)*(left P.slow 1 ε).eval 1 A.u) 0 (1.2*(0.003*δ^2)) :=
    ⟨mul_nonneg (by linarith only [A.hv.1]) b.lo,
      mul_le_mul (by linarith only [A.hv.2]) b.hi b.lo (by norm_num)⟩
  have wi : Bounds (A.C*(left P.fast r ε).eval 1 A.t) 0 (0.05*(0.56*δ^2)) :=
    ⟨mul_nonneg (by linarith only [A.C_bounds.1]) i.lo,
      mul_le_mul (by linarith only [A.C_bounds.2]) i.hi i.lo (by norm_num)⟩
  have he := A.support_eq P (A.contrast-δ) ε
  rw [sub_sub_cancel, hj] at he
  rw [← he]
  simp only [SplitContact.weight, Block.eval, zero_mul, add_zero, mul_zero]
  exact ((wb.add g).add wi).widen (by norm_num) (by nlinarith only [sq_nonneg δ])

theorem gap (A : SplitContact) (ha : A.Enclosure) (δ : ℝ) (hd : 0 < δ) (hu : δ ≤ 0.0001)
    (v : Vec) (hv : InBox v) (hr : residual (design A δ v) (A.contrast - δ) (δ * v 6) = 0) :
    A.coefficientSq * (δ * v 6) < δ ∧
      δ ≤ A.coefficientSq * (δ * v 6) + 5.37 * (δ * v 6)^2 := by
  have p := point_bounds A ha δ hd hu v hv
  have a := base_bounds A ha
  have a₀ : PointBounds A.design A.contrast 0 := by
    constructor <;> constructor <;> (try simp only [SplitContact.design, A.ratio_contrast]) <;>
      linarith only [a.x.lo,a.x.hi,a.y.lo,a.y.hi,a.j.lo,a.j.hi,a.h.lo,a.h.hi,
        a.z.lo,a.z.hi,a.l.lo,a.l.hi,a.r.lo,a.r.hi]
  have w := weights A ha
  have s := speeds v hv
  have h := support_bounds A ha δ v w s p hr
  obtain ⟨dg,dp⟩ := slope_bounds w s (coordinates p) (coordinates a₀)
  obtain ⟨g,k⟩ := slopes A v δ
  have e : Bounds (v 6) 0.39 0.4 := s.e.bounds.widen (by norm_num) (by norm_num)
  have ec : Bounds (v 6 * costSlope A (design A δ v) v) 1 1.24 :=
    e.mul dp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hg : 1.24 ≤ A.contrastGain A.design :=
    le_trans (by norm_num) (SplitContact.gain_bounds ha).lo
  have hq := mul_le_mul_of_nonneg_right hg (sq_nonneg (v 6))
  have he := pow_le_pow_left₀ (by norm_num) e.lo 2
  have lower : 1.24 * 0.39^2 ≤ A.contrastGain A.design * v 6^2 :=
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 1.24)).trans hq
  rw [g,k] at h
  have hk : A.coefficientSq * A.contrastGain A.design = A.cost A.design :=
    div_mul_cancel₀ _ A.gain_pos.ne'
  constructor
  · apply (mul_lt_mul_iff_left₀ A.gain_pos).mp
    linarith only [h.lo, congrArg (· * (δ*v 6)) hk,
      mul_le_mul_of_nonneg_left ec.lo (sq_nonneg δ),
      mul_le_mul_of_nonneg_left dg.hi (sq_nonneg δ), sq_pos_of_pos hd]
  · apply (mul_le_mul_iff_left₀ A.gain_pos).mp
    linarith only [h.hi, congrArg (· * (δ*v 6)) hk,
      mul_le_mul_of_nonneg_left ec.hi (sq_nonneg δ),
      mul_le_mul_of_nonneg_left dg.lo (sq_nonneg δ),
      mul_le_mul_of_nonneg_left lower (sq_nonneg δ), sq_nonneg δ]

end
end Mhd.HallContrast.Continuation
