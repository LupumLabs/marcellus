import Mhd.Kyp.Hall.Contact.Box
import Mhd.Kyp.Hall.Contact.DualSolve

/-!
# Uniform signs for the split Hall support

All bounds are closed and use the original secant box. The leading
entry of the slow left block need not have a positive interval lower
bound. At a root its positivity follows from the determinant, the
positive trailing entry and the strictly negative off-diagonal.
-/

namespace Mhd.HallContrast.Continuation.Dual
open Mhd.Certificates Bounds SplitSupport

variable {x y a b c d t : ℝ}

private theorem scale (t : ℝ) (h : Bounds x a b) (ht : 0 ≤ t := by norm_num) :
    Bounds (t*x) (t*a) (t*b) :=
  ⟨mul_le_mul_of_nonneg_left h.lo ht, mul_le_mul_of_nonneg_left h.hi ht⟩

private theorem over (t : ℝ) (h : Bounds x a b) (ht : 0 ≤ t := by norm_num) :
    Bounds (x/t) (a/t) (b/t) :=
  ⟨div_le_div_of_nonneg_right h.lo ht, div_le_div_of_nonneg_right h.hi ht⟩

private theorem prod (l u : ℝ) (h : Bounds x a b) (k : Bounds y c d)
    (lac : l ≤ a*c := by norm_num) (lad : l ≤ a*d := by norm_num)
    (lbc : l ≤ b*c := by norm_num) (lbd : l ≤ b*d := by norm_num)
    (uac : a*c ≤ u := by norm_num) (uad : a*d ≤ u := by norm_num)
    (ubc : b*c ≤ u := by norm_num) (ubd : b*d ≤ u := by norm_num) :
    Bounds (x*y) l u := h.mul k lac lad lbc lbd uac uad ubc ubd

private theorem fit (l u : ℝ) (h : Bounds x a b)
    (hl : l ≤ a := by norm_num) (hu : b ≤ u := by norm_num) :
    Bounds x l u := h.widen hl hu

variable {P : SplitDesign} {ε : ℝ}

private structure PenaltyBounds (P : SplitDesign) : Prop where
  x : Bounds (4*P.slow.Z/3) 0.675814 0.675842
  p : Bounds (4*P.slow.Z/3-P.slow.L) 0.337325 0.337376
  q : Bounds (2*P.fastY/3) (-0.224179) (-0.224176)
  y : Bounds (2*P.slow.Y/3) (-0.226243) (-0.226242)

private theorem penalty_bounds (h : PointBounds P c ε) : PenaltyBounds P := by
  have hx := fit 0.675814 0.675842 (over 3 (scale 4 h.z))
  exact ⟨hx, fit _ _ (hx.sub h.l), fit _ _ (over 3 (scale 2 h.h)),
    fit _ _ (over 3 (scale 2 h.y))⟩

structure BlockBounds (A B H : Block) : Prop where
  ab : Bounds A.b 0.014173 0.014182
  ad : Bounds A.d (-0.000898) (-0.000852)
  ba : Bounds B.a 0.02737 0.02741
  bb : Bounds B.b 0.24330 0.24334
  bd : Bounds B.d 0.08161 0.08166
  ha : Bounds H.a 0.74484 0.74518
  hb : Bounds H.b 0.01830 0.01832
  hd : Bounds H.d (-0.11683) (-0.11675)

set_option maxHeartbeats 1200000 in
theorem block_bounds (h : PointBounds P c ε) :
    BlockBounds (left P.slow 1 ε) (right P.slow 1 ε) (left P.fast (ratio c) ε) := by
  have w := penalty_bounds h
  have k := scale (15/4) h.e
  have ky := prod 0 0.0000076 k (prod 0 0.0513 w.y w.y)
  have kq := prod 0 0.0000075 k (prod 0 0.0503 w.q w.q)
  have kx := prod 0 0.0000674 k (prod 0 0.457 w.x w.x)
  have kp := prod 0 0.0000169 k (prod 0 0.114 w.p w.p)
  have ux := prod 0 0.0000995 k w.x
  have up := prod 0 0.0000497 k w.p
  have kxy := prod (-0.0000226) 0 ux w.y
  have kpy := prod (-0.0000113) 0 up w.y
  have kxq := prod (-0.0000224) 0 ux w.q
  have rz := prod 0.6862332 0.6862938 h.r h.z
  have rh := prod (-0.4552904) (-0.4552653) h.r h.h
  rw [← pow_two] at ky kq kx kp
  constructor <;> simp only [left,right,Block.penalize,SplitDesign.fast,one_mul]
  · exact fit _ _ ((over 3 ((lit (7/5)).add (scale 4 h.y))).sub ky)
  · exact fit _ _ ((h.l.add h.y).sub kxy)
  · exact fit _ _ (((scale 4 h.x).sub (lit 1)).sub kp)
  · exact fit _ _ ((over 3 ((lit (7/5)).sub (scale 4 (h.z.add h.y)))).sub ky)
  · exact fit _ _ ((h.l.sub h.x).sub kpy)
  · exact fit _ _ (((scale 4 (rz.sub h.j)).sub (lit 1)).sub kx)
  · exact fit _ _ ((over 3 ((lit (7/5)).add (scale 4 h.h))).sub kq)
  · exact fit _ _ ((h.l.add rh).sub kxq)

private structure Coefficients (s : Elim) : Prop where
  l0 : Bounds s.l0 0.1271 0.1292
  l1 : Bounds s.l1 0.2335 0.2337
  l2 : Bounds s.l2 2 2.00001
  y1 : Bounds s.y1 1.309 1.311
  y2 : Bounds s.y2 0 0.00007
  y3 : Bounds s.y3 1.3332 1.3334
  z0 : Bounds s.z0 1.0988 1.1016
  z1 : Bounds s.z1 0.099 0.0993
  z2 : Bounds s.z2 0 0.00001
  z3 : Bounds s.z3 1.8051 1.8053

set_option maxHeartbeats 1200000 in
private theorem slow_bounds (h : PointBounds P c ε)
    (b : BlockBounds (left P.slow 1 ε) (right P.slow 1 ε) (left P.fast (ratio c) ε)) :
    let U := adj (slowMultiplier P ε) (left P.slow 1 ε)
    let V := adj 1 (right P.slow 1 ε)
    0 < slowMultiplier P ε ∧
    Bounds (-gradL U V P.slow ε) 0.1271 0.1292 ∧
    Bounds (gradZ U V P.slow 1 ε) 1.0988 1.1016 := by
  have hm : Bounds (slowMultiplier P ε) 20.03 20.06 := by
    apply ((scale 4 b.bb).add (scale 2 b.bd)).div (scale 4 b.ab) <;> norm_num
  have ua := prod 0.28388 0.28450 hm b.ab
  have ud := prod 0.01706 0.01802 hm.neg b.ad
  have w := penalty_bounds h
  have bp := prod 0.082 0.0821 b.bb w.p
  have by' := prod 0.0184 0.0185 b.bd.neg w.y
  have ax := prod 0.1918 0.1923 ua w.x
  have ay := prod (-0.0041) (-0.0038) ud w.y
  have dl := prod 0 0.00003 (scale (15/2) h.e) (bp.add by')
  have dz := prod 0 0.00012 (scale 10 h.e) (((ax.add ay).add bp).add by')
  refine ⟨lt_of_lt_of_le (by norm_num) hm.lo,?_,?_⟩
  · simp only [gradL,adj,one_mul,neg_one_mul]
    exact fit _ _ ((scale 2 (ud.add b.bd.neg)).add dl).neg
  · simp only [gradZ,adj,one_mul,neg_one_mul,mul_one]
    exact fit _ _ (((scale 4 ua).sub (scale (4/3) b.ba)).sub dz)

set_option maxHeartbeats 1200000 in
private theorem coefficients (h : PointBounds P c ε)
    (b : BlockBounds (left P.slow 1 ε) (right P.slow 1 ε) (left P.fast (ratio c) ε)) :
    let U := adj (slowMultiplier P ε) (left P.slow 1 ε)
    let V := adj 1 (right P.slow 1 ε)
    let H := left P.fast (ratio c) ε
    Coefficients (reduced U V H P (ratio c) ε) := by
  obtain ⟨_,hl,hz⟩ := slow_bounds h b
  have w := penalty_bounds h
  have rp := prod 0.4567 0.4568 h.r w.p
  have rx := (over 2 rp).add w.q
  have kl := scale (15/2) h.e
  have ky := scale 5 h.e
  have kz := scale 10 h.e
  have dl := prod 0 0.000002 (prod 0 0.0000054 kl b.hb) w.p
  have hx := prod 0.078 0.080 b.hd.neg w.x
  have hq := prod (-0.168) (-0.166) b.ha w.q
  have dy := prod (-0.000018) 0 ky (hx.add hq)
  have hy := prod 0.316 0.317 (prod (-2.70791) (-2.70777) (lit (-2)) h.r) b.hd
  have bx := prod 0.012 0.013 b.hb w.x
  have dq := prod 0.026 0.027 b.hd w.q
  have bp := prod 0.006 0.007 b.hb w.p
  have dz := prod (-0.000004) 0 kz ((bx.sub dq).add bp)
  have bz := prod 0.0991 0.09923 (scale 4 h.r) b.hb
  refine ⟨hl,?_,?_,?_,?_,?_,hz,?_,?_,?_⟩
  · exact fit _ _ ((prod 0.2335 0.23366 (lit (-2)) b.hd).add dl)
  · exact fit _ _ ((lit 2).add (prod 0 0.00001 kl rx))
  · exact fit _ _ ((hy.add (scale (4/3) b.ha)).sub dy)
  · exact prod 0 0.00007 ky w.p
  · exact fit _ _ ((lit (4/3)).add (prod (-0.00005) 0 ky w.q))
  · exact fit _ _ (bz.sub dz)
  · exact prod 0 0.00001 kz rx
  · exact fit _ _ (over 3 (scale 4 h.r))

set_option maxHeartbeats 1200000 in
private theorem solve_bounds (s : Elim) (h : Coefficients s) :
    ∃ m T E, s.Equations m T E ∧ Bounds m 0.654 0.660 ∧
      Bounds T (-0.014) (-0.011) ∧ Bounds E 0.64 0.65 := by
  have ht0 : Bounds s.t0 0.0635 0.0646 := by apply h.l0.div h.l2 <;> norm_num
  have ht1 : Bounds s.t1 0.1167 0.1169 := by apply h.l1.div h.l2 <;> norm_num
  have he0 : Bounds s.e0 (-0.00001) 0 := by
    apply (prod 0 0.000005 h.y2 ht0).neg.div h.y3 <;> norm_num
  have he1 : Bounds s.e1 0.9816 0.9835 := by
    apply (h.y1.add (prod 0 0.000009 h.y2 ht1)).div h.y3 <;> norm_num
  have hz : Bounds s.pivot 1.672 1.677 :=
    fit _ _ (((prod 1.7718 1.7756 h.z3 he1).sub (prod 0 0.000002 h.z2 ht1)).sub h.z1)
  have hm : Bounds s.multiplier 0.654 0.660 := by
    apply ((h.z0.sub (prod 0 0.000001 h.z2 ht0)).sub
      (prod (-0.00002) 0 h.z3 he0)).div hz <;> norm_num
  have he := s.solve (lt_of_lt_of_le (by norm_num) h.l2.lo)
    (lt_of_lt_of_le (by norm_num) h.y3.lo) (lt_of_lt_of_le (by norm_num) hz.lo)
  exact ⟨_,_,_,he,hm,fit _ _ (ht0.sub (prod 0.0763 0.0772 ht1 hm)),
    fit _ _ (he0.add (prod 0.641 0.650 he1 hm))⟩

theorem recover (h : PointBounds P c ε)
    (b : BlockBounds (left P.slow 1 ε) (right P.slow 1 ε) (left P.fast (ratio c) ε)) :
    let U := adj (slowMultiplier P ε) (left P.slow 1 ε)
    let V := adj 1 (right P.slow 1 ε)
    let H := left P.fast (ratio c) ε
    0 < slowMultiplier P ε ∧ ∃ m T E,
      (reduced U V H P (ratio c) ε).Equations m T E ∧
      0 < m ∧ (fourth H (ratio c) m T E).Strict ∧ T ≤ 0 ∧
      0 < (4/3*E-4*(m*H.b))/2 + 9/10*T := by
  obtain ⟨m,T,E,he,hm,ht,hw⟩ := solve_bounds _ (coefficients h b)
  have hc := prod 0.0119 0.0121 hm b.hb
  have hd := hc.add (over 2 (prod (-0.019) (-0.0148) h.r ht))
  refine ⟨(slow_bounds h b).1,m,T,E,he,lt_of_lt_of_le (by norm_num) hm.lo,?_,
    ht.hi.trans (by norm_num),?_⟩
  · have hde := prod 0.0015 0.0031 hd hw
    have htt := prod 0 0.0002 ht ht
    rw [← pow_two] at htt
    exact ⟨lt_of_lt_of_le (by norm_num) hd.lo,lt_of_lt_of_le (by norm_num) (hde.sub htt).lo⟩
  · linarith only [hw.lo,hc.hi,ht.lo]

end Mhd.HallContrast.Continuation.Dual
