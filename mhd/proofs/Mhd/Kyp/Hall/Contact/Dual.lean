import Mhd.Kyp.Hall.Contact.DualBounds

/-!
# A moving support for every root in the split Hall box

The three zero entries of the fast right block give complementarity
against the whole fourth weight. Its two positive principal minors
are proved independently of the residual equalities.
-/

namespace Mhd.HallContrast.Continuation

open Dual

private theorem vanish {J : Block} (ha : J.a = 0) (hd : J.d = 0) (hb : J.b = 0) :
    J.Weak ∧ ∀ W : Block, W.pair J = 0 := by
  constructor
  · intro x y
    simp [Block.eval,ha,hd,hb]
  · intro W
    simp [Block.pair,ha,hd,hb]

/-- All sign checks for the global support, including those for
uniqueness and for optimal contrast at fixed penalty. -/
theorem dual_of_root {P : SplitDesign} {c ε : ℝ} (h : PointBounds P c ε)
    (hr : residual P c ε = 0) :
    ∃ W : SplitSupport, W.Contact P c ε ∧
      0 < W.A.a ∧ 0 < W.A.b ∧ 0 < W.C.a ∧
      0 ≤ W.C.d ∧ W.J.d ≤ 0 ∧ 0 < (4/3*W.J.b-4*W.C.a)/2 + 9/10*W.J.d := by
  let A := left P.slow 1 ε
  let B := right P.slow 1 ε
  let H := left P.fast (ratio c) ε
  let J := right P.fast (ratio c) ε
  have ha : A.det = 0 := congrFun hr 0
  have hb : B.det = 0 := congrFun hr 1
  have hh : H.det = 0 := congrFun hr 2
  obtain ⟨hj,hj'⟩ := vanish (J := J) (congrFun hr 3) (congrFun hr 4) (congrFun hr 5)
  have b := block_bounds h
  have hap : 0 < A.b := lt_of_lt_of_le (by norm_num) b.ab.lo
  have hbp : 0 < B.b := lt_of_lt_of_le (by norm_num) b.bb.lo
  have hhp : 0 < H.b := lt_of_lt_of_le (by norm_num) b.hb.lo
  have han : A.d < 0 := lt_of_le_of_lt b.ad.hi (by norm_num)
  have hhn : H.d < 0 := lt_of_le_of_lt b.hd.hi (by norm_num)
  obtain ⟨hs,m,T,E,he,hm,hw,ht,hg⟩ := recover h b
  let U := adj (slowMultiplier P ε) A
  let V := adj 1 B
  let C := adj m H
  let D := fourth H (ratio c) m T E
  obtain ⟨ha₁,hu,ha₂⟩ := singular hap ha hs
  obtain ⟨hb₁,hv,hb₂⟩ := singular hbp hb zero_lt_one
  obtain ⟨hh₁,hc,hh₂⟩ := singular hhp hh hm
  obtain ⟨hx,hy⟩ := slow_equations P ε hap (congrFun hr 6)
  obtain ⟨hx',hy',hz,hl⟩ := fast_equations U V H P (ratio c) ε m T E he
  refine ⟨⟨U,V,C,D,hu,hv,hc,hw⟩,
    ⟨⟨ha₁,hb₁,hh₁,hj⟩,?_,hx,hy,hx',hy',hz,hl⟩,
    mul_pos hs hap,mul_pos hs (singular_pos hap han ha),mul_pos hm hhp,
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hm.le) hhn.le,ht,hg⟩
  change U.pair A + V.pair B + C.pair H + D.pair J = 0
  simp [U,V,C,ha₂,hb₂,hh₂,hj' D]

end Mhd.HallContrast.Continuation
