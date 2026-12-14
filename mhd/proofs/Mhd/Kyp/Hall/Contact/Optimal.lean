import Mhd.Kyp.Hall.Contact.Contraction
import Mhd.Kyp.Hall.Contact.Dual

/-! Global conclusions for the real optimizer at every positive gap in the box. -/

namespace Mhd.HallContrast.Continuation

open HallSixLayer.Locality

theorem penalty_pos {δ : ℝ} {v : Vec} (hd : 0 < δ) (hv : InBox v) :
    0 < δ * v 6 := by
  have h : |v 6 - 0.3914248| ≤ 0.001 := hv 6
  exact mul_pos hd (by linarith only [(abs_le.mp h).1])

theorem contrast_nonneg {δ : ℝ} (hu : δ ≤ 0.0001) : 0 ≤ splitCritical - δ := by
  linarith only [splitCritical_bounds.1, hu]

/-- A complementary stationary certificate at the root, with every extra
sign needed to exclude ties and larger contrasts. -/
theorem supported_root (A : SplitContact) (ha : A.Enclosure) (δ : ℝ)
    (hd : 0 < δ) (hu : δ ≤ 0.0001) :
    ∃ v, InBox v ∧ residual (design A δ v) (A.contrast - δ) (δ * v 6) = 0 ∧
    ∃ W : SplitSupport, W.Contact (design A δ v) (splitCritical - δ) (δ * v 6) ∧
      0 < W.A.a ∧ 0 < W.A.b ∧ 0 < W.C.a ∧ 0 ≤ W.C.d ∧ W.J.d ≤ 0 ∧
      0 < (4/3*W.J.b-4*W.C.a)/2 + 9/10*W.J.d := by
  obtain ⟨v,hv,hr⟩ := root A ha δ hd hu
  refine ⟨v,hv,hr,?_⟩
  simpa only [A.contrast_eq] using dual_of_root (point_bounds A ha δ hd hu v hv) hr

/-- The same pair solves both global problems, with a unique design at
the maximal penalty. The physical rate is the weak minimum. -/
theorem global_optimum (δ : ℝ) (hd : 0 < δ) (hu : δ ≤ 0.0001) :
    let c := splitCritical - δ
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/20000 ∧
      minimumRate c = (Real.sqrt ε)⁻¹ ∧
      IsGreatest {η : ℝ | ∃ Q : SplitDesign, Q.Weak c η} ε ∧
      IsGreatest {d : ℝ | ∃ Q : SplitDesign, Q.Weak d ε} c ∧
      ∃! P : SplitDesign, P.Weak c ε := by
  obtain ⟨A,_,ha⟩ := splitContact_bracket
  obtain ⟨v,hv,_,W,hw,ha',hb,hc,hc',hj,hg⟩ := supported_root A ha δ hd hu
  have he := penalty_pos hd hv
  have hup := (point_bounds A ha δ hd hu v hv).e.hi
  exact ⟨_,he,hup.trans (by norm_num),hw.rate_eq (contrast_nonneg hu) he,
    hw.greatest he.le,hw.greatest_contrast he.le hc' hj hg,
    _,hw.feasible,fun _ h => hw.unique he ha' hb hc h⟩

end Mhd.HallContrast.Continuation
