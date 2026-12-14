import Mhd.Frontiers.HallSplitSupport
import Mhd.Frontiers.HallContrastClassification
import Mhd.Frontiers.HallRateRegion

/-! The sharp contrast for two mixed-coordinate pairs with shared Z and L.
The weak affine endpoint is attained uniquely. Every finite rate incurs
a positive penalty, including for the weak residual convention. -/

namespace Mhd.HallContrast
noncomputable section

variable {c ε l : ℝ} {P : SplitDesign}

def splitCritical := splitContact_bracket.choose.contrast

theorem splitCritical_bounds :
    0.530931739276944701600419346803998067866 < splitCritical ∧
    splitCritical < 0.530931739276944701600419346803998067867 :=
  splitContact_bracket.choose_spec.1

theorem splitCritical_pos : 0 < splitCritical := lt_trans (by norm_num) splitCritical_bounds.1

theorem SplitDesign.Weak.le_contact (h : P.Weak c 0) (A : SplitContact) :
    c ≤ A.contrast := by
  have hr := A.upper ⟨h.1,h.2.1⟩ h.2.2 rfl rfl
  unfold ratio at hr
  unfold SplitContact.contrast
  linarith only [hr]

theorem SplitContact.contrast_eq (A : SplitContact) : A.contrast = splitCritical :=
  le_antisymm (A.weak.le_contact splitContact_bracket.choose)
    (splitContact_bracket.choose.weak.le_contact A)

theorem SplitContact.unique_design (A : SplitContact) (h : P.Weak splitCritical 0) :
    P = A.design := by
  obtain ⟨hp,hq⟩ := A.unique ⟨h.1,h.2.1⟩ h.2.2 rfl rfl
    (by rw [← A.contrast_eq,A.ratio_contrast])
  exact show P = (⟨A.p,A.q.X,A.q.Y⟩ : SplitDesign) by rw [← hp,← hq]; rfl

theorem splitCritical_unique : ∃! P : SplitDesign, P.Weak splitCritical 0 :=
  let A := splitContact_bracket.choose
  ⟨A.design,A.weak,fun _ h => A.unique_design h⟩

/-- At the maximizing design the entire last block vanishes. -/
theorem splitCritical_ranks (h : P.Weak splitCritical 0) :
    (left P.slow 1 0).RankOne ∧ (right P.slow 1 0).RankOne ∧
    (left P.fast (ratio splitCritical) 0).RankOne ∧
    right P.fast (ratio splitCritical) 0 = ⟨0,0,0⟩ := by
  let A := splitContact_bracket.choose
  rw [A.unique_design h,A.fast_eq,← A.contrast_eq,A.ratio_contrast]
  exact ⟨A.slowLeft,A.slowRight,A.fastLeft,A.fastRight⟩

theorem SplitDesign.Weak.rate_gap (h : P.Weak c (l^2)⁻¹) (hl : 0 < l) :
    3/8 ≤ l^2*(splitCritical-c) := by
  have hb := splitContact_bracket.choose.gap (inv_pos.mpr (sq_pos_of_pos hl))
    ⟨h.1,h.2.1⟩ h.2.2 rfl rfl
  have he : 3/8 * (l^2)⁻¹ ≤ splitCritical-c := by
    unfold splitCritical SplitContact.contrast
    unfold ratio at hb
    linarith only [hb]
  rwa [← div_eq_mul_inv,div_le_iff₀ (sq_pos_of_pos hl),mul_comm] at he

theorem SplitDesign.Weak.lt_critical (h : P.Weak c (l^2)⁻¹) (hl : 0 < l) :
    c < splitCritical :=
  sub_pos.mp (pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) (h.rate_gap hl)) (sq_nonneg _))

/-- Explicit sufficiency over the entire nonnegative subcritical interval. -/
theorem split_strict_at_rate (hc : 0 ≤ c) (hl : 0 < l) (hg : 10^7 ≤ l^2*(splitCritical-c)) :
    ∃ P : SplitDesign, P.Strict c (l^2)⁻¹ := by
  rcases le_total c (13/25) with hu|hu
  · have h : fastRate ≤ l := by
      have hle : splitCritical-c ≤ 1 := by linarith only [hc,splitCritical_bounds.2]
      by_contra! hn
      unfold fastRate at hn
      linarith only [hg,mul_le_mul_of_nonneg_left hle (sq_nonneg l),
        mul_self_le_mul_self hl.le hn.le]
    obtain ⟨p,hp⟩ := necessary_strict (finite_rate_bracket.2 l h)
    exact ⟨.common p,hp.interpolate (by norm_num) hc hu⟩
  · apply splitContact_bracket.choose.interior hu (inv_pos.mpr (sq_pos_of_pos hl))
    rw [← div_eq_mul_inv,div_le_iff₀ (sq_pos_of_pos hl),mul_comm]
    exact hg

theorem split_finite (hc : 0 ≤ c) (hu : c < splitCritical) :
    ∃ l : ℝ, 0 < l ∧ ∃ P : SplitDesign, P.Strict c (l^2)⁻¹ := by
  have hd := sub_pos.mpr hu
  refine ⟨Real.sqrt (10^7/(splitCritical-c)),by positivity,split_strict_at_rate hc
    (by positivity) ?_⟩
  rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hd.ne']

theorem split_affine_iff (hc : 0 ≤ c) :
    (∃ P : SplitDesign, P.Weak c 0) ↔ c ≤ splitCritical := by
  refine ⟨fun ⟨_,h⟩ => h.le_contact splitContact_bracket.choose,fun hu => ?_⟩
  rcases hu.eq_or_lt with rfl|h
  · exact splitCritical_unique.exists
  obtain ⟨l,_,P,hp⟩ := split_finite hc h
  exact ⟨P,hp.weak.relax (inv_nonneg.mpr (sq_nonneg l))⟩

theorem split_strict_affine_iff (hc : 0 ≤ c) :
    (∃ P : SplitDesign, P.Strict c 0) ↔ c < splitCritical := by
  constructor
  · rintro ⟨P,hp⟩
    refine ((split_affine_iff hc).mp ⟨P,hp.weak⟩).lt_of_ne ?_
    rintro rfl
    exact (splitCritical_ranks hp.weak).1.2.1.symm.not_lt hp.1.2
  intro hu
  obtain ⟨l,_,P,hp⟩ := split_finite hc hu
  have hs {B : Block} {x y : ℝ} (h : (B.penalize (l^2)⁻¹ x y).Strict) :
      (B.penalize 0 x y).Strict := by
    apply Block.strict_of_positive
    intro u v huv
    have a := h.positive u v huv
    rw [Block.eval_penalize] at a ⊢
    linarith only [a,mul_nonneg (inv_nonneg.mpr (sq_nonneg l)) (sq_nonneg (x*u+y*v))]
  exact ⟨P,hs hp.1,hs hp.2.1,hs hp.2.2.1,hs hp.2.2.2⟩

end
end Mhd.HallContrast
