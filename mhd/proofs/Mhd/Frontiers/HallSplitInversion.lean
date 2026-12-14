import Mhd.Frontiers.HallSplitOptimality
import Mhd.Frontiers.HallLiveBounds

/-! Convert a supported candidate to a physical rate. The quadratic gap
is a separate input, so this step needs no differentiability assumptions. -/

namespace Mhd.HallContrast.SplitSupport.Contact
open HallSixLayer.Locality (nearest_iff)

local notation "liveRate" => HallSixLayer.Locality.minimumRate

variable {W : SplitSupport} {P : SplitDesign} {c ε : ℝ}

theorem rate_eq (h : W.Contact P c ε) (hc : 0 ≤ c) (he : 0 < ε) :
    liveRate c = (Real.sqrt ε)⁻¹ := by
  have hl : 0 < (Real.sqrt ε)⁻¹ := by positivity
  have hi : (((Real.sqrt ε)⁻¹)^2)⁻¹ = ε := by rw [inv_pow,inv_inv,Real.sq_sqrt he.le]
  have hp := h.feasible
  rw [← hi] at hp
  obtain ⟨_,hw,_⟩ := HallSixLayer.Locality.minimumRate_spec hc (hp.lt_critical hl)
  refine le_antisymm ((hw _).mp (nearest_iff.mpr ⟨hl,P,hp⟩)) ?_
  obtain ⟨hl',Q,hq⟩ := nearest_iff.mp ((hw _).mpr le_rfl)
  have hg : ((liveRate c)^2)⁻¹ ≤ ε := (h.greatest he.le).2 ⟨Q,hq⟩
  rw [← hi] at hg
  by_contra! ht
  exact hg.not_gt ((inv_lt_inv₀ (sq_pos_of_pos hl) (sq_pos_of_pos hl')).mpr
    (pow_lt_pow_left₀ ht hl'.le (by decide : 2 ≠ 0)))

/-- A signed quadratic enclosure in penalty gives a linear relative
error in contrast gap, at every point where the enclosure is certified. -/
theorem finite_error (h : W.Contact P c ε) (hc : 0 ≤ c) (he : 0 < ε) (A : SplitContact)
    (lo : A.coefficientSq * ε < splitCritical - c)
    (hi : splitCritical - c ≤ A.coefficientSq * ε + 5.37 * ε^2) :
    let Δ := splitCritical - c
    let K := Real.sqrt A.coefficientSq
    let r := liveRate c * Real.sqrt Δ / K
    0 < r - 1 ∧ r - 1 < 103/250 * Δ := by
  have hk := A.coefficientSq_pos
  have hd := (mul_pos hk he).trans lo
  let r := liveRate c * Real.sqrt (splitCritical-c) /
    Real.sqrt A.coefficientSq
  have hr : 0 < r := by unfold r; rw [h.rate_eq hc he]; positivity
  have hid : r^2 * (A.coefficientSq * ε) = splitCritical-c := by
    unfold r
    rw [h.rate_eq hc he,div_pow,mul_pow,inv_pow,Real.sq_sqrt he.le,Real.sq_sqrt hd.le,
      Real.sq_sqrt hk.le]
    field_simp
  have hr' : 1 < r := by
    have : 1 < r^2 := by
      apply lt_of_mul_lt_mul_right _ (mul_pos hk he).le
      rw [hid,one_mul]
      exact lo
    nlinarith only [this,hr]
  have hk' := (Real.lt_sqrt (by norm_num)).mp A.coefficient_bounds.1
  have hc' : 5.37 < 2 * (103/250) * A.coefficientSq^2 := by
    linarith only [pow_le_pow_left₀ (by norm_num) hk'.le 2]
  refine ⟨sub_pos.mpr hr',?_⟩
  change r - 1 < 103/250 * (splitCritical - c)
  apply lt_of_mul_lt_mul_right _ (mul_pos hk he).le
  linarith only [hid,hi,mul_lt_mul_of_pos_right hc' (sq_pos_of_pos he),
    mul_lt_mul_of_pos_right lo (mul_pos hk he),mul_nonneg (sq_nonneg (r-1)) (mul_pos hk he).le]

end Mhd.HallContrast.SplitSupport.Contact
