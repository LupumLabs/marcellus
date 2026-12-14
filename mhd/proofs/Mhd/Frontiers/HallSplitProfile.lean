import Mhd.Frontiers.HallLiveBounds
import Mhd.Frontiers.HallContrastRate

/-! The last contrast attainable with an eight-bit rate and denominator.
The finite correction there changes a real feasibility decision. -/

namespace Mhd.HallSixLayer.Locality
open HallContrast

/-- At the next Farey neighbor 103/194 even the necessary gap fails. -/
theorem split_profile_bound {n d : ℕ} {l : ℝ} {s : Bool} (hd : 0 < d) (hd' : d ≤ 255)
    (hl : l ≤ 255) (h : Nearest s ((n:ℝ)/d) l) : (n:ℝ)/d ≤ 43/81 := by
  have gap := h.rate_gap
  have ht : (n:ℝ)/d < splitCritical := by
    by_contra! hc
    linarith only [gap,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg l) (sub_nonpos.mpr hc)]
  have up := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.1.le hl 2) (sub_nonneg.mpr ht.le)
  have hn : (n:ℝ)/d < 103/194 := by linarith only [gap,up,splitCritical_bounds.2]
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [div_lt_div_iff₀ hp (by norm_num)] at hn
  rw [div_le_div_iff₀ hp (by norm_num)]
  have hi : n * 194 < 103 * d := by exact_mod_cast hn
  exact_mod_cast (show n * 81 ≤ 43 * d by omega)

/-- Two nearby slow tests straddle the dependent gradient. Three fast
right tests retain both dimensions of the zero contact. -/
private theorem excluded : ¬ Nearest false (43/81) 194.49 := by
  intro h
  obtain ⟨_,P,hp⟩ := nearest_iff.mp h
  change P.Weak (43/81) ((194.49:ℝ)^2)⁻¹ at hp
  have he : 0 ≤ ((194.49:ℝ)^2)⁻¹ := by norm_num
  have a := Block.tangent hp.1 he 0.06171 0.66187
  have b := Block.tangent hp.1 he 0.06172 0.66187
  have d := Block.tangent hp.2.1 he (-0.335499) 0.41327
  have e := Block.tangent hp.2.2.1 he 6.379184 (-0.75447)
  have f := Block.tangent hp.2.2.2 he (-20) 4.82090
  have g := Block.tangent hp.2.2.2 he 0 0.33736
  have i := Block.tangent hp.2.2.2 he 20 (-4.14619)
  norm_num [ratio, Block.eval, SplitDesign.fast] at a b d e f g i
  linarith only [a,b,d,e,f,g,i]

theorem split_profile_rate : 194.49 < minimumRate (43/81) ∧ minimumRate (43/81) < 194.491 := by
  obtain ⟨_,hw,hs⟩ := minimumRate_spec (c := 43/81) (by norm_num)
    (by linarith only [splitCritical_bounds.1])
  refine ⟨lt_of_not_ge (excluded ∘ (hw _).mpr), (hs _).mp (nearest_iff.mpr ⟨by norm_num,
    ⟨⟨0.25684965140777,-0.33936376386602,0.50687447063659,0.33847368771234⟩,
      0.25000282071517,-0.33626587999387⟩,?_⟩)⟩
  norm_num [SplitDesign.Strict, SplitDesign.fast, left, right, ratio, Block.Strict, Block.penalize]

/-- A finite, signed test of the asymptotic prediction at the grid boundary.
The leading rate would accept 194.49, which fails even weakly. -/
theorem split_profile_correction (A : SplitContact) :
    let Δ := splitCritical - 43/81
    let K := Real.sqrt A.coefficientSq
    K < 194.49 * Real.sqrt Δ ∧
      minimumRate (43/81) * Real.sqrt Δ < K * (1 + 103/250 * Δ) := by
  let Δ := splitCritical - 43/81
  have hd : 0.00006754 < Δ := by unfold Δ; linarith only [splitCritical_bounds.1]
  have hs : 0.00821837 < Real.sqrt Δ := (Real.lt_sqrt (by norm_num)).mpr
    (by unfold Δ; linarith only [splitCritical_bounds.1])
  have ht : Real.sqrt Δ < 0.00821838 :=
    (Real.sqrt_lt (by linarith only [hd]) (by norm_num)).mpr
      (by unfold Δ; linarith only [splitCritical_bounds.2])
  change Real.sqrt A.coefficientSq < 194.49 * Real.sqrt Δ ∧
    minimumRate (43/81) * Real.sqrt Δ < Real.sqrt A.coefficientSq * (1 + 103/250 * Δ)
  constructor
  · linarith only [hs,A.coefficient_bounds.2]
  · have hm := mul_lt_mul_of_pos_right split_profile_rate.2 (Real.sqrt_pos.mpr
      (show 0 < Δ by linarith only [hd]))
    have hk := mul_lt_mul_of_pos_right A.coefficient_bounds.1
      (show 0 < 1 + 103/250 * Δ by linarith only [hd])
    linarith only [hm,ht,hk,hd]

end Mhd.HallSixLayer.Locality
