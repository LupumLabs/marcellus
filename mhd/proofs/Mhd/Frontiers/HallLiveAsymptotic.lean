import Mhd.Frontiers.HallLiveRates
import Mhd.Frontiers.HallRateLimit
import Mhd.Frontiers.HallSplitVariation

/-! The zero block changes the first-order test, but the inverse-square-root
rate still has a sharp leading coefficient. -/

namespace Mhd.HallContrast.SplitContact
noncomputable section
open Filter Topology HallSixLayer.Locality

variable (A : SplitContact)

def coefficientSq := A.cost A.design / A.contrastGain A.design

theorem coefficientSq_pos : 0 < A.coefficientSq := div_pos A.cost_pos A.gain_pos

private theorem near_contact {f : SplitDesign → ℝ}
    (hf : Continuous fun x : (ℝ × ℝ × ℝ × ℝ) × ℝ × ℝ =>
      f ⟨⟨x.1.1,x.1.2.1,x.1.2.2.1,x.1.2.2.2⟩,x.2.1,x.2.2⟩)
    (h : 0 < f A.design) :
    ∀ᶠ c in 𝓝[<] splitCritical, ∀ P : SplitDesign, P.Weak c 0 → 0 < f P := by
  apply SplitDesign.eventually_positive splitCritical_pos
    (fun h => h.le_contact splitContact_bracket.choose) hf
  intro P hp
  rwa [A.unique_design hp]

theorem eventually_above {a : ℝ} (ha : a < A.coefficientSq) :
    ∀ᶠ c in 𝓝[<] splitCritical, ∀ l, Nearest false c l → a < l^2*(splitCritical-c) := by
  have hg := A.near_contact (f := A.contrastGain) (by
    simp only [contrastGain,gain,SplitDesign.fast]; fun_prop) A.gain_pos
  have hm := A.near_contact (f := fun P => A.cost P-a*A.contrastGain P) (by
    simp only [cost,weight,penaltyBlock,Block.eval,contrastGain,gain,SplitDesign.fast]; fun_prop)
    (sub_pos.mpr ((lt_div_iff₀ A.gain_pos).mp ha))
  filter_upwards [hm,hg] with c hm hg
  intro l h
  obtain ⟨hl,P,hp⟩ := nearest_iff.mp h
  have hw := SplitDesign.Weak.relax hp (inv_nonneg.mpr (sq_nonneg l))
  have hb := A.budget hp
  rw [inv_mul_le_iff₀ (sq_pos_of_pos hl), ← mul_assoc,A.contrast_eq] at hb
  exact lt_of_mul_lt_mul_right ((sub_pos.mp (hm P hw)).trans_le hb) (hg P hw).le

theorem eventually_below {b : ℝ} (hb : A.coefficientSq < b) :
    ∀ᶠ c in 𝓝[<] splitCritical, minimumRate c ^ 2 * (splitCritical-c) < b := by
  have hb' := A.coefficientSq_pos.trans hb
  have h : b⁻¹*A.cost A.design < A.contrastGain A.design := by
    rw [inv_mul_lt_iff₀ hb']
    exact (div_lt_iff₀ A.gain_pos).mp hb
  apply below_of_trial (S := fun c ε => ∃ P : SplitDesign, P.Strict c ε) splitCritical_pos hb'
  · intro c hc hu
    obtain ⟨hm,_,hr⟩ := minimumRate_spec hc hu
    exact ⟨by linarith only [hm],fun l hl h => (hr l).mp (nearest_iff.mpr ⟨hl,h⟩)⟩
  simpa only [A.contrast_eq] using A.corrector h

theorem scaled_square_limit :
    Tendsto (fun c => minimumRate c ^ 2 * (splitCritical-c)) (𝓝[<] splitCritical)
      (𝓝 A.coefficientSq) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun _ hb => A.eventually_below hb⟩
  filter_upwards [A.eventually_above ha,self_mem_nhdsWithin,
    (eventually_gt_nhds splitCritical_pos).filter_mono nhdsWithin_le_nhds] with c h hc hc₀
  exact h _ (((minimumRate_spec hc₀.le hc).2.1 _).mpr le_rfl)

theorem rate_limit :
    Tendsto (fun c => minimumRate c * Real.sqrt (splitCritical-c)) (𝓝[<] splitCritical)
      (𝓝 (Real.sqrt A.coefficientSq)) := by
  apply rate_limit_of_square splitCritical_pos _ A.scaled_square_limit
  intro c hc hu
  linarith only [(minimumRate_spec hc hu).1]

theorem coefficient_unique (B : SplitContact) : A.coefficientSq = B.coefficientSq :=
  tendsto_nhds_unique A.scaled_square_limit B.scaled_square_limit

end
end Mhd.HallContrast.SplitContact
