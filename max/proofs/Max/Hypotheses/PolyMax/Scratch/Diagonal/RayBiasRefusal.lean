import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasTiny
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasCharge

/-! # Almost full angular mass with arbitrarily small field

One regular start in a five-site positive configuration. Simultaneously
restrict spatial distance, absolute field and failure of both the signed
and unsigned ratio tests. At any prescribed thresholds the unweighted
reached charge of this set can be made as close to one as desired.
The count uses the angular measure of the open square, with directions
and actual spatial positions linked by the field of the same charges.

This rules out uniform decay of this residual, even with the number
of sites fixed. It supplies no growth lower bound in the number of sites.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasRefusal

open Electrostatics (field)
open Level RayBiasSites RayBiasReach RayAtlas RayReached
open RayBiasTiny RaySplit Resolution.SplitScale Set Filter Topology
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {t B δ η : ℝ} {x : Space}

def hard (t B δ : ℝ) : Set Space :=
  {x | ‖x‖ < δ ∧ ‖field sites (charges t) x‖ < δ ∧
    B * ‖field sites (charges t) x‖ < gap sites x * Conditioned.slope sites (charges t) x ∧
    ∀ i s, Layout sites x (sites i) s →
      B * ‖field sites (charges t) x‖ < RayDipoleFee.scale sites (charges t) (sites i) s x}

theorem fail (short : t < 1/16) : tiny t B δ ⊆ hard t B δ := by
  rintro y ⟨close,near,small,low⟩
  exact ⟨near,small,low.trans_le (unsigned close t),
    fun _ _ h => low.trans_le (signed close short h)⟩

theorem coverage (high : 0 < η) (small : 0 < δ) (B : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ (tp : 0 < t) (short : t < 1/16),
      ∀ a ∈ strip η, ∃ x, RayDirection.Accessible (RayAngle.dir a)
        (sample tp short) x ∧ x ∈ tiny t B δ := by
  obtain ⟨R,pos,ok⟩ := neighborhood B small
  filter_upwards [reached high pos,(gt_mem_nhds pos).filter_mono nhdsWithin_le_nhds]
    with t ht lt
  obtain ⟨tp,short,every⟩ := ht
  refine ⟨tp,short,fun a ha => ?_⟩
  obtain ⟨y,hit,near⟩ := every a ha
  exact ⟨y,hit,ok t (by rwa [abs_of_pos tp]) y near⟩

theorem actual (high : 0 < η) (small : 0 < δ) (B : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ (tp : 0 < t) (short : t < 1/16),
      ENNReal.ofReal (1-η) ≤
        RayApart.charge sites (charges t) (ends (sample tp short) ∩ hard t B δ) ∧
      ∀ A : Atlas (ends (sample tp short)),
        ENNReal.ofReal (1-η) ≤ RaySpatial.mass sites (charges t) A (tiny t B δ) := by
  filter_upwards [coverage high small B] with t h
  obtain ⟨tp,short,every⟩ := h
  refine ⟨tp,short,?_,RayBiasCharge.area high _ every (RayBiasTiny.measurable ..)⟩
  exact (RayBiasCharge.represented high _ every).trans
    (RayApart.mono _ _ (inter_subset_inter_right _ (fail short)))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasRefusal
