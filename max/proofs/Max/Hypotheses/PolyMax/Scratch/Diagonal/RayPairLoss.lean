import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairReach
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairIdentity

/-! # One regular zero defeats all the current local area tests

On the same reached positions the signed and unsigned comparison
weights are small. Neither the exposed nor the general fold patch
can pay for them up to the designated resolution. This does not
produce more than one selected start.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairLoss

open Electrostatics (field)
open RayPairSplit RayPairSample RayPairReach RayPairGauge RayAtlas RayReached
open RayClusterLoss RayFoldLoss Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {x : Space} {A t u B δ η : ℝ} {K k : ℕ}

theorem upper (v : Valid A t u) (d : x ∈ Domain (P u) (Q A t u))
    (h : x ∈ tiny (P u) (Q A t u) B δ) :
    best (P u) (Q A t u) x ≤ (ENNReal.ofReal B ^ 2)⁻¹ := by
  classical
  have fp := RayDipoleFee.pos d
  have bound (y : ℝ) (lo : 1/16 ≤ y) :
      (ENNReal.ofReal (max 1 (y / ‖field (P u) (Q A t u) x‖)) ^ 2)⁻¹ ≤
        (ENNReal.ofReal B ^ 2)⁻¹ := by
    apply ENNReal.inv_le_inv.mpr
    exact pow_le_pow_left₀ (by positivity) (ENNReal.ofReal_le_ofReal
      (((le_div_iff₀ fp).mpr (h.2.2.2.le.trans lo)).trans (le_max_right ..))) _
  refine max_le (bound _ (unsigned v h.1)) ?_
  apply Finset.sup'_le
  intro z _
  let S := RayLengths.group (P u) z.1 z.2
  change RayDipoleFee.atSite (P u) (Q A t u) (P u z.1) S x ≤ _
  rw [RayDipoleFee.atSite,indicator_apply]
  split_ifs with hx
  · exact bound _ (signed v h.1 hx)
  exact bot_le

theorem hard (h : Patch A t u K (2^K) δ η) (le : k ≤ K) (b : ℕ) (D : ℝ)
    (x : Space) (hx : x ∈ tiny (P u) (Q A t u) (2^K) δ) :
    RayFoldHard.Hard (P u) (Q A t u) k b D x := by
  have out := RayPairOutside.none h.quiet hx.1 le b D
  have low := lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) le) (norm_nonneg _)) hx.2.2.2
  exact ⟨out,fun ok => out (Or.inl (RayFoldZone.includes ok b)),
    low.trans_le (unsigned h.valid hx.1),fun _ _ lay => low.trans_le (signed h.valid hx.1 lay)⟩

theorem raw (high : 0 < η) (h : Patch A t u K B δ η) (le : k ≤ K) (b : ℕ) (D : ℝ)
    (M : Atlas (ends h.valid.sample)) :
    ENNReal.ofReal (1-η) ≤ RaySpatial.mass (P u) (Q A t u) M
      (paid (P u) (Q A t u) k b D)ᶜ := by
  apply (RayBiasCharge.area high _ h.hit (RayPairReach.measurable ..) M).trans
  exact measure_mono fun _ hx => RayPairOutside.none h.quiet hx.1 le b D

theorem weighted (high : 0 < η) (h : Patch A t u K B δ η) (le : k ≤ K) (b : ℕ) (D : ℝ)
    (M : Atlas (ends h.valid.sample)) :
    (1 - (ENNReal.ofReal B ^ 2)⁻¹) * ENNReal.ofReal (1-η) ≤
      rest h.valid.sample M k b D := by
  let S := ends h.valid.sample
  let T := tiny (P u) (Q A t u) B δ
  have sub := RayReached.sub h.valid.sample
  have mt : MeasurableSet T := RayPairReach.measurable ..
  have me : MeasurableSet S := RayReached.measurable h.valid.inj h.valid.active h.valid.sample
  have total : ENNReal.ofReal (1-η) ≤ RaySpatial.mass (P u) (Q A t u) M (S ∩ T) := by
    have hT := RayBiasCharge.area high _ h.hit mt M
    rw [RaySpatial.apply M sub (me.inter mt),← inter_assoc,inter_self,← RaySpatial.apply M sub mt]
    exact hT
  apply (mul_le_mul_right total _).trans
  rw [← setLIntegral_const]
  have out : S ∩ T ⊆ (paid (P u) (Q A t u) k b D)ᶜ :=
    fun _ hx => RayPairOutside.none h.quiet hx.2.1 le b D
  apply le_trans _ (lintegral_mono_set out)
  exact setLIntegral_mono' (me.inter mt) fun x hx =>
    tsub_le_tsub_left (upper h.valid (sub hx.1) hx.2) _

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPairLoss
