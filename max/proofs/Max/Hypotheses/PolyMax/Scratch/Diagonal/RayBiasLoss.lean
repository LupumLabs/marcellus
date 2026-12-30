import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasRefusal

/-! # A lower bound for the unpaid angular integral

Use the better of the two weights at each position. The complementary
integral, even restricted to the prescribed tiny neighborhood, reaches
at least (1−B⁻²)(1−η) for arbitrarily large B and small η. In particular
the same lower bound holds for either complementary integral alone.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasLoss

open Electrostatics (field)
open RayBiasSites RayBiasTiny RayBiasRefusal RaySplit RayAtlas RayReached
open Set MeasureTheory Filter Topology
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {t B δ η : ℝ} {x : Space}

def best (t : ℝ) (x : Space) :=
  max (RaySlopeWeight.weight sites (charges t) x) (RayDipoleFee.weight sites (charges t) x)

theorem upper (d : x ∈ Domain sites (charges t)) (h : x ∈ hard t B δ) :
    best t x ≤ (ENNReal.ofReal B ^ 2)⁻¹ := by
  classical
  have fp := RayDipoleFee.pos d
  have bound (y : ℝ) (high : B * ‖field sites (charges t) x‖ < y) :
      (ENNReal.ofReal (max 1 (y / ‖field sites (charges t) x‖)) ^ 2)⁻¹ ≤
        (ENNReal.ofReal B ^ 2)⁻¹ := by
    apply ENNReal.inv_le_inv.mpr
    exact pow_le_pow_left₀ (by positivity) (ENNReal.ofReal_le_ofReal
      (((le_div_iff₀ fp).mpr high.le).trans (le_max_right ..))) _
  refine max_le (bound _ h.2.2.1) ?_
  apply Finset.sup'_le
  intro z _
  let S := RayLengths.group sites z.1 z.2
  change RayDipoleFee.atSite sites (charges t) (sites z.1) S x ≤ _
  rw [RayDipoleFee.atSite,indicator_apply]
  split_ifs with hx
  · exact bound _ (h.2.2.2 z.1 S hx)
  exact bot_le

theorem local_loss {s : Level.Sample sites (charges t) 0 (fun _ : Fin 1 => 0)}
    (short : t < 1/16) (A : Atlas (ends s))
    (total : ENNReal.ofReal (1-η) ≤ RaySpatial.mass sites (charges t) A (tiny t B δ)) :
    (1 - (ENNReal.ofReal B ^ 2)⁻¹) * ENNReal.ofReal (1-η) ≤
      ∫⁻ x in tiny t B δ, 1 - best t x ∂RaySpatial.mass sites (charges t) A := by
  have h := RayReached.sub s
  have mt := RayBiasTiny.measurable t B δ
  have me : MeasurableSet (ends s) := A.cover ▸ MeasurableSet.iUnion A.measurable
  have le : ENNReal.ofReal (1-η) ≤
      RaySpatial.mass sites (charges t) A (ends s ∩ tiny t B δ) := by
    rw [RaySpatial.apply A h (me.inter mt),← inter_assoc,inter_self,← RaySpatial.apply A h mt]
    exact total
  apply (mul_le_mul_right le _).trans
  rw [← setLIntegral_const]
  apply le_trans _ (lintegral_mono_set (inter_subset_right (s := ends s)))
  exact setLIntegral_mono' (me.inter mt) fun x hx =>
    tsub_le_tsub_left (upper (h hx.1) (fail short hx.2)) _

theorem actual (high : 0 < η) (small : 0 < δ) (B : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ (tp : 0 < t) (short : t < 1/16),
      ∀ A : Atlas (ends (sample tp short)),
        (1 - (ENNReal.ofReal B ^ 2)⁻¹) * ENNReal.ofReal (1-η) ≤
          ∫⁻ x in tiny t B δ, 1 - best t x ∂RaySpatial.mass sites (charges t) A := by
  filter_upwards [RayBiasRefusal.actual high small B] with t h
  obtain ⟨tp,short,_,total⟩ := h
  exact ⟨tp,short,fun A => local_loss short A (total A)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasLoss
