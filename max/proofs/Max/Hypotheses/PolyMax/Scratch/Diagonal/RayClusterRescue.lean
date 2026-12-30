import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterTest
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterLoss
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayExposeFive
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayBiasLoss

/-! # A fixed support level removes the five-site obstruction

At every target precision the former residual is near one on an
arbitrarily small spatial and field window. One fixed
support level chosen before that precision makes the entire remaining
reached integral tend to zero. The estimate includes every direction
and uses the actual initial component, without assuming its uniqueness
among the regular zeroes of the field.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterRescue

open RayBiasSites RayBiasTiny RayClusterZone RayAtlas RayIntegral RayReached
open Filter Topology Set Metric MeasureTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {t η : ℝ} {s : Level.Sample sites (charges t) 0 (fun _ : Fin 1 => 0)}

theorem subtract (μ : Measure Space) (Z : Set Space) (mz : MeasurableSet Z)
    (up : μ univ ≤ 1) (low : ENNReal.ofReal (1-η) ≤ μ Z) (w : Space → ℝ≥0∞) :
    (∫⁻ x in Zᶜ, 1 - w x ∂μ) ≤ ENNReal.ofReal η := by
  have u : (∫⁻ x in Zᶜ, 1 - w x ∂μ) ≤ μ Zᶜ := by
    simpa only [setLIntegral_const,one_mul] using
      (lintegral_mono (μ := μ.restrict Zᶜ) (f := fun x => 1 - w x)
        (g := fun _ => (1 : ℝ≥0∞)) (fun _ => tsub_le_self))
  apply ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top
  apply (add_le_add low u).trans
  rw [measure_add_measure_compl mz]
  exact up.trans ((show (1 : ℝ≥0∞) = ENNReal.ofReal ((1-η)+η) by simp).le.trans
    ENNReal.ofReal_add_le)

theorem total (short : t < 1/16) (A : Atlas (ends s)) :
    RaySpatial.mass sites (charges t) A univ ≤ 1 := by
  rw [RaySpatial.apply A (RayReached.sub s) MeasurableSet.univ,inter_univ,RayApart.charge,
    angular A (RayReached.sub s) RayBudget.measurable]
  simpa using (RayFinite.actual inj (fun i => (pos short i).ne') 0 s A).1

theorem rescue (C : ℝ) : ∃ L : ℕ, ∀ η : ℝ, 0 < η →
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ (tp : 0 < t) (short : t < 1/16),
      ∀ A : Atlas (ends (sample tp short)),
        (∫⁻ x in (zone sites (charges t) L C)ᶜ, 1 - RayBiasLoss.best t x
          ∂RaySpatial.mass sites (charges t) A) ≤ ENNReal.ofReal η := by
  obtain ⟨L,r,rp,h⟩ := RayClusterTest.uniform C (q := charges 0) (M := RayExposeFive.model)
    off rfl rfl
  have cont : Continuous (fun t => (sites,charges t)) := continuous_const.prodMk varying
  refine ⟨L,fun η high => ?_⟩
  filter_upwards [(cont.continuousAt.eventually h).filter_mono nhdsWithin_le_nhds,
    RayBiasRefusal.actual high rp 1] with t pass hit
  obtain ⟨tp,short,_,mass⟩ := hit
  refine ⟨tp,short,fun A => subtract _ _ (RayClusterZone.isOpen ..).measurableSet
    (total short A) ?_ _⟩
  apply (mass A).trans
  rw [RaySpatial.apply A (RayReached.sub _) (RayBiasTiny.measurable ..),
    RaySpatial.apply A (RayReached.sub _) (RayClusterZone.isOpen ..).measurableSet]
  apply RayApart.mono
  rintro x ⟨ex,tx⟩
  exact ⟨ex,pass x (by simpa only [mem_closedBall,dist_zero_right] using tx.2.1.le)
    (RayReached.sub _ ex).1⟩

theorem actual (C : ℝ) : ∃ L : ℕ, ∀ η δ B : ℝ, 0 < η → 0 < δ →
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ (tp : 0 < t) (short : t < 1/16),
      ∀ A : Atlas (ends (sample tp short)),
        (1 - (ENNReal.ofReal B ^ 2)⁻¹) * ENNReal.ofReal (1-η) ≤
          (∫⁻ x in tiny t B δ, 1 - RayClusterLoss.best sites (charges t) x
            ∂RaySpatial.mass sites (charges t) A) ∧
        (∫⁻ x in (zone sites (charges t) L C)ᶜ, 1 - RayClusterLoss.best sites (charges t) x
          ∂RaySpatial.mass sites (charges t) A) ≤ ENNReal.ofReal η := by
  obtain ⟨L,ok⟩ := rescue C
  refine ⟨L,fun η δ B high small => ?_⟩
  filter_upwards [ok η high,RayBiasLoss.actual high small B] with t h g
  obtain ⟨tp,short,a⟩ := h
  obtain ⟨_,_,b⟩ := g
  exact ⟨tp,short,fun A => ⟨b A,a A⟩⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterRescue
