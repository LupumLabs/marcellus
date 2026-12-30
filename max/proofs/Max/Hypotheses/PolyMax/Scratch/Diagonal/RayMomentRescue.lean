import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentDebit
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentSplit
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedRefusal
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterRescue

/-! # One fixed patch removes the six-site obstruction

For every finite scale window and every tolerance the same reached
sample leaves almost unit area unpaid by the signed first derivative
estimate, yet pays all but the tolerance with a single extra patch.
This patch costs two in the absolute position count. Its model and
radius precede the tolerances and the unbounded pair strength.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentRescue

open RayPairSplit RayExposeLocal RayExposeFive RaySignedRefusal RayMomentDebit RayMomentSplit
open RayAtlas RayReached RayIntegral Metric Set MeasureTheory Filter Topology
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {A t u ρ η : ℝ} {K : ℕ}

theorem radius :
    ∃ ρ > 0, ∀ A : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      Region (P u) (Q A t u) (closedBall 0 ρ) model := by
  obtain ⟨r,rp,h⟩ := joint
  refine ⟨r,rp,fun a => ?_⟩
  have c : Continuous (fun z : ℝ × ℝ => (z.1,z.2,a*z.2)) := by fun_prop
  have start : (fun z : ℝ × ℝ => (z.1,z.2,a*z.2)) 0 = (0 : Params) := by simp
  rw [← start] at h
  have k := (c.continuousAt (x := 0)).eventually h
  have left : Continuous (fun t : ℝ => (t,(0:ℝ))) := continuous_id.prodMk continuous_const
  filter_upwards [(left.continuousAt.eventually k.eventually_nhds).filter_mono
    nhdsWithin_le_nhds] with t ht
  have right : Continuous (fun u : ℝ => (t,u)) := continuous_const.prodMk continuous_id
  filter_upwards [self_mem_nhdsWithin,(right.continuousAt.eventually ht).filter_mono
    nhdsWithin_le_nhds] with u up hu
  exact hu a (show 0 < u from up).le rfl

theorem small (w : Example A t u K ρ η) (high : 0 < η)
    (B : Atlas (ends w.valid.sample)) (f : Space → ℝ≥0∞) :
    (∫⁻ x in (closedBall (0:Space) ρ)ᶜ, 1 - f x ∂RaySpatial.mass (P u) (Q A t u) B) ≤
      ENNReal.ofReal (η/2) := by
  apply RayClusterRescue.subtract _ _ measurableSet_closedBall
  · rw [RaySpatial.apply B (sub _) MeasurableSet.univ,inter_univ,RayApart.charge,
      angular B (sub _) RayBudget.measurable]
    simpa using (RayFinite.actual w.valid.inj w.valid.active 0 w.valid.sample B).1
  refine RayBiasCharge.area (half_pos high) w.valid.sample ?_ measurableSet_closedBall B
  intro a ha
  obtain ⟨x,hit,near,_⟩ := w.hit a ha
  exact ⟨x,hit,by simpa only [mem_closedBall,dist_zero_right] using near.le⟩

theorem actual : ∃ ρ > 0, ∀ (K : ℕ) (η : ℝ), 0 < η → η < 1 →
    ∀ᶠ A in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      Region (P u) (Q A t u) (closedBall 0 ρ) model ∧
      ∃ w : Example A t u K ρ η, ∀ k ≤ K, ∀ b D (B : Atlas (ends w.valid.sample)),
        ∀ (ι : Type) [Fintype ι] [Nonempty ι] (L : Fin 6 → ι → ℝ),
          ENNReal.ofReal (1-η) ≤ RaySignedArea.rest w.valid.sample B L k b D ∧
          remaining w.valid.sample B L k b D (closedBall 0 ρ) ≤ ENNReal.ofReal (η/2) := by
  obtain ⟨r,rp,h⟩ := radius
  refine ⟨r,rp,fun K η high cap => ?_⟩
  filter_upwards [RaySignedRefusal.actual K rp high cap] with A ha
  filter_upwards [ha,h A] with t ht stable
  filter_upwards [ht,stable] with u w patch
  refine ⟨patch,w,?_⟩
  intro k hk b D B ι _ _ L
  refine ⟨w.lower k hk b D B ι L,?_⟩
  apply le_trans _ (small w high B (RaySignedFee.weight (P u) (Q A t u) L))
  exact lintegral_mono_set (compl_subset_compl.mpr subset_union_left)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentRescue
