import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentSix
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentResidual
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedRefusal
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayClusterRescue

/-! # Comparing the two residuals on the same six-site sample

For any finite scale horizon K beyond a fixed level, the reached
integral before the grouped fold debit stays near one through K.
After that debit it is small at every level at least the fixed one.
One signed transfer suffices. The witness has a single selected start
and is not asserted to maximize the number of regular equilibria.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentRecovery

open RayPairSplit RaySignedRefusal RayMomentSix RayMomentSplit RayMomentNearby
open RayMomentZone RayAtlas RayReached RayIntegral RayDirection
open Filter Topology Metric Set MeasureTheory
open scoped ENNReal
set_option autoImplicit false
noncomputable section

variable {A t u ρ η : ℝ} {K k L : ℕ}

theorem paid (w : Example A t u K ρ η) (high : 0 < η)
    (h : Covered (P u) (base t u (A*u)) (edge A u) L (closedBall 0 ρ))
    (hk : L ≤ k) (d : ℕ) (B : Atlas (ends w.valid.sample)) :
    ENNReal.ofReal (1-η/2) ≤ RaySpatial.mass (P u) (Q A t u) B
      (zone (P u) (Q A t u) (plans A u) k d) := by
  refine RayBiasCharge.area (half_pos high) w.valid.sample ?_
    (RayMomentZone.isOpen ..).measurableSet B
  intro a ha
  obtain ⟨x,hit,near,_⟩ := w.hit a ha
  exact ⟨x,hit,RayMomentSix.union h near (on_ray hit).1 hk d⟩

theorem small (w : Example A t u K ρ η) (high : 0 < η)
    (h : Covered (P u) (base t u (A*u)) (edge A u) L (closedBall 0 ρ))
    (hk : L ≤ k) (b d : ℕ) (D : ℝ) (B : Atlas (ends w.valid.sample)) :
    RayMomentResidual.rest w.valid.sample B (plans A u) k b d D ≤ ENNReal.ofReal (η/2) := by
  have up : RaySpatial.mass (P u) (Q A t u) B univ ≤ 1 := by
    rw [RaySpatial.apply B (sub _) MeasurableSet.univ,inter_univ,RayApart.charge,
      angular B (sub _) RayBudget.measurable]
    simpa using (RayFinite.actual w.valid.inj w.valid.active 0 w.valid.sample B).1
  apply le_trans _ (RayClusterRescue.subtract _ _ (RayMomentZone.isOpen ..).measurableSet
    up (paid w high h hk d B)
    (RaySignedFee.weight (P u) (Q A t u) (RaySignedList.menu (P u) (Q A t u) (plans A u))))
  exact lintegral_mono_set (compl_subset_compl.mpr subset_union_left)

theorem actual : ∃ ρ > 0, ∃ L : ℕ, ∀ (K : ℕ) (η : ℝ), 0 < η → η < 1 →
    ∀ᶠ A in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∃ w : Example A t u K ρ η, ∀ k b d D (B : Atlas (ends w.valid.sample)),
        (k ≤ K → ENNReal.ofReal (1-η) ≤ RaySignedArea.rest w.valid.sample B
          (RaySignedList.menu (P u) (Q A t u) (plans A u)) k b D) ∧
        (L ≤ k → RayMomentResidual.rest w.valid.sample B (plans A u) k b d D ≤
          ENNReal.ofReal (η/2)) := by
  obtain ⟨r,rp,L,h⟩ := RayMomentSix.radius
  refine ⟨r,rp,L,fun K η high cap => ?_⟩
  filter_upwards [RaySignedRefusal.actual K rp high cap] with A ha
  filter_upwards [ha,h A] with t ht stable
  filter_upwards [ht,stable] with u w patch
  exact ⟨w,fun k b d D B => ⟨fun lo => w.lower k lo b D B _ _,
    fun hi => small w high patch hi b d D B⟩⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayMomentRecovery
