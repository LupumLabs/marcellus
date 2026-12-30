import Max.Hypotheses.PolyMax.Realization.Transfer
import Max.Hypotheses.PolyMax.Realization.Positive

/-! # A cubic cluster of regular Coulomb equilibria

The determinant convention is that of the field. The positive
orientations in this cluster correspond to the negative Hessian
determinants counted in the polynomial model.
-/

namespace Max.Hypotheses.PolyMax.Realization

open Electrostatics Filter Topology Finset

set_option autoImplicit false
noncomputable section

def clusterSize (D : ℕ) := D * (D-1) * (D-2) / 3

variable {D N : ℕ} {p : Fin N → Space} {q : Fin N → ℝ} {U : Set Space}

/-- A selected family, with no assertion of exhaustiveness in the region. -/
def Cluster (p : Fin N → Space) (q : Fin N → ℝ) (D : ℕ) (U : Set Space) : Prop :=
  ∃ x : Fin (clusterSize D) → Space, Function.Injective x ∧
    (∀ j, x j ∈ U ∧ Nondegenerate p q (x j)) ∧
    2 * (∑ j, if 0 < (fderiv ℝ (field p q) (x j)).det then 1 else 0) =
      clusterSize D + HarmonicJet.δ D

theorem Cluster.persistent (h : Cluster p q D U) (openU : IsOpen U) :
    ∀ᶠ t in 𝓝 (p,q), Cluster t.1 t.2 D U := by
  obtain ⟨x, inj, good, signs⟩ := h
  choose g base cont reg using fun j => signed_regular_branch (good j).2
  have small : ∀ᶠ t in 𝓝 (p,q), ∀ j, g j t ∈ U := by
    refine eventually_all.mpr fun j => (cont j).eventually (openU.mem_nhds ?_)
    simpa only [base] using (good j).1
  have sep := eventually_injective_family cont (by simpa only [base] using inj)
  filter_upwards [eventually_all.mpr reg, small, sep] with t ht he hi
  refine ⟨fun j => g j t, hi, fun j => ⟨he j, (ht j).1⟩, ?_⟩
  rw [← signs]
  apply congrArg (2 * ·)
  refine sum_congr rfl fun j _ => ?_
  rcases mul_pos_iff.mp (ht j).2 with a | a
  · simp only [if_pos a.1, if_pos a.2]
  · simp only [if_neg a.1.not_gt, if_neg a.2.not_gt]

/-- One parameter works for every local model. In particular it may
be fixed before choosing two charts or the physical radius. -/
theorem clusters (D : ℕ) :
    ∃ t : ℝ, ∀ {N} (F : Model D N t) {U : Set Space}, U ∈ 𝓝 (F.chart 0) →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), Cluster (F.p s) (F.charges s) D U := by
  obtain ⟨t, x, inj, good, signs⟩ := (HarmonicJet.nested_roots D).exists
  refine ⟨t, ?_⟩
  intro N F U near
  choose g base cont reg using fun j => F.branch (good j).1 (good j).2.1 (good j).2.2
  have sep := eventually_injective_family cont (by simpa only [base] using inj)
  have small : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ j, F.chart (point s (g j s)) ∈ U := by
    refine eventually_all.mpr fun j => ?_
    have h : Tendsto (fun s => point s (g j s)) (𝓝 0) (𝓝 (0 : Space)) := by
      have c : ContinuousAt (fun s => point s (g j s)) 0 :=
        continuousAt_id.smul (pack.continuous.continuousAt.comp (cont j))
      simpa only [point, zero_smul] using c.tendsto
    exact (F.regular.continuousAt.tendsto.comp h).eventually near
  filter_upwards [eventually_all.mpr reg, (small.and sep).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s state ⟨inside, distinct⟩ hs
  refine ⟨fun j => F.chart (point s (g j s)),
    F.inj.comp ((point_injective (show 0 < s from hs).ne').comp distinct),
    fun j => ⟨inside j, (state j).1⟩, ?_⟩
  unfold clusterSize
  rw [← signs]
  exact congrArg (2 * ·) (sum_congr rfl fun j _ => if_congr (state j).2 rfl rfl)

/-- The sites are fixed. Only strengths and equilibria vary with the ball. -/
theorem positive_cluster (size : positiveSize D ≤ N) :
    ∃ p : Fin N → Space, Function.Injective p ∧ (∀ i, ‖p i‖ = 1) ∧
      ∀ r : ℝ, 0 < r → ∃ q : Fin N → ℝ,
        (∀ i, 0 < q i) ∧ Cluster p q D (Metric.ball 0 r) := by
  obtain ⟨t, realize⟩ := clusters D
  obtain ⟨F, good⟩ := positive_family t size
  refine ⟨F.p, F.inj, F.unit, fun r hr => ?_⟩
  obtain ⟨s, pos, cl⟩ := ((F.charges_positive good).and_eventually
    (realize F.direct (Metric.ball_mem_nhds 0 hr))).exists
  exact ⟨F.charges s, pos, cl⟩

end
end Max.Hypotheses.PolyMax.Realization
