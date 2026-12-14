import Mathlib.Analysis.BoundedVariation
import Mathlib.Topology.Order.Lattice
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join.Graph
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.Ordering
import Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Stability.Paste

/-! # Order of minimizing graphs

In the competitor class of `Graph` (`GraphAdmissible F W a b`: Lipschitz on `[a, b]`, slope in
`[0, 1]` almost everywhere, states in `W`, integrable action), for any integrand `F` and any
state set `W`:

* `GraphAdmissible.min_max`: the class is closed under pointwise `min` and `max`, and
  `graphAction (min f g) + graphAction (max f g) = graphAction f + graphAction g`;
* `graphMinimal_non_crossing`: two graph minimizers with ordered end values at both ends are
  ordered on `[a, b]`, when minimizers with the end values of the lower one are unique.

So the closure and cut-and-paste hypotheses of `Stability.non_crossing` are theorems in this
class. Uniqueness stays a hypothesis.
-/

open MeasureTheory Set

namespace Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join

open Stability (paste_ae paste_ae_cases MinimizesBetween UniqueBetween non_crossing)

variable {F : ℝ × ℝ → ℝ → ℝ} {W : Set (ℝ × ℝ)} {a b : ℝ} {f g : ℝ → ℝ}

/-- A competitor is differentiable almost everywhere on `(a, b]`. -/
theorem GraphAdmissible.ae_differentiableAt (hf : GraphAdmissible F W a b f) :
    ∀ᵐ s ∂volume.restrict (Ioc a b), DifferentiableAt ℝ f s := by
  obtain ⟨C, hC⟩ := hf.lipschitz
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_of_ae hC.ae_differentiableWithinAt_of_mem_real,
    ae_restrict_mem measurableSet_Ioo] with s h hs
  exact (h (Ioo_subset_Icc_self hs)).differentiableAt (Icc_mem_nhds hs.1 hs.2)

/-- **Cut and paste.** Competitors are closed under pointwise `min` and `max`, and the two
actions add up to the actions of the originals. -/
theorem GraphAdmissible.min_max (hf : GraphAdmissible F W a b f)
    (hg : GraphAdmissible F W a b g) :
    GraphAdmissible F W a b (fun s => min (f s) (g s)) ∧
      GraphAdmissible F W a b (fun s => max (f s) (g s)) ∧
      graphAction F a b (fun s => min (f s) (g s)) + graphAction F a b (fun s => max (f s) (g s)) =
        graphAction F a b f + graphAction F a b g := by
  have hab := hf.ordered
  have hfd := hf.ae_differentiableAt
  have hgd := hg.ae_differentiableAt
  have hfs : ∀ᵐ s ∂volume.restrict (Ioc a b), deriv f s ∈ Icc (0 : ℝ) 1 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hf.slope
  have hgs : ∀ᵐ s ∂volume.restrict (Ioc a b), deriv g s ∈ Icc (0 : ℝ) 1 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hg.slope
  have hfi : IntegrableOn (fun s => F (s, f s) (deriv f s)) (Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hf.finite
  have hgi : IntegrableOn (fun s => F (s, g s) (deriv g s)) (Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hg.finite
  have hcases : ∀ᵐ s ∂volume.restrict (Ioc a b),
      (f s ≤ g s ∧ HasDerivAt (fun t => min (f t) (g t)) (deriv f s) s ∧
        HasDerivAt (fun t => max (f t) (g t)) (deriv g s) s) ∨
      (g s < f s ∧ HasDerivAt (fun t => min (f t) (g t)) (deriv g s) s ∧
        HasDerivAt (fun t => max (f t) (g t)) (deriv f s) s) := by
    filter_upwards [ae_restrict_of_ae (paste_ae_cases f g), hfd, hgd] with s h h1 h2
      using h h1 h2
  obtain ⟨Cf, hCf⟩ := hf.lipschitz
  obtain ⟨Cg, hCg⟩ := hg.lipschitz
  set S : Set ℝ := {s | s ∈ Icc a b ∧ f s ≤ g s}
  have hS : MeasurableSet S :=
    (isClosed_Icc.isClosed_le hCf.continuousOn hCg.continuousOn).measurableSet
  have hmin_eq : (fun s => F (s, min (f s) (g s)) (deriv (fun t => min (f t) (g t)) s))
      =ᵐ[volume.restrict (Ioc a b)]
      S.piecewise (fun s => F (s, f s) (deriv f s)) (fun s => F (s, g s) (deriv g s)) := by
    filter_upwards [hcases, ae_restrict_mem measurableSet_Ioc] with s h hs
    rcases h with ⟨hle, e1, -⟩ | ⟨hlt, e1, -⟩
    · rw [Set.piecewise_eq_of_mem _ _ _ (show s ∈ S from ⟨Ioc_subset_Icc_self hs, hle⟩),
        e1.deriv, min_eq_left hle]
    · rw [Set.piecewise_eq_of_notMem _ _ _ (show s ∉ S from fun h => absurd h.2 (not_le.2 hlt)),
        e1.deriv, min_eq_right hlt.le]
  have hmax_eq : (fun s => F (s, max (f s) (g s)) (deriv (fun t => max (f t) (g t)) s))
      =ᵐ[volume.restrict (Ioc a b)]
      S.piecewise (fun s => F (s, g s) (deriv g s)) (fun s => F (s, f s) (deriv f s)) := by
    filter_upwards [hcases, ae_restrict_mem measurableSet_Ioc] with s h hs
    rcases h with ⟨hle, -, e2⟩ | ⟨hlt, -, e2⟩
    · rw [Set.piecewise_eq_of_mem _ _ _ (show s ∈ S from ⟨Ioc_subset_Icc_self hs, hle⟩),
        e2.deriv, max_eq_right hle]
    · rw [Set.piecewise_eq_of_notMem _ _ _ (show s ∉ S from fun h => absurd h.2 (not_le.2 hlt)),
        e2.deriv, max_eq_left hlt.le]
  have hmin_int : IntegrableOn
      (fun s => F (s, min (f s) (g s)) (deriv (fun t => min (f t) (g t)) s)) (Ioc a b) :=
    (Integrable.piecewise hS hfi.integrableOn hgi.integrableOn).congr hmin_eq.symm
  have hmax_int : IntegrableOn
      (fun s => F (s, max (f s) (g s)) (deriv (fun t => max (f t) (g t)) s)) (Ioc a b) :=
    (Integrable.piecewise hS hgi.integrableOn hfi.integrableOn).congr hmax_eq.symm
  have hslope_min : ∀ᵐ s ∂volume.restrict (Ioo a b),
      deriv (fun t => min (f t) (g t)) s ∈ Icc (0 : ℝ) 1 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [hcases, hfs, hgs] with s h h1 h2
    rcases h with ⟨-, e1, -⟩ | ⟨-, e1, -⟩ <;> rw [e1.deriv] <;> assumption
  have hslope_max : ∀ᵐ s ∂volume.restrict (Ioo a b),
      deriv (fun t => max (f t) (g t)) s ∈ Icc (0 : ℝ) 1 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [hcases, hfs, hgs] with s h h1 h2
    rcases h with ⟨-, -, e2⟩ | ⟨-, -, e2⟩ <;> rw [e2.deriv] <;> assumption
  have hlip_min : ∃ C, LipschitzOnWith C (fun s => min (f s) (g s)) (Icc a b) :=
    ⟨max Cf Cg, lipschitzOnWith_iff_restrict.2
      ((lipschitzOnWith_iff_restrict.1 hCf).min (lipschitzOnWith_iff_restrict.1 hCg))⟩
  have hlip_max : ∃ C, LipschitzOnWith C (fun s => max (f s) (g s)) (Icc a b) :=
    ⟨max Cf Cg, lipschitzOnWith_iff_restrict.2
      ((lipschitzOnWith_iff_restrict.1 hCf).max (lipschitzOnWith_iff_restrict.1 hCg))⟩
  refine ⟨⟨hlip_min, hslope_min, fun s hs => ?_,
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hmin_int, hab⟩,
    ⟨hlip_max, hslope_max, fun s hs => ?_,
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hmax_int, hab⟩, ?_⟩
  · rcases min_choice (f s) (g s) with h | h <;> rw [h]
    · exact hf.mem s hs
    · exact hg.mem s hs
  · rcases max_choice (f s) (g s) with h | h <;> rw [h]
    · exact hf.mem s hs
    · exact hg.mem s hs
  · simp only [graphAction, intervalIntegral.integral_of_le hab]
    rw [← integral_add hmin_int hmax_int, ← integral_add hfi hgi]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (paste_ae (fun s y w => F (s, y) w) f g), hfd, hgd]
      with s h h1 h2 using h h1 h2

/-- A graph minimizer minimizes between its own end values. -/
theorem GraphMinimal.minimizesBetween {y : ℝ → ℝ} (h : GraphMinimal F W a b y) :
    MinimizesBetween (GraphAdmissible F W a b) (graphAction F a b) a b (y a) (y b) y :=
  ⟨h.admissible, rfl, rfl, h.minimal⟩

/-- **Ordering.** Two graph minimizers with ordered end values at both ends are ordered on
`[a, b]`, when minimizers with the end values of the lower one are unique. The cut-and-paste
identity is proved, not assumed. -/
theorem graphMinimal_non_crossing {y₁ y₂ : ℝ → ℝ} (h₁ : GraphMinimal F W a b y₁)
    (h₂ : GraphMinimal F W a b y₂) (ha : y₁ a ≤ y₂ a) (hb : y₁ b ≤ y₂ b)
    (unique : UniqueBetween (GraphAdmissible F W a b) (graphAction F a b) a b (y₁ a) (y₁ b)) :
    ∀ s ∈ Icc a b, y₁ s ≤ y₂ s :=
  non_crossing (fun _ _ hf hg => ⟨(hf.min_max hg).1, (hf.min_max hg).2.1⟩)
    (fun _ _ hf hg => (hf.min_max hg).2.2) unique ha hb h₁.minimizesBetween h₂.minimizesBetween

end Navier.HangingFaceFluxSource.RT0Episode.ActionLedger.Join
