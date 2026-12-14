import Max.Hypotheses.Electrostatics.FourCapsMixedRegular
import Max.Hypotheses.Electrostatics.ProfileCharts
import Max.Hypotheses.Electrostatics.ProfileInterval

/-! # Four nontrivial components of the physical equilibrium set

Avoiding finitely many critical values preserves the four barriers and
gives local real coordinates on every exceptional component. Ordinary
equilibria cannot join or enlarge those components.
-/

namespace Max.Hypotheses.Electrostatics.FourCaps

open ProfilePairs ProfileCritical

set_option autoImplicit false
noncomputable section

/-- Topological evidence for at least four curves. No upper bound or
classification up to homeomorphism is assumed. -/
structure Curves (S : Set Point) : Prop where
  compact : CompactSpace S
  charts : Nonempty (ChartedSpace ℝ S)
  finite : Finite (ConnectedComponents S)
  four : Nonempty (Fin 4 ↪ ConnectedComponents S)
  large : ∀ x : S, ¬ (connectedComponent x).Countable

structure Example (b : Fin 3 → Point) (A : Fin 3 → ℝ) (h : ℝ) : Prop where
  seven : Fintype.card Site = 7
  distinct : Function.Injective (sites b)
  span : affineSpan ℝ (Set.range (sites b)) = ⊤
  active : ∀ i, charges b A h i ≠ 0
  transverse : ∀ x, Exceptional (sites b) (charges b A h) x →
    ∃ v, inner ℝ x v = 0 ∧ fderiv ℝ (profile b A) x v ≠ 0
  curves : Curves {x | Exceptional (sites b) (charges b A h) x}
  component : ∀ x, Exceptional (sites b) (charges b A h) x →
    connectedComponentIn {y | Equilibrium (sites b) (charges b A h) y} x =
      connectedComponentIn {y | Exceptional (sites b) (charges b A h) y} x

private theorem realize {b : Fin 3 → Point} {A : Fin 3 → ℝ} {t : ℝ}
    (li : LinearIndependent ℝ b) (hu : ∀ i, ‖b i‖ < 1) (nz : ∀ i, A i ≠ 0)
    (ht : t ≠ 0)
    (reg : ∀ x ∈ Metric.sphere (0 : Point) 1, profile b A x = t → ¬ Critical b A x)
    (four : Nonempty (Fin 4 ↪ ConnectedComponents
      {x : Point // x ∈ Metric.sphere 0 1 ∧ profile b A x = t})) :
    Example b A (-t) := by
  have inj := sites_injective li hu
  have active := charges_ne_zero li hu nz (neg_ne_zero.mpr ht)
  refine ⟨card, inj, spanning li, active, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨unit, eq⟩ := (ProfilePairs.exceptional_iff li hu nz).mp hx
    rw [neg_neg] at eq
    exact tangent hu unit (reg x (by simpa using unit) eq)
  · rw [exceptional_set li hu nz, neg_neg]
    obtain ⟨compact, charts, fin, large⟩ := regular_fiber hu reg
    exact ⟨compact, charts, fin, four, large⟩
  · intro x hx
    refine Set.Subset.antisymm ?_ (connectedComponentIn_mono x fun _ hy => hy.1)
    have mem := mem_connectedComponentIn (show x ∈ {y | Equilibrium (sites b)
      (charges b A (-t)) y} from hx.1)
    apply isPreconnected_connectedComponentIn.subset_connectedComponentIn mem
    intro y hy
    by_cases eq : x = y
    · exact eq ▸ hx
    obtain ⟨_, all⟩ := Ordinary.connected inj active isPreconnected_connectedComponentIn
      ⟨x, mem, y, hy, eq⟩ (fun _ h => connectedComponentIn_subset
        {y | Equilibrium (sites b) (charges b A (-t)) y} x h)
    exact (all y hy).1

/-- With the three positive coefficients fixed, regular examples occur
arbitrarily close above the rational threshold. -/
theorem positive_examples {u : ℝ} (hu : level < u) :
    ∃ t ∈ Set.Ioo level u, 0 < t ∧ Example sources (fun _ => 1) (-t) := by
  have lt : level < min u 24 := lt_min hu (by norm_num [level])
  have nz : ∀ _ : Fin 3, (1 : ℝ) ≠ 0 := fun _ => one_ne_zero
  have fin := (finite_critical sources_independent sources_inside nz).image value
  obtain ⟨t, ⟨lo, hi⟩, avoid⟩ := (Set.Ioo_infinite lt).exists_notMem_finite fin
  have pos := lt_trans (by norm_num [level] : 0 < level) lo
  rw [lt_min_iff] at hi
  refine ⟨t, ⟨lo, hi.1⟩, pos, realize sources_independent sources_inside nz pos.ne'
    (fun x hx eq crit => avoid ⟨x, ⟨hx, crit⟩, eq⟩) ?_⟩
  exact four_components (S := {t}) (Set.singleton_subset_iff.mpr lo.le)
    ⟨t, rfl, lo.le, hi.2.le⟩

theorem mixed_examples {u : ℝ} (hu : Mixed.threshold < u) :
    ∃ t ∈ Set.Ioo Mixed.threshold u, t < 0 ∧ Example Mixed.rows Mixed.strengths (-t) := by
  obtain ⟨t, ht, neg, reg, four⟩ := Mixed.regular_above hu
  exact ⟨t, ht, neg, realize Mixed.rows_independent Mixed.rows_inside
    Mixed.strengths_ne_zero neg.ne reg four⟩

end
end Max.Hypotheses.Electrostatics.FourCaps
