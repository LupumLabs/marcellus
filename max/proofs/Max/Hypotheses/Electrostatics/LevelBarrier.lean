import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Separating components by continuous margins -/

namespace Max.Hypotheses.Electrostatics.LevelBarrier

set_option autoImplicit false

/-- Each chosen point has a positive margin in its own region. Crossing
between regions would force a zero of a continuous margin on the fiber. -/
theorem separated_components {ι X : Type*} [TopologicalSpace X] (x : ι → X)
    (m : ι → X → ℝ) (cont : ∀ i, Continuous (m i)) (pos : ∀ i, 0 < m i (x i))
    (unique : ∀ i j, 0 < m j (x i) → i = j) (avoid : ∀ i y, m i y ≠ 0) :
    Nonempty (ι ↪ ConnectedComponents X) := by
  refine ⟨⟨fun i => ConnectedComponents.mk (x i), ?_⟩⟩
  intro i j same
  by_contra ne
  have le : m j (x i) ≤ 0 := le_of_not_gt (ne ∘ unique i j)
  obtain ⟨y, _, hy⟩ := isPreconnected_connectedComponent.intermediate_value
    (ConnectedComponents.coe_eq_coe'.mp same) mem_connectedComponent (cont j).continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨le, (pos j).le⟩)
  exact avoid j y hy

/-- Restrict the margins to the selected part of the domain. They need
only be continuous on the domain, even if their formulas extend further. -/
theorem components {ι X : Type*} [TopologicalSpace X] {domain : Set X} {P : X → Prop}
    (m : ι → X → ℝ) (cont : ∀ i, ContinuousOn (m i) domain)
    (hit : ∀ i, ∃ x ∈ domain, P x ∧ 0 < m i x)
    (disjoint : ∀ {i j x}, 0 < m i x → 0 < m j x → i = j)
    (avoid : ∀ i x, x ∈ domain → P x → m i x ≠ 0) :
    Nonempty (ι ↪ ConnectedComponents {x // x ∈ domain ∧ P x}) := by
  choose x hx hp pos using hit
  let Y := {x // x ∈ domain ∧ P x}
  exact separated_components (fun i => (⟨x i, hx i, hp i⟩ : Y)) (fun i y => m i y.val)
    (fun i => (cont i).comp_continuous continuous_subtype_val (fun y => y.property.1))
    pos (fun i _ h => disjoint (pos i) h)
    (fun i y => avoid i y.val y.property.1 y.property.2)

end Max.Hypotheses.Electrostatics.LevelBarrier
