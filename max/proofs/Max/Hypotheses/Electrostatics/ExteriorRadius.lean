import Max.Hypotheses.Electrostatics.OneCharge
import Mathlib.Analysis.Real.Cardinality

/-! # Choosing an exterior without an isolation hypothesis at the center -/

namespace Max.Hypotheses.Electrostatics.OneCharge

set_option autoImplicit false
open Filter Topology Metric

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {p : ι → V} {q : ι → ℝ}

/-- The noncentral zeros may accumulate at the center. Their radii
still omit a point in every open interval. -/
theorem regular_cut (regular : ∀ x, x ≠ 0 → Equilibrium p q x → Nondegenerate p q x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ ∈ Set.Ioo 0 ε,
      (∀ x ∈ (ball 0 ρ)ᶜ, Equilibrium p q x → x ∈ interior (ball 0 ρ)ᶜ) ∧
      ∀ x ∈ (ball 0 ρ)ᶜ, Equilibrium p q x → Nondegenerate p q x := by
  let T := {x | x ≠ 0 ∧ Equilibrium p q x}
  let U := fun x => {y | field p q y = 0 → y = x}
  obtain ⟨I, count, _, cover⟩ := (HereditarilyLindelofSpace.isLindelof T).elim_nhds_subcover U
    (fun x hx => (regular x hx.1 hx.2).isolated)
  have sub : T ⊆ I := by
    intro x hx
    obtain ⟨y, hy, he⟩ := Set.mem_iUnion₂.mp (cover hx)
    exact (he hx.2.2).symm ▸ hy
  obtain ⟨ρ, hρ, skip⟩ := Set.not_subset.mp (show ¬Set.Ioo 0 ε ⊆ (fun x => ‖x‖) '' T from
    fun h => hε.not_ge (Cardinal.Real.Ioo_countable_iff.mp (((count.mono sub).image _).mono h)))
  have nz (x : V) (hx : x ∈ (ball 0 ρ)ᶜ) : x ≠ 0 := fun h => hx (h ▸ mem_ball_self hρ.1)
  refine ⟨ρ, hρ, fun x hx he => ?_, fun x hx => regular x (nz x hx)⟩
  have lt : ρ < ‖x‖ := lt_of_le_of_ne (by simpa [mem_ball] using hx)
    (fun h => skip ⟨x, ⟨nz x hx, he⟩, h.symm⟩)
  refine mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds lt)] with y hy
  simpa [mem_ball] using hy.le

end Max.Hypotheses.Electrostatics.OneCharge
