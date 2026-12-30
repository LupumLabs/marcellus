import Max.Hypotheses.PolyMax.Conditioned.Perturbation.Law
import Max.Hypotheses.PolyMax.Conditioned.Typical

/-! # Local upper tails and regular approximations with the charges fixed -/

namespace Max.Hypotheses.PolyMax.Conditioned.Perturbation

open Electrostatics MeasureTheory Metric ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
noncomputable section

/-- Independent displacements in balls of radius 2^(-b) cost 3b bits.
There is no separation or strength-ratio hypothesis. -/
theorem tail :
    ∃ C : ℕ, ∀ {n : ℕ}, 0 < n → ∀ (p : Fin n → Space), (∀ i, ‖p i‖ ≤ 1) →
      ∀ q : Fin n → ℝ, (∀ i, q i ≠ 0) → ∀ b s : ℕ,
      law p b {z | ((C * n * (Nat.clog 2 n + (3*b+s) + 1)^3 : ℕ) : ℕ∞) <
        {x | Equilibrium z q x}.encard} < (1/2 : ℝ≥0∞)^s := by
  obtain ⟨C,h⟩ := SectionBound.tail
  exact ⟨C,fun {_} hn p hp q hq b s => h hn (sections p b) (bounded hp b) q hq s⟩

/-- Every center admits a nearby simple configuration with few equilibria.
All strengths, their signs and the total charge stay fixed. -/
theorem regular_near :
    ∃ C : ℕ, ∀ {n : ℕ}, 0 < n → ∀ (p : Fin n → Space), (∀ i, ‖p i‖ ≤ 1) →
      ∀ q : Fin n → ℝ, (∀ i, q i ≠ 0) → ∀ b : ℕ, ∃ z : Fin n → Space,
      (∀ i, dist (z i) (p i) ≤ 1/2^b) ∧ Function.Injective z ∧
      (∑ i, q i • z i) ≠ 0 ∧ (∀ x, Equilibrium z q x → Nondegenerate z q x) ∧
      {x | Equilibrium z q x}.encard ≤ (C * n * (Nat.clog 2 n + 3*b + 1)^3 : ℕ) := by
  obtain ⟨C,h⟩ := tail
  refine ⟨C,?_⟩
  intro n hn p hp q hq b
  have active : ∃ i, q i ≠ 0 := ⟨⟨0,hn⟩,hq _⟩
  have bound := h hn p hp q hq b 0
  rw [Nat.add_zero,pow_zero] at bound
  by_contra! bad
  apply bound.not_ge
  rw [← measure_univ (μ := law p b)]
  apply measure_mono_ae
  have law' := sections p b
  filter_upwards [near p b,law'.ae_injective,law'.ae_sum_ne active 0,law'.ae_regular active]
    with z hz inj dip reg
  exact fun _ => bad z hz inj dip reg

end
end Max.Hypotheses.PolyMax.Conditioned.Perturbation
