import Max.Hypotheses.Electrostatics.SixPairing
import Max.Hypotheses.Electrostatics.WeightRank

/-! # Infinite six-site exceptional sets force a sphere and three signed pairs -/

namespace Max.Hypotheses.Electrostatics

set_option autoImplicit false

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {p : ι → V} {q : ι → ℝ}

/-- No potential, smoothness or connectedness hypothesis. The involution
is unique on the labelled support. -/
theorem six_classification (size : Fintype.card ι = 6) (dim : Module.finrank ℝ V = 3)
    (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (span : affineSpan ℝ (Set.range p) = ⊤)
    (inf : {x | Exceptional p q x}.Infinite) :
    (∃ c, Center p c) ∧ ∃! σ : ι → ι, SixPairing p q σ ∧ ∀ i, q i * q (σ i) < 0 := by
  have zero : {x | Exceptional p q x ∧ Kelvin.potential p q x = 0}.Infinite := by
    intro small
    apply inf
    apply (small.union (finite_nonzero_of_card_le (by omega) hq span)).subset
    intro x hx
    by_cases h : Kelvin.potential p q x = 0
    · exact .inl ⟨hx, h⟩
    exact .inr ⟨hx, h⟩
  obtain ⟨x, ex, val⟩ := zero.nonempty
  obtain ⟨σ, H⟩ := six_zero_pairing size hp hq span zero
  refine ⟨six_zero_sphere size dim hq span zero, σ, ⟨H, H.opposite hq ex val⟩, ?_⟩
  rintro τ ⟨T, _⟩
  exact funext fun i => H.partner_unique hq (T.ne i) (fun w hw => T.law w hw i)

end Max.Hypotheses.Electrostatics
