import Max.Frontiers.ComplementSixthMoment
import Max.Whitney.ProjectedResidual

/-! The sixth-moment certificate bounds the signed mask action on the actual
complementary reconstruction, in the physical graph metric. -/

namespace Max.ComplementSixthMoment

open Matrix MeasureTheory Max.MaskedPairing Max.MixedPairing Max.ProjectedResidual
open scoped ENNReal

set_option autoImplicit false

variable {Ω V I X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [Fintype I] [Fintype X]

/-- Certify the mask matrix on the given complementary coordinates. The
action, sixth moment, and graph energy all use the same reconstructed field.
The reconstructed curl is square-integrable in the graph metric. -/
theorem component_bound_of_sixthMoment {μ : Measure Ω} {cover : Set Ω} {m : Ω → ℝ}
    {m₀ length currentFraction fieldFraction volumeUpper momentUpper : ℝ}
    (current : (I → ℝ) → Ω → V) (field curl : (X → ℝ) → Ω → V)
    (mask : Matrix I X ℝ) (currentMetric : Matrix I I ℝ) (fieldMetric complement : Matrix X X ℝ)
    (coverFinite : μ cover < ∞) (coverBound : μ.real cover ≤ volumeUpper)
    (currentLp : ∀ i, MemLp (current i) 2 μ)
    (fieldLp : ∀ e, MemLp (field (complement *ᵥ e)) 2 μ)
    (fieldL6 : ∀ e, Integrable (fun p => ‖field (complement *ᵥ e) p‖ ^ 6) μ)
    (hm : AEStronglyMeasurable m (μ.restrict cover)) (hm₀ : 0 ≤ m₀)
    (magnitude : ∀ᵐ p ∂μ.restrict cover, |m p| ≤ m₀)
    (action : ∀ i e, mixed mask i (complement *ᵥ e) =
      masked μ cover m (current i) (field (complement *ᵥ e)))
    (currentPhysical : ∀ i, volumeEnergy μ (current i) ≤ energy currentMetric i)
    (currentRestricted : ∀ i,
      volumeEnergy (μ.restrict cover) (current i) ≤ currentFraction * energy currentMetric i)
    (fieldPhysical : ∀ e, MemLp (curl (complement *ᵥ e)) 2 μ ∧
      energy fieldMetric (complement *ᵥ e) =
        graphEnergy μ length (field (complement *ᵥ e)) (curl (complement *ᵥ e)))
    (momentBound : ∀ e, (∫ p, ‖field (complement *ᵥ e) p‖ ^ 6 ∂μ) ≤
      momentUpper * energy fieldMetric (complement *ᵥ e) ^ 3)
    (momentNonneg : 0 ≤ momentUpper) (fieldFractionNonneg : 0 ≤ fieldFraction)
    (cubeCheck : momentUpper * volumeUpper ^ 2 ≤ fieldFraction ^ 3) :
    ComponentBound mask currentMetric fieldMetric complement
      (m₀ ^ 2 * min 1 currentFraction * min 1 fieldFraction) := by
  apply (component_bound_iff mask currentMetric fieldMetric complement _).mpr
  intro i e
  have fieldVolume : volumeEnergy μ (field (complement *ᵥ e)) ≤
      energy fieldMetric (complement *ᵥ e) := by
    rw [(fieldPhysical e).2]
    exact volumeEnergy_le_graphEnergy _ _ _ _
  have energyNonneg := (volumeEnergy_nonnegative _ _).trans fieldVolume
  have fieldRestricted := restrictedVolumeEnergy_le_of_sixthMoment coverFinite coverBound
    (fieldLp e) (fieldL6 e) (momentBound e) momentNonneg energyNonneg fieldFractionNonneg cubeCheck
  rw [action]
  exact masked_squared_le (currentLp i) (fieldLp e) hm hm₀ magnitude (currentPhysical i)
    fieldVolume (currentRestricted i) fieldRestricted

end Max.ComplementSixthMoment

/-- info: 'Max.ComplementSixthMoment.component_bound_of_sixthMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Max.ComplementSixthMoment.component_bound_of_sixthMoment
