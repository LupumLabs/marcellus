import Navier.Stokes3Analytic.TransientGain.Equilibrium.Certificate
import Navier.Stokes3Analytic.TransientGain.PhysicalRepeatedEvolution

/-! Conditional physical onset for the selected positive Bloch fibre.
The premises supply residual-to-equilibrium bounds and a strongly continuous
semigroup with the prescribed shifted generator.
The finite trial and its complete residual are checked in `Equilibrium.Certificate`. -/

namespace Navier.Stokes3Analytic.TransientGain

open Set

/-- Given the selected equilibrium, its supplied residual attachment and the strong
semigroup for its prescribed generator, the same witness solves the real repeated-torus
equation and has normalized initial rate above 0.01/s in both representations. -/
theorem selectedPhysicalOnset_of_residualAttachment (z : SelectedEquilibrium) (attachment : ResidualAttachment z)
    (flow : PositiveLinearizedSemigroup z) :
    let u := fun t => realRepeatedField (flow.evolve t physicalWitness)
    (∃ rate > (1 / 100 : ℝ),
      HasDerivWithinAt (fun t => energyRatio (flow.evolve t physicalWitness) physicalWitness) rate (Ici 0) 0 ∧
      HasDerivWithinAt (fun t => energyRatio (u t) (realRepeatedField physicalWitness)) rate (Ici 0) 0) ∧
    (∀ t : ℝ, 0 < t →
      IsReal (repeatedFieldCoefficients (u t)) ∧
      Solenoidal repeatedEquilibriumLengths (repeatedFieldCoefficients (u t)) ∧
      Memℓp (Momentum.lapCoeff repeatedEquilibriumLengths (repeatedFieldCoefficients (u t))) 2 ∧
      ∃ v : RepeatedVelocityL2, HasDerivAt u v t ∧
        repeatedFieldCoefficients v = repeatedLinearizedAction z (repeatedFieldCoefficients (u t))) ∧
    ∀ T : ℝ, 0 < T → ∃ t ∈ Ioo 0 T,
      1 < energyRatio (flow.evolve t physicalWitness) physicalWitness ∧
      1 < energyRatio (u t) (realRepeatedField physicalWitness) := by
  have margin := selectedEquilibrium_form_margin z attachment
  dsimp only
  refine ⟨⟨_, (lt_div_iff₀ witnessNormSq_pos).mpr margin, physicalEnergyDerivative flow, ?_⟩, ?_, ?_⟩
  · simpa only [realRepeatedField_energyRatio] using physicalEnergyDerivative flow
  · exact realRepeatedField_strong_equation flow physicalStrongWitness
  · intro T hT
    have hform : 0 < sparseForm z.amplitudes := by nlinarith only [margin, witnessNormSq_pos]
    obtain ⟨t, ht, hg⟩ := physicalOnset_of_form flow hform hT
    exact ⟨t, ht, hg, (realRepeatedField_energyRatio _ _).symm ▸ hg⟩

end Navier.Stokes3Analytic.TransientGain
