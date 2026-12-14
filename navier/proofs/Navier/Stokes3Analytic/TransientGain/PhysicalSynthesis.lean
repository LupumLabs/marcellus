import Navier.Stokes3Analytic.TransientGain.PhysicalRepeated
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! Fourier synthesis in the normalized spatial `L²` space of the repeated torus. -/

set_option autoImplicit false

namespace Navier.Stokes3Analytic.TransientGain

open MeasureTheory Set

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

/-- Spatial coordinates are divided by their respective periods `(128,3,5)`.
The variable on the unit torus thus uses normalized physical volume. -/
abbrev RepeatedScalarL2 := Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 3)))

abbrev RepeatedVelocityL2 := PiLp 2 (fun _ : Fin 3 => RepeatedScalarL2)

private theorem summable_axis_squares (p : FourierL2) (j : Fin 3) : Summable fun l => ‖p l j‖ ^ 2 :=
  (summable_sq_of_memℓp_two p.property).of_nonneg_of_le (fun _ => sq_nonneg _) fun l =>
    pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (p l) j) _

private def fourierAxis (p : FourierL2) (j : Fin 3) : lp (fun _ : Mode => ℂ) 2 :=
  ⟨fun l => p l j, memℓp_gen <| by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using summable_axis_squares p j⟩

/-- Fourier synthesis in each Cartesian coordinate with normalized Haar measure. -/
def repeatedSynthesis (p : FourierL2) : RepeatedVelocityL2 :=
  WithLp.toLp 2 fun j => UnitAddTorus.mFourierBasis.repr.symm (fourierAxis p j)

theorem repeatedSynthesis_coefficients (p : FourierL2) (l : Mode) (j : Fin 3) :
    UnitAddTorus.mFourierCoeff (repeatedSynthesis p j) l = p l j := by
  rw [← UnitAddTorus.mFourierBasis_repr (repeatedSynthesis p j)]
  change UnitAddTorus.mFourierBasis.repr (UnitAddTorus.mFourierBasis.repr.symm (fourierAxis p j)) l = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

private theorem lp_norm_sq_2 {α : Type*} {V : Type*} [NormedAddCommGroup V]
    (v : lp (fun _ : α => V) 2) : ‖v‖ ^ 2 = ∑' l, ‖v l‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) v

/-- Parseval identifies the Cartesian coefficient norm with the actual spatial norm. -/
theorem repeatedSynthesis_norm (p : FourierL2) : ‖repeatedSynthesis p‖ = ‖p‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
  rw [PiLp.norm_sq_eq_of_L2, lp_norm_sq_2]
  simp only [repeatedSynthesis, PiLp.toLp_apply, LinearIsometryEquiv.norm_map, lp_norm_sq_2]
  change (∑ j : Fin 3, ∑' l, ‖p l j‖ ^ 2) = ∑' l, ‖p l‖ ^ 2
  rw [← Summable.tsum_finsetSum (fun j _ => summable_axis_squares p j)]
  exact tsum_congr (fun l => (EuclideanSpace.norm_sq_eq (p l)).symm)

/-- The spatial perturbation with the norm scaled to unnormalized physical volume. -/
def realRepeatedField (w : PositiveFibre) : RepeatedVelocityL2 :=
  repeatedSynthesis (realRepeatedPerturbation w)

theorem realRepeatedField_energyRatio (v w : PositiveFibre) :
    energyRatio (realRepeatedField v) (realRepeatedField w) = energyRatio v w := by
  simpa only [energyRatio, realRepeatedField, repeatedSynthesis_norm]
    using realRepeatedPerturbation_energyRatio v w

theorem physicalRepeatedFieldOnset_of_form {z : SelectedEquilibrium} (flow : PositiveLinearizedSemigroup z)
    (hform : 0 < sparseForm z.amplitudes) {T : ℝ} (hT : 0 < T) :
    ∃ t ∈ Ioo 0 T,
      1 < energyRatio (realRepeatedField (flow.evolve t physicalWitness)) (realRepeatedField physicalWitness) := by
  obtain ⟨t, ht, hgain⟩ := physicalOnset_of_form flow hform hT
  exact ⟨t, ht, (realRepeatedField_energyRatio _ _).symm ▸ hgain⟩

end

end Navier.Stokes3Analytic.TransientGain
