import Navier.Semantics.FreeSurfaceModeCrosswind
import Navier.Semantics.DriftShearNative

/-! P1 on every element of the form domain `V`, in the tube's own norms.

Phase `i` of `v` is read as the clamped profile `ofSecond f` of its poloidal coordinate
`f = d 0`: value `K K f` (the vertical velocity), slope `K f`, second `f`. The two native
dissipations sum to `‖poloidalV v‖ ^ 2` and the two native kinetic energies to
`‖poloidalH (inclusion v)‖ ^ 2 / 2`, so `native_shear_le` holds on `V` with no extra regularity. -/

namespace Navier.Semantics.DriftShearForm

open Set MeasureTheory FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceCellCertificate
open FreeSurfaceModeFamily FreeSurfaceModeStateSpace FreeSurfaceModeTraction FreeSurfaceModeCrosswind
open DriftShearNative

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-! ### Readers on the strain space -/

section Readers

variable (p : Point) (k : Frequency)

/-- Native profile of phase `i` of a strain element: the clamped profile whose second
derivative is the poloidal coordinate `d 0`. -/
def phaseProfile (v : V p k) (i : Fin 2) : Profile := ofSecond ((strainCoordinates p k).symm (v i) 0)

/-- The second derivative is the poloidal strain coordinate. -/
theorem phaseProfile_second (v : V p k) (i : Fin 2) :
    (phaseProfile p k v i).secondL2 = (strainCoordinates p k).symm (v i) 0 := ofSecond_second _

/-- The slope is `K (d 0)`. -/
theorem phaseProfile_slope (v : V p k) (i : Fin 2) :
    (phaseProfile p k v i).slopeL2 = K ((strainCoordinates p k).symm (v i) 0) := rfl

/-- The value is `K (K (d 0))`. -/
theorem phaseProfile_value (v : V p k) (i : Fin 2) :
    (phaseProfile p k v i).valueL2 = K (K ((strainCoordinates p k).symm (v i) 0)) := rfl

/-- The inclusion into `H` is the vertical primitive of the strain coordinates. -/
theorem inclusion_apply (v : V p k) (i : Fin 2) :
    inclusion p k v i =
      massCoordinates p k (FreeSurfaceHilbert.primitiveData ((strainCoordinates p k).symm (v i))) :=
  rfl

/-- The kinetic coordinate `d_H 0` of the inclusion is the slope. -/
theorem inclusion_slope (v : V p k) (i : Fin 2) :
    (massCoordinates p k).symm (inclusion p k v i) 0 = (phaseProfile p k v i).slopeL2 := by
  rw [inclusion_apply, ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- The vertical velocity of the inclusion is the value. -/
theorem phaseProfile_vertical (v : V p k) (i : Fin 2) :
    (phaseProfile p k v i).value = verticalValue p k (inclusion p k v) i := by
  funext y
  change primitive (phaseProfile p k v i).slopeL2 y = _
  rw [← inclusion_slope]
  rfl

/-- The surface value is the normal velocity trace. -/
theorem phaseProfile_top (v : V p k) (i : Fin 2) :
    (phaseProfile p k v i).top = normalVelocityTrace p k v i := by
  rw [normalVelocityTrace_apply]
  exact ofSecond_top _

/-- The transverse velocity of the inclusion is `K (d 1)`. -/
theorem inclusion_transverse (v : V p k) (i : Fin 2) :
    transverseValue p k (inclusion p k v) i = K ((strainCoordinates p k).symm (v i) 1) := by
  unfold transverseValue
  rw [inclusion_apply, ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- The profiles read only the poloidal part. -/
theorem phaseProfile_poloidalV (v : V p k) :
    phaseProfile p k (poloidalV p k v) = phaseProfile p k v := by
  funext i
  unfold phaseProfile
  rw [poloidalV_apply, scalarPoloidalV_symm, poloidalData_zero]

/-- The native dissipation of `ofSecond f` is `normalLongitudinalDissipation f`. -/
theorem nativeDissipation_ofSecond (f : L2) :
    nativeDissipation p.1.viscosity (waveNumber k) p.1.depth (ofSecond f) =
      normalLongitudinalDissipation p k f := by
  unfold nativeDissipation normalLongitudinalDissipation
  rw [ofSecond_second, ofSecond_slope, ofSecond_value]

/-- The poloidal strain norm is exactly the sum of the two native dissipations. -/
theorem poloidalV_norm_sq (v : V p k) :
    ‖poloidalV p k v‖ ^ 2 =
      ∑ i, nativeDissipation p.1.viscosity (waveNumber k) p.1.depth (phaseProfile p k v i) := by
  rw [form_dissipation]
  apply Finset.sum_congr rfl
  intro i _
  rw [poloidalV_apply, scalarPoloidalV_symm, poloidalData_zero, poloidalData_one, phaseProfile,
    nativeDissipation_ofSecond]
  simp [transverseDissipation]

/-- Half the poloidal kinetic norm of the inclusion is exactly the sum of the two native
kinetic energies. -/
theorem poloidalH_norm_sq (v : V p k) :
    ‖poloidalH p k (inclusion p k v)‖ ^ 2 / 2 =
      ∑ i, nativeKinetic p.1.density (waveNumber k) p.1.depth (phaseProfile p k v i) := by
  have depth := p.2.depth
  have wave := waveNumber_pos k
  have phase : ∀ i, ‖poloidalH p k (inclusion p k v) i‖ ^ 2 =
      2 * nativeKinetic p.1.density (waveNumber k) p.1.depth (phaseProfile p k v i) := by
    intro i
    rw [poloidalH_apply, inclusion_apply, scalarPoloidalH_coordinates, massCoordinates_norm,
      massMap_norm_sq, poloidalData_zero, poloidalData_one, FreeSurfaceHilbert.primitiveData_apply]
    unfold nativeKinetic phaseProfile
    rw [ofSecond_slope, ofSecond_value, norm_zero]
    field_simp
    ring
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two, phase, phase]
  ring

end Readers

/-! ### P1 on the form domain -/

/-- Drift shear production on a strain element, read through its native phase profiles. -/
def formShear (p : Point) (k : Frequency) (α : ℝ) (g : ℝ → ℝ) (v : V p k) : ℝ :=
  nativeShear p.1.density α (waveNumber k) g (phaseProfile p k v)

/-- The production reads only the poloidal part. -/
theorem formShear_poloidalV (p : Point) (k : Frequency) (α : ℝ) (g : ℝ → ℝ) (v : V p k) :
    formShear p k α g (poloidalV p k v) = formShear p k α g v := by
  unfold formShear
  rw [phaseProfile_poloidalV]

/-- P1 on every element of the form domain, in the tube's norms: dissipation
`‖poloidalV v‖ ^ 2`, kinetic energy `‖poloidalH (inclusion v)‖ ^ 2 / 2`. -/
theorem shear_form_le (p : Point) (k : Frequency) {α ν e1 θ : ℝ} {u g : ℝ → ℝ}
    (kinematic : ν = p.1.viscosity / p.1.density) (weight : 0 < e1) (split : 0 < θ)
    (speed : AbsolutelyContinuousOnInterval u 0 1)
    (shear : ∀ᵐ s ∂unitMeasure, HasDerivAt u (p.1.depth * g s) s) (v : V p k) :
    |formShear p k α g v| ≤ e1 * (1 + θ) * ‖poloidalV p k v‖ ^ 2 +
      (α ^ 2 * nativeMoment p.1.depth u / (2 * e1 * ν) +
        e1 * (1 + 1 / θ) * ν * waveNumber k ^ 4 * p.1.depth ^ 2) *
          (‖poloidalH p k (inclusion p k v)‖ ^ 2 / 2) := by
  rw [poloidalV_norm_sq, poloidalH_norm_sq]
  exact native_shear_le (phaseProfile p k v) p.2.depth (waveNumber_pos k) p.2.density
    p.2.viscosity kinematic weight split speed shear

/-- The pointwise row of `DissipativeKineticBound`: fraction `e1 (1 + θ)` of the dissipation,
half the P1 rate on the kinetic norm. -/
theorem shear_kinetic_le (p : Point) (k : Frequency) {α ν e1 θ : ℝ} {u g : ℝ → ℝ}
    (kinematic : ν = p.1.viscosity / p.1.density) (weight : 0 < e1) (split : 0 < θ)
    (speed : AbsolutelyContinuousOnInterval u 0 1)
    (shear : ∀ᵐ s ∂unitMeasure, HasDerivAt u (p.1.depth * g s) s) (w : W p k) :
    formShear p k α g (formVelocity p k w) ≤ e1 * (1 + θ) * ‖formVelocity p k w‖ ^ 2 +
      (α ^ 2 * nativeMoment p.1.depth u / (2 * e1 * ν) +
        e1 * (1 + 1 / θ) * ν * waveNumber k ^ 4 * p.1.depth ^ 2) / 2 *
          ‖velocity p k (stateInclusion p k w)‖ ^ 2 := by
  have bound := shear_form_le p k (α := α) kinematic weight split speed shear (formVelocity p k w)
  have strain : ‖poloidalV p k (formVelocity p k w)‖ ^ 2 ≤ ‖formVelocity p k w‖ ^ 2 := by
    have sectors := V_inner_split p k (formVelocity p k w) (formVelocity p k w)
    simp only [real_inner_self_eq_norm_sq] at sectors
    nlinarith [sq_nonneg ‖transverseV p k (formVelocity p k w)‖]
  have kinetic : ‖poloidalH p k (inclusion p k (formVelocity p k w))‖ ^ 2 ≤
      ‖inclusion p k (formVelocity p k w)‖ ^ 2 := by
    have sectors := H_inner_split p k (inclusion p k (formVelocity p k w))
      (inclusion p k (formVelocity p k w))
    simp only [real_inner_self_eq_norm_sq] at sectors
    nlinarith [sq_nonneg ‖transverseH p k (inclusion p k (formVelocity p k w))‖]
  have positive : 0 < ν := by
    rw [kinematic]
    exact div_pos p.2.viscosity p.2.density
  have moment := nativeMoment_nonneg p.1.depth u
  have rate : 0 ≤ α ^ 2 * nativeMoment p.1.depth u / (2 * e1 * ν) +
      e1 * (1 + 1 / θ) * ν * waveNumber k ^ 4 * p.1.depth ^ 2 := by positivity
  have fraction : 0 ≤ e1 * (1 + θ) := by positivity
  rw [stateInclusion_velocity]
  nlinarith [le_abs_self (formShear p k α g (formVelocity p k w)),
    mul_le_mul_of_nonneg_left strain fraction, mul_le_mul_of_nonneg_left kinetic rate]

end

end Navier.Semantics.DriftShearForm

/-- info: 'Navier.Semantics.DriftShearForm.phaseProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearForm.phaseProfile

/-- info: 'Navier.Semantics.DriftShearForm.phaseProfile_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearForm.phaseProfile_second

/-- info: 'Navier.Semantics.DriftShearForm.phaseProfile_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearForm.phaseProfile_slope

/-- info: 'Navier.Semantics.DriftShearForm.phaseProfile_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearForm.phaseProfile_value

/-- info: 'Navier.Semantics.DriftShearForm.inclusion_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearForm.inclusion_apply

/-- info: 'Navier.Semantics.DriftShearForm.inclusion_slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearForm.inclusion_slope

/-- info: 'Navier.Semantics.DriftShearForm.phaseProfile_vertical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearForm.phaseProfile_vertical

/-- info: 'Navier.Semantics.DriftShearForm.phaseProfile_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearForm.phaseProfile_top

/-- info: 'Navier.Semantics.DriftShearForm.inclusion_transverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearForm.inclusion_transverse

/-- info: 'Navier.Semantics.DriftShearForm.phaseProfile_poloidalV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearForm.phaseProfile_poloidalV

/-- info: 'Navier.Semantics.DriftShearForm.nativeDissipation_ofSecond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearForm.nativeDissipation_ofSecond

/-- info: 'Navier.Semantics.DriftShearForm.poloidalV_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearForm.poloidalV_norm_sq

/-- info: 'Navier.Semantics.DriftShearForm.poloidalH_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearForm.poloidalH_norm_sq

/-- info: 'Navier.Semantics.DriftShearForm.formShear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearForm.formShear

/-- info: 'Navier.Semantics.DriftShearForm.formShear_poloidalV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearForm.formShear_poloidalV

/-- info: 'Navier.Semantics.DriftShearForm.shear_form_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearForm.shear_form_le

/-- info: 'Navier.Semantics.DriftShearForm.shear_kinetic_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftShearForm.shear_kinetic_le
