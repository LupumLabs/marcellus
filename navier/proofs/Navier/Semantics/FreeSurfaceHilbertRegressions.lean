import Navier.Semantics.FreeSurfaceHilbert

/-! Complete carriers, unrestricted energy tails and the represented projection. -/

namespace Navier.Semantics.FreeSurfaceHilbertRegressions

open FreeSurfaceVertical FreeSurfacePrimitive FreeSurfacePhysical FreeSurfaceCellCertificate
open FreeSurfaceHilbert

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

noncomputable section

def nominalPoint : Point := ⟨⟨1, 1, 1, 1, 1⟩, by
  constructor <;> constructor <;> norm_num [lower, upper]⟩

theorem complete_admitted_carriers (p : Point) : CompleteSpace (H p) ∧ CompleteSpace (V p) :=
  ⟨H_complete p, V_complete p⟩

theorem continuous_dense_injective_form_inclusion (p : Point) :
    Continuous (inclusion p) ∧ DenseRange (inclusion p) ∧ Function.Injective (inclusion p) :=
  ⟨(inclusion p).continuous, inclusion_dense p, inclusion_injective p⟩

theorem arbitrary_transverse_energy_tails (p : Point) (d transverse : Fin 2 → L2) (i : Fin 2) :
    transverseValue p (energyData p d transverse) i = transverse i := by
  change (massCoordinates p).symm (energyData p d transverse i) 1 = _
  rw [energyData_coordinates]
  rfl

theorem constant_tangential_energy_data_need_no_initial_trace (p : Point) :
    ∃ u : H p, transverseValue p u 0 = one ∧
      (massCoordinates p).symm (u 0) 0 = one ∧
      verticalValue p u 0 0 = 0 := by
  refine ⟨energyData p (fun _ => one) (fun _ => one), ?_, ?_, verticalValue_bottom _ _ _⟩
  · exact arbitrary_transverse_energy_tails _ _ _ _
  · rw [energyData_coordinates]
    rfl

theorem signed_two_phase_normal_trace (p : Point) :
    normalTrace p (energyData p ![one, -one] (fun _ => 0)) = WithLp.toLp 2 ![(1 : ℝ), -1] := by
  apply PiLp.ext
  intro i
  change trace ((massCoordinates p).symm (energyData p ![one, -one] (fun _ => 0) i) 0) = _
  rw [energyData_coordinates]
  fin_cases i <;> simp [trace_one]

theorem energy_bottom_is_normal_only (p : Point) (d transverse : Fin 2 → L2) (i : Fin 2) :
    verticalValue p (energyData p d transverse) i 0 = 0 ∧
      transverseValue p (energyData p d transverse) i = transverse i :=
  ⟨verticalValue_bottom _ _ _, arbitrary_transverse_energy_tails _ _ _ _⟩

def transverseForm (p : Point) (b : Fin 2 → L2) : V p :=
  WithLp.toLp 2 (fun i => strainCoordinates p (WithLp.toLp 2 ![(0 : L2), b i]))

theorem transverse_form_has_zero_longitudinal_projection (p : Point) (b : Fin 2 → L2) :
    longitudinal p (transverseForm p b) = 0 := by
  apply PiLp.ext
  intro i
  change scalarLongitudinal p (strainCoordinates p (WithLp.toLp 2 ![(0 : L2), b i])) = 0
  rw [scalarLongitudinal_coordinates, longitudinalData_apply]
  change strainCoordinates p (WithLp.toLp 2 ![(0 : L2), 0]) = 0
  have zeroData : (WithLp.toLp 2 ![(0 : L2), 0] : Data) = 0 := by
    apply PiLp.ext
    intro j
    fin_cases j <;> rfl
  rw [zeroData, map_zero]

theorem nonzero_transverse_form_is_retained (p : Point) :
    0 < ‖transverseForm p (fun _ => one)‖ ∧
      phaseEnergyNorm p.1 (projectProfiles p (transverseForm p (fun _ => one))) = 0 := by
  have nonzero : transverseForm p (fun _ => one) ≠ 0 := by
    intro zero
    have atZero := congrArg (fun v : V p => v 0) zero
    change strainCoordinates p (WithLp.toLp 2 ![(0 : L2), one]) = (0 : V p) 0 at atZero
    rw [PiLp.zero_apply] at atZero
    have decoded : (WithLp.toLp 2 ![(0 : L2), one] : Data) = 0 := by
      apply (strainCoordinates p).injective
      simpa only [map_zero] using atZero
    have oneZero : one = (0 : L2) := congrArg (fun d : Data => d 1) decoded
    have size := one_norm_sq
    rw [oneZero, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at size
    norm_num at size
  refine ⟨norm_pos_iff.mpr nonzero, ?_⟩
  rw [← longitudinal_profile_norm, transverse_form_has_zero_longitudinal_projection, norm_zero]

theorem dense_form_range_is_proper (p : Point) :
    DenseRange (inclusion p) ∧ ¬Function.Surjective (inclusion p) :=
  ⟨inclusion_dense p, inclusion_not_surjective p⟩

theorem joint_projection_pythagoras (p : Point) (v : V p) :
    ‖v‖ ^ 2 = phaseEnergyNorm p.1 (projectProfiles p v) ^ 2 + ‖v - longitudinal p v‖ ^ 2 := by
  rw [← longitudinal_profile_norm]
  exact longitudinal_norm_split p v

theorem raw_profiles_lift_with_exact_trace_and_norm (p : Point) (phi : PhaseTest) :
    ‖liftProfiles p phi‖ = phaseEnergyNorm p.1 phi ∧
      ∀ i, normalTrace p (inclusion p (liftProfiles p phi)) i = (phi i).top :=
  ⟨liftProfiles_norm p phi, liftProfiles_top p phi⟩

theorem physical_trace_bound_on_both_phases (p : Point) (u : H p) :
    ‖normalTrace p u‖ ^ 2 ≤ (p.1.depth / p.1.density) * ‖u‖ ^ 2 := normalTrace_bound p u

theorem nominal_mass_keeps_transverse_L2 (d transverse : L2) :
    ‖massCoordinates nominalPoint (WithLp.toLp 2 ![d, transverse])‖ ^ 2 =
      ‖K d‖ ^ 2 + ‖d‖ ^ 2 + ‖transverse‖ ^ 2 := by
  rw [massCoordinates_norm, massMap_norm_sq]
  norm_num [nominalPoint]

-- Public theorem axiom guards.

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.massMap_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.massMap_inner

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.strainMap_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.strainMap_inner

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.massMap_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.massMap_norm_sq

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.strainMap_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.strainMap_norm_sq

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.massMap_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.massMap_lower

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.strainMap_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.strainMap_lower

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.massMap_antilipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.massMap_antilipschitz

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.strainMap_antilipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.strainMap_antilipschitz

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.massCoordinates_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.massCoordinates_norm

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.strainCoordinates_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.strainCoordinates_norm

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.H_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.H_complete

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.V_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.V_complete

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.primitiveData_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.primitiveData_apply

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.primitiveData_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.primitiveData_injective

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.primitiveData_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.primitiveData_dense

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.scalarInclusion_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.scalarInclusion_coordinates

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.scalarInclusion_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.scalarInclusion_injective

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.scalarInclusion_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.scalarInclusion_dense

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.inclusion_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.inclusion_apply

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.inclusion_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.inclusion_injective

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.inclusion_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.inclusion_dense

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.scalarInclusion_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.scalarInclusion_norm

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.inclusion_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.inclusion_norm

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.scalarTrace_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.scalarTrace_coordinates

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.scalarTrace_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.scalarTrace_bound

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.normalTrace_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.normalTrace_bound

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.projectProfiles_curvature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.projectProfiles_curvature

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.projectProfiles_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.projectProfiles_contraction

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.normalTrace_projectProfiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.normalTrace_projectProfiles

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.longitudinalData_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.longitudinalData_apply

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.scalarLongitudinal_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.scalarLongitudinal_coordinates

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.scalarLongitudinal_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.scalarLongitudinal_orthogonal

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.longitudinal_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.longitudinal_idempotent

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.longitudinal_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.longitudinal_orthogonal

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.longitudinal_norm_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.longitudinal_norm_split

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.longitudinal_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.longitudinal_contraction

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.longitudinal_profile_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.longitudinal_profile_norm

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.projectProfiles_liftProfiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.projectProfiles_liftProfiles

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.liftProfiles_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.liftProfiles_norm

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.liftProfiles_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.liftProfiles_top

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.liftProfiles_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.liftProfiles_inner

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.energyData_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.energyData_coordinates

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.verticalValue_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.verticalValue_bottom

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.normalTrace_verticalValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.normalTrace_verticalValue

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.scalarInclusion_not_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.scalarInclusion_not_surjective

/-- info: 'Navier.Semantics.FreeSurfaceHilbert.inclusion_not_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbert.inclusion_not_surjective

/-- info: 'Navier.Semantics.FreeSurfaceHilbertRegressions.complete_admitted_carriers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertRegressions.complete_admitted_carriers

/-- info: 'Navier.Semantics.FreeSurfaceHilbertRegressions.continuous_dense_injective_form_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertRegressions.continuous_dense_injective_form_inclusion

/-- info: 'Navier.Semantics.FreeSurfaceHilbertRegressions.arbitrary_transverse_energy_tails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertRegressions.arbitrary_transverse_energy_tails

/-- info: 'Navier.Semantics.FreeSurfaceHilbertRegressions.constant_tangential_energy_data_need_no_initial_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertRegressions.constant_tangential_energy_data_need_no_initial_trace

/-- info: 'Navier.Semantics.FreeSurfaceHilbertRegressions.signed_two_phase_normal_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertRegressions.signed_two_phase_normal_trace

/-- info: 'Navier.Semantics.FreeSurfaceHilbertRegressions.energy_bottom_is_normal_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertRegressions.energy_bottom_is_normal_only

/-- info: 'Navier.Semantics.FreeSurfaceHilbertRegressions.transverse_form_has_zero_longitudinal_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertRegressions.transverse_form_has_zero_longitudinal_projection

/-- info: 'Navier.Semantics.FreeSurfaceHilbertRegressions.nonzero_transverse_form_is_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertRegressions.nonzero_transverse_form_is_retained

/-- info: 'Navier.Semantics.FreeSurfaceHilbertRegressions.dense_form_range_is_proper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertRegressions.dense_form_range_is_proper

/-- info: 'Navier.Semantics.FreeSurfaceHilbertRegressions.joint_projection_pythagoras' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertRegressions.joint_projection_pythagoras

/-- info: 'Navier.Semantics.FreeSurfaceHilbertRegressions.raw_profiles_lift_with_exact_trace_and_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertRegressions.raw_profiles_lift_with_exact_trace_and_norm

/-- info: 'Navier.Semantics.FreeSurfaceHilbertRegressions.physical_trace_bound_on_both_phases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertRegressions.physical_trace_bound_on_both_phases

/-- info: 'Navier.Semantics.FreeSurfaceHilbertRegressions.nominal_mass_keeps_transverse_L2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.FreeSurfaceHilbertRegressions.nominal_mass_keeps_transverse_L2

end
end Navier.Semantics.FreeSurfaceHilbertRegressions
