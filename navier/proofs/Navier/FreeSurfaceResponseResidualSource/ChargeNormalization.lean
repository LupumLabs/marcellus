import Navier.FreeSurfaceResponseResidualSource.FactorNormalization
import Navier.FreeSurfaceResponseResidualSource.ScaleAssembly
import Navier.FreeSurfaceResponse.ResidualPhaseGram

/-! Actual scalar moments and Scale increments in the source common-denominator
chart. Original physical-parameter and residual-field contact is separate.
The pure scaling identities are reused rather than reproved. -/

open Aeneas Aeneas.Std Result WP NavierFreeSurfaceResponseResidualSource
open Navier.SourceProofs.Arithmetic (denote)
open scoped BigOperators

namespace Navier.FreeSurfaceResponseResidualSource.ChargeNormalization

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

open free_surface.response.residual
open Navier.FreeSurfaceResponse
open FactorNormalization

def duration (inputs : Inputs) : ℚ := D inputs / S inputs

def poloidalDivisor (inputs : Inputs) (mode : U64) : ℚ :=
  ResidualScaling.poloidalDenominator L (D inputs) (modeValue mode) (Z inputs) (H inputs) (S inputs) P

def transverseDivisor (inputs : Inputs) : ℚ :=
  ResidualScaling.transverseDenominator L (D inputs) (H inputs) (S inputs) P

def kinematicDivisor (inputs : Inputs) : ℚ :=
  ResidualScaling.kinematicDenominator L (D inputs) (S inputs)

def poloidalWeight (inputs : Inputs) (mode : U64) : ℚ :=
  2*(modeValue mode*Z inputs^2/S inputs^2)*(H inputs/S inputs)^3/(U inputs/S inputs) +
    (modeValue mode*Z inputs^2/S inputs^2)^2*(H inputs/S inputs)^5/(2*(U inputs/S inputs))

def transverseWeight (inputs : Inputs) (mode : U64) : ℚ :=
  (H inputs/S inputs)/((U inputs/S inputs)*(modeValue mode*Z inputs^2/S inputs^2))

def kinematicWeight (inputs : Inputs) (mode : U64) : ℚ :=
  (R inputs/S inputs)*(G inputs/S inputs)+(C inputs/S inputs)*(modeValue mode*Z inputs^2/S inputs^2)

private theorem basis_nonzero : (L : ℚ) ≠ 0 := by norm_num [L, ResidualScaling.basisScale]
private theorem primitive_nonzero : (P : ℚ) ≠ 0 := by norm_num [P, ResidualScaling.primitiveScale]
private theorem moment_nonzero : (M : ℚ) ≠ 0 := by norm_num [M, ResidualScaling.momentScale]

theorem poloidal_fraction (inputs : Inputs) (mode : U64) (factors : Factors)
    (denominator : reference.Register 160#usize) (value : ℚ)
    (actual_factors : FactorAssembly.FactorsMeaning inputs mode factors)
    (actual_denominator : assembly.denominator inputs = ok (.Ok denominator))
    (nonzero : NonzeroInputs inputs) :
    (denote factors.charge_p : ℚ)*value/(denote denominator : ℚ) =
      duration inputs*poloidalWeight inputs mode*(value/(M*poloidalDivisor inputs mode^2)) := by
  have factors := factors_meaning inputs mode factors actual_factors
  rw [factors.charge_p, denominator_successful inputs denominator actual_denominator]
  unfold duration poloidalWeight poloidalDivisor
  rw [ResidualScaling.poloidalFactor_scale (S inputs) (H inputs) (U inputs) (Z inputs)
    (modeValue mode) nonzero.scale nonzero.viscosity]
  simpa only [denominatorQ] using (ResidualScaling.poloidal_charge_scale
    L (D inputs) (S inputs) P M (H inputs) (U inputs) (Z inputs) (modeValue mode) value
    basis_nonzero nonzero.duration nonzero.scale primitive_nonzero moment_nonzero
    nonzero.height nonzero.viscosity nonzero.wavenumber (catalogue_nonzero mode actual_factors.mode)).symm

theorem transverse_fraction (inputs : Inputs) (mode : U64) (factors : Factors)
    (denominator : reference.Register 160#usize) (value : ℚ)
    (actual_factors : FactorAssembly.FactorsMeaning inputs mode factors)
    (actual_denominator : assembly.denominator inputs = ok (.Ok denominator))
    (nonzero : NonzeroInputs inputs) :
    (denote factors.charge_t : ℚ)*value/(denote denominator : ℚ) =
      duration inputs*transverseWeight inputs mode*(value/(M*transverseDivisor inputs^2)) := by
  have factors := factors_meaning inputs mode factors actual_factors
  rw [factors.charge_t, denominator_successful inputs denominator actual_denominator]
  unfold duration transverseWeight transverseDivisor
  rw [ResidualScaling.transverseFactor_scale (S inputs) (H inputs) (U inputs) (Z inputs)
    (modeValue mode) nonzero.scale nonzero.viscosity nonzero.wavenumber
    (catalogue_nonzero mode actual_factors.mode)]
  simpa only [denominatorQ] using (ResidualScaling.transverse_charge_scale
    L (D inputs) (S inputs) P M (H inputs) (U inputs) (Z inputs) (modeValue mode) value
    basis_nonzero nonzero.duration nonzero.scale primitive_nonzero moment_nonzero
    nonzero.height nonzero.viscosity nonzero.wavenumber (catalogue_nonzero mode actual_factors.mode)).symm

theorem kinematic_fraction (inputs : Inputs) (mode : U64) (factors : Factors)
    (denominator : reference.Register 160#usize) (value : ℚ)
    (actual_factors : FactorAssembly.FactorsMeaning inputs mode factors)
    (actual_denominator : assembly.denominator inputs = ok (.Ok denominator))
    (nonzero : NonzeroInputs inputs) :
    (denote factors.charge_k : ℚ)*value/(denote denominator : ℚ) =
      duration inputs*kinematicWeight inputs mode*(value/(M*kinematicDivisor inputs^2)) := by
  have factors := factors_meaning inputs mode factors actual_factors
  rw [factors.charge_k, denominator_successful inputs denominator actual_denominator]
  unfold duration kinematicWeight kinematicDivisor
  rw [ResidualScaling.restoring_scale (S inputs) (R inputs) (G inputs) (C inputs) (Z inputs)
    (modeValue mode) nonzero.scale]
  simpa only [denominatorQ, show (2 : ℚ)*20 = 40 by norm_num] using (ResidualScaling.kinematic_charge_scale
    L (D inputs) (S inputs) P M (H inputs) (R inputs) (U inputs) (G inputs) (C inputs) (Z inputs)
    (modeValue mode) value basis_nonzero nonzero.duration nonzero.scale primitive_nonzero moment_nonzero
    nonzero.height nonzero.viscosity nonzero.wavenumber).symm

def channelDivisor (inputs : Inputs) (mode : U64) (channel : Usize) : ℚ :=
  if channel = 0#usize then poloidalDivisor inputs mode
  else if channel = 1#usize then transverseDivisor inputs else kinematicDivisor inputs

def channelWeight (inputs : Inputs) (mode : U64) (channel : Usize) : ℚ :=
  if channel = 0#usize then poloidalWeight inputs mode
  else if channel = 1#usize then transverseWeight inputs mode else kinematicWeight inputs mode

theorem channel_fraction (workspace : Workspace) (mode : U64) (channel : Usize)
    (bound : channel.val < 3) (value : ℚ)
    (actual_factors : FactorAssembly.FactorsMeaning workspace.inputs mode workspace.factors)
    (actual_denominator : assembly.denominator workspace.inputs = ok (.Ok workspace.denominator))
    (nonzero : NonzeroInputs workspace.inputs) :
    (ScaleAssembly.factorValue workspace channel : ℚ)*value/(denote workspace.denominator : ℚ) =
      duration workspace.inputs*channelWeight workspace.inputs mode channel*
        (value/(M*channelDivisor workspace.inputs mode channel^2)) := by
  have cases : channel = 0#usize ∨ channel = 1#usize ∨ channel = 2#usize := by scalar_tac
  rcases cases with zero | one | two
  · subst channel
    simpa [ScaleAssembly.factorValue, channelWeight, channelDivisor] using
      poloidal_fraction workspace.inputs mode workspace.factors workspace.denominator value
        actual_factors actual_denominator nonzero
  · subst channel
    simpa [ScaleAssembly.factorValue, channelWeight, channelDivisor] using
      transverse_fraction workspace.inputs mode workspace.factors workspace.denominator value
        actual_factors actual_denominator nonzero
  · subst channel
    simpa [ScaleAssembly.factorValue, channelWeight, channelDivisor] using
      kinematic_fraction workspace.inputs mode workspace.factors workspace.denominator value
        actual_factors actual_denominator nonzero

def MomentsExact (workspace : Workspace) : Prop :=
  ∀ channel (bound : channel.val < 3),
    SignedArithmetic.denote (ScaleAssembly.moment workspace channel bound) =
      ResidualTensor.integerMoment (MomentGram.storedCoefficients workspace channel)

theorem completed_exact (state : State) (complete : MomentTraversal.Completed state) :
    MomentsExact state.workspace := by
  intro channel bound
  exact MomentGram.completed_integerMoment state complete channel bound

theorem moment_scaled_meaning (workspace : Workspace) (exact_moments : MomentsExact workspace)
    (channel : Usize) (bound : channel.val < 3) (divisor : ℚ) :
    ResidualMoments.tensorGram (fun time power =>
      (MomentGram.storedCoefficients workspace channel time power : ℚ)/divisor) =
      (SignedArithmetic.denote (ScaleAssembly.moment workspace channel bound) : ℚ)/(M*divisor^2) := by
  rw [exact_moments channel bound]
  exact ResidualTensor.integerMoment_scaled_meaning (MomentContraction.spatialSize_bounds channel).2 _ divisor

def componentNumerator (workspace : Workspace) (channel : Usize) (bound : channel.val < 3) : ℚ :=
  (SignedArithmetic.denote (ScaleAssembly.moment workspace channel bound) : ℚ)*
    (ScaleAssembly.factorValue workspace channel : ℚ)

theorem scaled_component_successful (workspace : Workspace) (channel : Usize) (bound : channel.val < 3)
    (output : arithmetic.Integer 160#usize)
    (called : scale_component workspace channel = ok (.Ok output)) :
    (SignedArithmetic.denote output : ℚ) = componentNumerator workspace channel bound := by
  have correct := ScaleAssembly.component_spec workspace channel bound
  rw [called, spec_ok] at correct
  unfold componentNumerator
  exact_mod_cast correct.1

/-- The source factor, actual denominator and actual completed moment identify
one normalized scalar Gram charge without a supplied residual column. -/
theorem completed_channel_charge (workspace : Workspace) (exact_moments : MomentsExact workspace)
    (mode : U64) (channel : Usize) (bound : channel.val < 3)
    (actual_factors : FactorAssembly.FactorsMeaning workspace.inputs mode workspace.factors)
    (actual_denominator : assembly.denominator workspace.inputs = ok (.Ok workspace.denominator))
    (nonzero : NonzeroInputs workspace.inputs) :
    componentNumerator workspace channel bound/(denote workspace.denominator : ℚ) =
      duration workspace.inputs*channelWeight workspace.inputs mode channel*
        ResidualMoments.tensorGram (fun time power =>
          (MomentGram.storedCoefficients workspace channel time power : ℚ)/
            channelDivisor workspace.inputs mode channel) := by
  calc
    _ = (ScaleAssembly.factorValue workspace channel : ℚ)*
        (SignedArithmetic.denote (ScaleAssembly.moment workspace channel bound) : ℚ)/
          (denote workspace.denominator : ℚ) := by unfold componentNumerator; ring
    _ = _ := by
      rw [channel_fraction workspace mode channel bound _ actual_factors actual_denominator nonzero,
        ← moment_scaled_meaning workspace exact_moments channel bound]

theorem completed_charge (state : State) (complete : MomentTraversal.Completed state)
    (mode : U64) (channel : Usize) (bound : channel.val < 3)
    (actual_factors : FactorAssembly.FactorsMeaning state.workspace.inputs mode state.workspace.factors)
    (actual_denominator : assembly.denominator state.workspace.inputs = ok (.Ok state.workspace.denominator))
    (nonzero : NonzeroInputs state.workspace.inputs) :
    componentNumerator state.workspace channel bound/(denote state.workspace.denominator : ℚ) =
      duration state.workspace.inputs*channelWeight state.workspace.inputs mode channel*
        ResidualMoments.tensorGram (fun time power =>
          (MomentGram.storedCoefficients state.workspace channel time power : ℚ)/
            channelDivisor state.workspace.inputs mode channel) :=
  completed_channel_charge state.workspace (completed_exact state complete) mode channel bound
    actual_factors actual_denominator nonzero

theorem scaled_component_charge (workspace : Workspace) (exact_moments : MomentsExact workspace)
    (mode : U64) (channel : Usize) (bound : channel.val < 3) (output : arithmetic.Integer 160#usize)
    (called : scale_component workspace channel = ok (.Ok output))
    (actual_factors : FactorAssembly.FactorsMeaning workspace.inputs mode workspace.factors)
    (actual_denominator : assembly.denominator workspace.inputs = ok (.Ok workspace.denominator))
    (nonzero : NonzeroInputs workspace.inputs) :
    (SignedArithmetic.denote output : ℚ)/(denote workspace.denominator : ℚ) =
      duration workspace.inputs*channelWeight workspace.inputs mode channel*
        ResidualMoments.tensorGram (fun time power =>
          (MomentGram.storedCoefficients workspace channel time power : ℚ)/
            channelDivisor workspace.inputs mode channel) := by
  rw [scaled_component_successful workspace channel bound output called]
  exact completed_channel_charge workspace exact_moments mode channel bound actual_factors actual_denominator nonzero

theorem scale_preserves_exact {before after : State} {valid : ScaleAssembly.CursorValid before}
    (advanced : ScaleAssembly.Advanced before valid after) (exact_moments : MomentsExact before.workspace)
    (more_channels : before.index.val < 2) : MomentsExact after.workspace := by
  have moments := advanced.cursor.moments
  rw [if_neg (by omega : ¬before.index.val+1 = 3)] at moments
  intro channel bound
  have coefficients : MomentGram.storedCoefficients after.workspace channel =
      MomentGram.storedCoefficients before.workspace channel := by rw [advanced.frame]; rfl
  change SignedArithmetic.denote (ScaleAssembly.arrayAt after.workspace.moments ⟨channel.val, bound⟩) = _
  rw [moments, coefficients]
  exact exact_moments channel bound

/-- After the final channel, old Gram moments are reset rather than preserved. -/
theorem scale_final_reset {before after : State} {valid : ScaleAssembly.CursorValid before}
    (advanced : ScaleAssembly.Advanced before valid after) (last_channel : before.index.val = 2) :
    after.workspace.moments = ScaleAssembly.zeroMoments ∧
      ∀ channel (bound : channel.val < 3),
        SignedArithmetic.denote (ScaleAssembly.moment after.workspace channel bound) = 0 := by
  have moments := advanced.cursor.moments
  rw [if_pos (by omega : before.index.val+1 = 3)] at moments
  refine ⟨moments, ?_⟩
  intro channel bound
  change SignedArithmetic.denote (ScaleAssembly.arrayAt after.workspace.moments ⟨channel.val, bound⟩) = 0
  rw [moments, ScaleAssembly.zero_moment]
  exact SignedArithmetic.zero_value _

theorem scale_increment {before after : State} {valid : ScaleAssembly.CursorValid before}
    (advanced : ScaleAssembly.Advanced before valid after) (exact_moments : MomentsExact before.workspace)
    (mode : U64)
    (actual_factors : FactorAssembly.FactorsMeaning before.workspace.inputs mode before.workspace.factors)
    (actual_denominator : assembly.denominator before.workspace.inputs = ok (.Ok before.workspace.denominator))
    (nonzero : NonzeroInputs before.workspace.inputs) :
    ((SignedArithmetic.denote (ScaleAssembly.charge after.workspace before.index valid.index) : ℚ)-
      (SignedArithmetic.denote (ScaleAssembly.charge before.workspace before.index valid.index) : ℚ))/
        (denote before.workspace.denominator : ℚ) =
      duration before.workspace.inputs*channelWeight before.workspace.inputs mode before.index*
        ResidualMoments.tensorGram (fun time power =>
          (MomentGram.storedCoefficients before.workspace before.index time power : ℚ)/
            channelDivisor before.workspace.inputs mode before.index) := by
  obtain ⟨scaled, value, _, _, installed, equation, _⟩ := advanced.accumulation
  have selected : ScaleAssembly.charge after.workspace before.index valid.index = value := by
    change ScaleAssembly.arrayAt after.workspace.charges ⟨before.index.val, valid.index⟩ = value
    rw [installed]
    exact Array.getElem_Nat_set_eq before.workspace.charges before.index before.index.val value (by simpa using valid.index) rfl
  have difference :
      (SignedArithmetic.denote (ScaleAssembly.charge after.workspace before.index valid.index) : ℚ)-
        (SignedArithmetic.denote (ScaleAssembly.charge before.workspace before.index valid.index) : ℚ) =
          componentNumerator before.workspace before.index valid.index := by
    rw [selected]
    have cast := congrArg (fun integer : ℤ => (integer : ℚ)) equation
    push_cast at cast
    rw [cast]
    unfold componentNumerator
    ring
  rw [difference]
  exact completed_channel_charge before.workspace exact_moments mode before.index valid.index
    actual_factors actual_denominator nonzero

theorem scale_successful_increment (receipt : free_surface.response.Receipt) (before after : State)
    (valid : ScaleAssembly.CursorValid before) (stage : before.stage = .Scale)
    (counter : before.completed_batches.val < 18446744073709551615)
    (called : step receipt before = ok (.Ok (), after))
    (exact_moments : MomentsExact before.workspace) (mode : U64)
    (actual_factors : FactorAssembly.FactorsMeaning before.workspace.inputs mode before.workspace.factors)
    (actual_denominator : assembly.denominator before.workspace.inputs = ok (.Ok before.workspace.denominator))
    (nonzero : NonzeroInputs before.workspace.inputs) :
    ScaleAssembly.Advanced before valid after ∧
      ((SignedArithmetic.denote (ScaleAssembly.charge after.workspace before.index valid.index) : ℚ)-
        (SignedArithmetic.denote (ScaleAssembly.charge before.workspace before.index valid.index) : ℚ))/
          (denote before.workspace.denominator : ℚ) =
        duration before.workspace.inputs*channelWeight before.workspace.inputs mode before.index*
          ResidualMoments.tensorGram (fun time power =>
            (MomentGram.storedCoefficients before.workspace before.index time power : ℚ)/
              channelDivisor before.workspace.inputs mode before.index) := by
  have advanced := ScaleAssembly.step_successful receipt before after valid stage counter called
  exact ⟨advanced, scale_increment advanced exact_moments mode actual_factors actual_denominator nonzero⟩

theorem phase_charge (inputs : Inputs) (mode : U64) (workspace : Fin 2 → Workspace)
    (same_inputs : ∀ phase, (workspace phase).inputs = inputs)
    (exact_moments : ∀ phase, MomentsExact (workspace phase))
    (actual_factors : ∀ phase, FactorAssembly.FactorsMeaning inputs mode (workspace phase).factors)
    (actual_denominator : ∀ phase, assembly.denominator inputs = ok (.Ok (workspace phase).denominator))
    (nonzero : NonzeroInputs inputs) (channel : Usize) (bound : channel.val < 3) :
    (((∑ phase, componentNumerator (workspace phase) channel bound/
      (denote (workspace phase).denominator : ℚ)) : ℚ) : ℝ) =
      ((duration inputs*channelWeight inputs mode channel : ℚ) : ℝ)*
        ResidualMoments.gram (ResidualPhaseGram.phaseL2Coefficients
          (fun phase time power => (MomentGram.storedCoefficients (workspace phase) channel time power : ℚ)/
            channelDivisor inputs mode channel)) := by
  have contact (phase : Fin 2) : componentNumerator (workspace phase) channel bound/
      (denote (workspace phase).denominator : ℚ) =
      duration inputs*channelWeight inputs mode channel*
        ResidualMoments.tensorGram (fun time power =>
          (MomentGram.storedCoefficients (workspace phase) channel time power : ℚ)/channelDivisor inputs mode channel) := by
    have result := completed_channel_charge (workspace phase) (exact_moments phase) mode channel bound
      (by simpa only [same_inputs phase] using actual_factors phase)
      (by simpa only [same_inputs phase] using actual_denominator phase)
      (by simpa only [same_inputs phase] using nonzero)
    simpa only [same_inputs phase] using result
  rw [Fin.sum_univ_two, contact 0, contact 1, ResidualPhaseGram.phaseL2_tensor_gram_pair]
  push_cast
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The kinematic scalar slot is constant in space, so its two-phase contact
lands in the existing phase-vector Gram directly. -/
theorem phase_kinematic_charge (inputs : Inputs) (mode : U64) (workspace : Fin 2 → Workspace)
    (same_inputs : ∀ phase, (workspace phase).inputs = inputs)
    (exact_moments : ∀ phase, MomentsExact (workspace phase))
    (actual_factors : ∀ phase, FactorAssembly.FactorsMeaning inputs mode (workspace phase).factors)
    (actual_denominator : ∀ phase, assembly.denominator inputs = ok (.Ok (workspace phase).denominator))
    (nonzero : NonzeroInputs inputs) :
    (((∑ phase, componentNumerator (workspace phase) 2#usize (by decide)/
      (denote (workspace phase).denominator : ℚ)) : ℚ) : ℝ) =
      ((duration inputs*kinematicWeight inputs mode : ℚ) : ℝ)*
        ResidualMoments.gram (ResidualPhaseGram.phaseVectorCoefficients
          (fun phase time => (MomentGram.storedCoefficients (workspace phase) 2#usize time (0 : Fin 1) : ℚ)/
            kinematicDivisor inputs)) := by
  have contact := phase_charge inputs mode workspace same_inputs exact_moments actual_factors
    actual_denominator nonzero 2#usize (by decide)
  have grams : ResidualMoments.gram (ResidualPhaseGram.phaseL2Coefficients
      (fun phase time power => (MomentGram.storedCoefficients (workspace phase) 2#usize time power : ℚ)/
        kinematicDivisor inputs)) =
      ResidualMoments.gram (ResidualPhaseGram.phaseVectorCoefficients
        (fun phase time => (MomentGram.storedCoefficients (workspace phase) 2#usize time (0 : Fin 1) : ℚ)/
          kinematicDivisor inputs)) := by
    rw [ResidualPhaseGram.phaseL2_tensor_gram_pair, ResidualPhaseGram.phaseVector_tensor_gram_pair]
    have constant (phase : Fin 2) :
        (fun time (power : Fin 1) => (MomentGram.storedCoefficients (workspace phase) 2#usize time power : ℚ)/
          kinematicDivisor inputs) =
        (fun time (_ : Fin 1) => (MomentGram.storedCoefficients (workspace phase) 2#usize time (0 : Fin 1) : ℚ)/
          kinematicDivisor inputs) := by
      funext time power
      have same : power = 0 := Subsingleton.elim _ _
      rw [same]
    rw [constant 0, constant 1]
  have normalized :
      (((∑ phase, componentNumerator (workspace phase) 2#usize (by decide)/
        (denote (workspace phase).denominator : ℚ)) : ℚ) : ℝ) =
      ((duration inputs*kinematicWeight inputs mode : ℚ) : ℝ)*
        ResidualMoments.gram (ResidualPhaseGram.phaseL2Coefficients
          (fun phase time power => (MomentGram.storedCoefficients (workspace phase) 2#usize time power : ℚ)/
            kinematicDivisor inputs)) := by
    simp only [channelWeight, channelDivisor, show (2#usize : Usize) ≠ 0#usize by decide,
      show (2#usize : Usize) ≠ 1#usize by decide, ↓reduceIte] at contact
    convert contact using 1
    rfl
  exact normalized.trans (congrArg (fun value : ℝ =>
    ((duration inputs*kinematicWeight inputs mode : ℚ) : ℝ)*value) grams)

end
end Navier.FreeSurfaceResponseResidualSource.ChargeNormalization
