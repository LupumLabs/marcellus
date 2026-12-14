import Navier.FreeSurfaceGeometrySource.AdmissionGraph
import Navier.FreeSurfaceGeometrySource.Calculus
import Navier.FreeSurfaceGeometrySource.Squares
import Navier.FreeSurfaceGeometrySource.WaveBounds

/-! Bounds from the actual rate computation, including native ray direction.
They concern this finite correlated graph, without a unit-ray assumption. -/

open Aeneas Aeneas.Std Result NavierFreeSurfaceGeometrySource

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Navier.FreeSurfaceGeometrySource.Rates

open free_surface.geometry Arithmetic Flow Products
open Navier.FreeSurface.PhaseSource (arrayWord)

noncomputable def modeCurvature (graph : Graph) (words : RayWords) (mode : Fin 3) : ℝ :=
  Meaning.amplitude graph mode*(Calculus.omega graph words mode)^2

noncomputable def modeGradient (graph : Graph) (words : RayWords) (mode : Fin 3) (axis : Fin 2) : ℝ :=
  Meaning.amplitude graph mode * |Calculus.omega graph words mode| * Meaning.wavenumber graph*
    ((arrayWord (Meaning.wave mode) axis).val : ℝ)

structure ModeSound (graph : Graph) (words : RayWords) (mode : Fin 3) (returned : kernel.Rates) : Prop where
  curvature : modeCurvature graph words mode*scale ≤ returned.curvature.val
  gradient : ∀ axis, modeGradient graph words mode axis*scale ≤ (arrayWord returned.gradient axis).val

private theorem scaled_factor {word : I32} {returned : I128}
    (meaning : returned.val = word.val*281474976710656) :
    (returned.val : ℝ)/scale = (word.val : ℝ) := by
  rw [meaning]
  push_cast
  norm_num [scale]

theorem mode_sound {graph : Graph} {ray : Ray} {words : RayWords}
    {mode : Fin 3} {nativeMode : Usize} {returned : kernel.Rates}
    (graphSound : AdmissionGraph.Sound graph) (rayDecoded : Meaning.RayDecoded ray words)
    (waveRead : Array.index_usize free_surface.response.WAVES nativeMode = ok (Meaning.wave mode))
    (amplitudeRead : Array.index_usize graph.amplitudes nativeMode = ok (Arrays.at3 graph.amplitudes mode))
    (called : kernel.mode_rates graph ray nativeMode = ok (.Ok returned)) :
    ModeSound graph words mode returned := by
  obtain ⟨firstFactor, firstFactorCall, firstFactorValue⟩ := Machine.i32_scaled
    (arrayWord (Meaning.wave mode) 0)
  obtain ⟨secondFactor, secondFactorCall, secondFactorValue⟩ := Machine.i32_scaled
    (arrayWord (Meaning.wave mode) 1)
  simp only [kernel.mode_rates, waveRead, bind_tc_ok, Arrays.read0, Arrays.read1, lift,
    scale_call, firstFactorCall, secondFactorCall, fixed.Enclosure.point,
    Arrays.read3_0] at called
  obtain ⟨direction0, direction0Call, tail⟩ := continued called (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Arrays.read3_1] at tail
  obtain ⟨direction1, direction1Call, tail⟩ := continued tail (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨horizontal, horizontalCall, tail⟩ := continued tail (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨omega, omegaCall, tail⟩ := continued tail (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨frequency, frequencyCall, tail⟩ := continued tail (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok, amplitudeRead] at tail
  obtain ⟨amplitudeFrequency, amplitudeFrequencyCall, tail⟩ := continued tail (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨common, commonCall, tail⟩ := continued tail (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨squared, squaredCall, tail⟩ := continued tail (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨curvature, curvatureCall, tail⟩ := continued tail (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨gradient0, gradient0Call, tail⟩ := continued tail (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨gradient1, gradient1Call, tail⟩ := continued tail (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok, Result.ok.injEq, core.result.Result.Ok.injEq] at tail
  cases tail
  have firstMeaning := scaled_factor firstFactorValue
  have secondMeaning := scaled_factor secondFactorValue
  have omegaInside := mul_encloses graphSound.decoded.k0
    (add_encloses
      (mul_encloses (Arithmetic.point_encloses firstFactor).2 (rayDecoded.direction 0) direction0Call)
      (mul_encloses (Arithmetic.point_encloses secondFactor).2 (rayDecoded.direction 1) direction1Call)
      horizontalCall) omegaCall
  rw [firstMeaning, secondMeaning] at omegaInside
  change Contains omega (Calculus.omega graph words mode) at omegaInside
  have frequencyData := Magnitude.magnitude_bounds omegaInside frequencyCall
  have frequencyNonnegative : 0 ≤ (frequency.val : ℝ)/scale :=
    div_nonneg (by exact_mod_cast frequencyData.1) scale_pos.le
  have amplitudeNonnegative : 0 ≤ ((Arrays.at3 graph.amplitudes mode).val : ℝ)/scale :=
    div_nonneg (by exact_mod_cast graphSound.amplitude_nonnegative mode) scale_pos.le
  have frequencyBound : |Calculus.omega graph words mode| ≤ (frequency.val : ℝ)/scale :=
    (le_div_iff₀ scale_pos).mpr frequencyData.2
  have frequencySquared := (sq_le_sq₀ (abs_nonneg _) frequencyNonnegative).mpr frequencyBound
  rw [sq_abs] at frequencySquared
  have curvatureInside := mul_encloses
    (Arithmetic.point_encloses (Arrays.at3 graph.amplitudes mode)).2
    (Squares.square_encloses (Arithmetic.point_encloses frequency).2 squaredCall) curvatureCall
  have commonInside := mul_encloses
    (mul_encloses (Arithmetic.point_encloses (Arrays.at3 graph.amplitudes mode)).2
      (Arithmetic.point_encloses frequency).2 amplitudeFrequencyCall)
    graphSound.decoded.k0 commonCall
  have firstInside := mul_encloses commonInside (Arithmetic.point_encloses firstFactor).2 gradient0Call
  have secondInside := mul_encloses commonInside (Arithmetic.point_encloses secondFactor).2 gradient1Call
  rw [firstMeaning] at firstInside
  rw [secondMeaning] at secondInside
  have amplitudeBound := graphSound.amplitude_bounds mode
  have curvatureBound := mul_le_mul amplitudeBound frequencySquared (sq_nonneg _) amplitudeNonnegative
  have commonBound := mul_le_mul_of_nonneg_right
    (mul_le_mul amplitudeBound frequencyBound (abs_nonneg _) amplitudeNonnegative)
    graphSound.k0_positive.le
  have signs := Arrays.waves_nonnegative mode
  have firstSign : (0 : ℝ) ≤ (arrayWord (Meaning.wave mode) 0).val := by exact_mod_cast signs.1
  have secondSign : (0 : ℝ) ≤ (arrayWord (Meaning.wave mode) 1).val := by exact_mod_cast signs.2
  constructor
  · have upper : ((Arrays.at3 graph.amplitudes mode).val : ℝ)/scale*
          ((frequency.val : ℝ)/scale)^2*scale ≤ curvature.upper.val := by
      simpa only [pow_two] using curvatureInside.2
    exact (mul_le_mul_of_nonneg_right curvatureBound scale_pos.le).trans upper
  · intro axis
    fin_cases axis
    · simpa [modeGradient] using
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right commonBound firstSign) scale_pos.le).trans firstInside.2
    · simpa [modeGradient] using
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right commonBound secondSign) scale_pos.le).trans secondInside.2

noncomputable def totalCurvature (graph : Graph) (words : RayWords) : ℝ :=
  modeCurvature graph words 0+modeCurvature graph words 1+modeCurvature graph words 2

noncomputable def totalGradient (graph : Graph) (words : RayWords) (axis : Fin 2) : ℝ :=
  modeGradient graph words 0 axis+modeGradient graph words 1 axis+modeGradient graph words 2 axis

structure Sound (graph : Graph) (words : RayWords) (returned : kernel.Rates) : Prop where
  curvature : totalCurvature graph words*scale ≤ returned.curvature.val
  gradient : ∀ axis, totalGradient graph words axis*scale ≤ (arrayWord returned.gradient axis).val

theorem rates_sound {graph : Graph} {ray : Ray} {words : RayWords} {returned : kernel.Rates}
    (graphSound : AdmissionGraph.Sound graph) (rayDecoded : Meaning.RayDecoded ray words)
    (called : kernel.rates graph ray = ok (.Ok returned)) : Sound graph words returned := by
  simp only [kernel.rates] at called
  obtain ⟨first, firstCall, tail⟩ := continued called (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at tail
  obtain ⟨next, nextCall, tail⟩ := continued tail (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨last, lastCall, tail⟩ := continued tail (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok] at tail
  obtain ⟨curvature, curvatureCall, tail⟩ := continued tail (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok, Arrays.read0] at tail
  obtain ⟨gradient0, gradient0Call, tail⟩ := continued tail (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok, Arrays.read1] at tail
  obtain ⟨gradient1, gradient1Call, tail⟩ := continued tail (by
    intro failure
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual])
  simp only [bind_tc_ok, Result.ok.injEq, core.result.Result.Ok.injEq] at tail
  cases tail
  have firstData := mode_sound graphSound rayDecoded (Arrays.read3_0 free_surface.response.WAVES)
    (Arrays.read3_0 graph.amplitudes) firstCall
  have nextData := mode_sound graphSound rayDecoded (Arrays.read3_1 free_surface.response.WAVES)
    (Arrays.read3_1 graph.amplitudes) nextCall
  have lastData := mode_sound graphSound rayDecoded (Arrays.read3_2 free_surface.response.WAVES)
    (Arrays.read3_2 graph.amplitudes) lastCall
  have curvatureValue := Sums.add3_value curvatureCall
  have gradient0Value := Sums.add3_value gradient0Call
  have gradient1Value := Sums.add3_value gradient1Call
  have curvatureReal : (curvature.val : ℝ) =
      first.curvature.val+next.curvature.val+last.curvature.val := by exact_mod_cast curvatureValue
  have gradient0Real : (gradient0.val : ℝ) = (arrayWord first.gradient 0).val+
      (arrayWord next.gradient 0).val+(arrayWord last.gradient 0).val := by exact_mod_cast gradient0Value
  have gradient1Real : (gradient1.val : ℝ) = (arrayWord first.gradient 1).val+
      (arrayWord next.gradient 1).val+(arrayWord last.gradient 1).val := by exact_mod_cast gradient1Value
  constructor
  · change totalCurvature graph words*scale ≤ curvature.val
    rw [curvatureReal]
    unfold totalCurvature
    nlinarith [firstData.curvature, nextData.curvature, lastData.curvature]
  · intro axis
    fin_cases axis
    · change totalGradient graph words 0*scale ≤ gradient0.val
      rw [gradient0Real]
      unfold totalGradient
      nlinarith [firstData.gradient 0, nextData.gradient 0, lastData.gradient 0]
    · change totalGradient graph words 1*scale ≤ gradient1.val
      rw [gradient1Real]
      unfold totalGradient
      nlinarith [firstData.gradient 1, nextData.gradient 1, lastData.gradient 1]

theorem mode_curvature_nonnegative (graph : Graph) (words : RayWords) (mode : Fin 3) :
    0 ≤ modeCurvature graph words mode := by
  unfold modeCurvature Meaning.amplitude
  positivity

theorem mode_gradient_nonnegative {graph : Graph} (graphSound : AdmissionGraph.Sound graph)
    (words : RayWords) (mode : Fin 3) (axis : Fin 2) :
    0 ≤ modeGradient graph words mode axis := by
  have signs := Arrays.waves_nonnegative mode
  have sign : (0 : ℝ) ≤ (arrayWord (Meaning.wave mode) axis).val := by
    fin_cases axis
    · exact_mod_cast signs.1
    · exact_mod_cast signs.2
  exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
    graphSound.k0_positive.le) sign

private theorem abs_three (first next last : ℝ) :
    |first+next+last| ≤ |first|+|next|+|last| :=
  (abs_add_le (first+next) last).trans (add_le_add (abs_add_le first next) (le_refl |last|))

theorem curvature_point_bound (graph : Graph) (words : RayWords) (parameter : ℝ) :
    |Calculus.second graph words parameter| ≤ totalCurvature graph words := by
  have modeBound : ∀ mode : Fin 3,
      |Calculus.modeAlong graph words mode parameter*(Calculus.omega graph words mode)^2| ≤
        modeCurvature graph words mode := by
    intro mode
    rw [abs_mul, abs_of_nonneg (sq_nonneg (Calculus.omega graph words mode))]
    exact mul_le_mul_of_nonneg_right (WaveBounds.mode_height_bound graph mode _ _) (sq_nonneg _)
  unfold Calculus.second totalCurvature
  exact (abs_three _ _ _).trans
    (add_le_add (add_le_add (modeBound 0) (modeBound 1)) (modeBound 2))

theorem gradient_point_bound {graph : Graph} (graphSound : AdmissionGraph.Sound graph)
    (words : RayWords) (axis : Fin 2) (parameter : ℝ) :
    |Calculus.gradientChange graph words axis parameter| ≤ totalGradient graph words axis := by
  have modeBound : ∀ mode : Fin 3,
      |Calculus.modeAlong graph words mode parameter*Calculus.omega graph words mode*
          Meaning.wavenumber graph*((arrayWord (Meaning.wave mode) axis).val : ℝ)| ≤
        modeGradient graph words mode axis := by
    intro mode
    have signs := Arrays.waves_nonnegative mode
    have sign : (0 : ℝ) ≤ (arrayWord (Meaning.wave mode) axis).val := by
      fin_cases axis
      · exact_mod_cast signs.1
      · exact_mod_cast signs.2
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg graphSound.k0_positive.le,
      abs_of_nonneg sign]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (WaveBounds.mode_height_bound graph mode _ _) (abs_nonneg _))
        graphSound.k0_positive.le) sign
  unfold Calculus.gradientChange totalGradient
  rw [abs_neg]
  exact (abs_three _ _ _).trans
    (add_le_add (add_le_add (modeBound 0) (modeBound 1)) (modeBound 2))

theorem curvature_nonnegative {graph : Graph} {words : RayWords} {returned : kernel.Rates}
    (sound : Sound graph words returned) : 0 ≤ returned.curvature.val := by
  have total : 0 ≤ totalCurvature graph words :=
    add_nonneg (add_nonneg (mode_curvature_nonnegative graph words 0)
      (mode_curvature_nonnegative graph words 1)) (mode_curvature_nonnegative graph words 2)
  have realNonnegative : (0 : ℝ) ≤ returned.curvature.val :=
    (mul_nonneg total scale_pos.le).trans sound.curvature
  exact_mod_cast realNonnegative

theorem gradient_nonnegative {graph : Graph} {words : RayWords} {returned : kernel.Rates}
    (graphSound : AdmissionGraph.Sound graph) (sound : Sound graph words returned) (axis : Fin 2) :
    0 ≤ (arrayWord returned.gradient axis).val := by
  have total : 0 ≤ totalGradient graph words axis :=
    add_nonneg (add_nonneg (mode_gradient_nonnegative graphSound words 0 axis)
      (mode_gradient_nonnegative graphSound words 1 axis)) (mode_gradient_nonnegative graphSound words 2 axis)
  have realNonnegative : (0 : ℝ) ≤ (arrayWord returned.gradient axis).val :=
    (mul_nonneg total scale_pos.le).trans (sound.gradient axis)
  exact_mod_cast realNonnegative

theorem curvature_encloses {graph : Graph} {words : RayWords} {returned : kernel.Rates}
    (sound : Sound graph words returned) (parameter : ℝ) :
    |Calculus.second graph words parameter| ≤ (returned.curvature.val : ℝ)/scale :=
  (curvature_point_bound graph words parameter).trans ((le_div_iff₀ scale_pos).mpr sound.curvature)

theorem gradient_encloses {graph : Graph} {words : RayWords} {returned : kernel.Rates}
    (graphSound : AdmissionGraph.Sound graph) (sound : Sound graph words returned)
    (axis : Fin 2) (parameter : ℝ) :
    |Calculus.gradientChange graph words axis parameter| ≤
      ((arrayWord returned.gradient axis).val : ℝ)/scale :=
  (gradient_point_bound graphSound words axis parameter).trans
    ((le_div_iff₀ scale_pos).mpr (sound.gradient axis))

#print axioms mode_sound
#print axioms rates_sound
#print axioms curvature_encloses
#print axioms gradient_encloses

end Navier.FreeSurfaceGeometrySource.Rates
