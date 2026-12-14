import Navier.Semantics.DriftRisingRampPort

/-! The normalized physical drift coefficients of the original rising ramp.
The jet and lift use the same cut as the step profile and the speed of the
ramp is squared before it enters the imaginary horizontal and real vertical lift. -/

namespace Navier.Semantics.DriftRisingRamp

open Set Filter MeasureTheory
open FreeSurfaceModeFamily (Point Frequency waveNumber)
open FreeSurfaceVertical (L2 unitMeasure continuous_memLp)
open FreeSurfaceHilbertTimeRegularization (timeMeasure)
open DriftPort (SpeedOf kinematic)
open DriftLoad (DriftCoefficients windWave jet lift surface)
open DriftStepProfile (cut cutSlope cutCurve cutThird continuous_memLp_top)
open scoped ENNReal

set_option autoImplicit false

noncomputable section

/-- The second physical depth derivative at the ramp's normalized point. -/
def normalizedCurvature (p : Point) (a t s : ℝ) : ℝ :=
  a * unitSpeed p t (p.1.depth * (1 - s)) / kinematic p

/-- The curvature is the upward derivative of the upward shear. -/
theorem hasDerivAt_normalizedShear (p : Point) (a : ℝ) {t s : ℝ} (time : 0 < t)
    (inside : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (normalizedShear p a t) (p.1.depth * normalizedCurvature p a t s) s := by
  have depth : p.1.depth * (1 - s) ∈ Ioo 0 p.1.depth :=
    ⟨mul_pos p.2.depth (sub_pos.mpr inside.2),
      mul_lt_of_lt_one_right p.2.depth (sub_lt_self 1 inside.1)⟩
  have coordinate : HasDerivAt (fun z : ℝ => p.1.depth * (1 - z)) (-p.1.depth) s := by
    simpa only [Pi.sub_apply, zero_sub, mul_neg, mul_one] using
      (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).const_mul p.1.depth)
  have derived := ((hasDerivAt_negShear_depth p a time depth).neg.comp s coordinate)
  change HasDerivAt (fun z : ℝ => -(-shear p a t (p.1.depth * (1 - z))))
    (-(normalizedCurvature p a t s) * -p.1.depth) s at derived
  change HasDerivAt (fun z : ℝ => shear p a t (p.1.depth * (1 - z))) _ s
  simpa only [neg_neg, neg_mul_neg, mul_comm] using derived

private theorem continuous_normalizedCurvature (p : Point) (a t : ℝ) :
    Continuous (normalizedCurvature p a t) := by
  have coordinate (s : ℝ) : 1 - p.1.depth * (1 - s) / p.1.depth = s := by
    field_simp [p.2.depth.ne']
    ring
  have equality : normalizedCurvature p a t =
      fun s => a * DriftStepProfile.stepSpeed p (kinematic p)⁻¹ t s / kinematic p := by
    funext s
    change a * DriftStepProfile.stepSpeed p (kinematic p)⁻¹ t
      (1 - p.1.depth * (1 - s) / p.1.depth) / kinematic p = _
    rw [coordinate s]
  rw [equality]
  exact ((DriftStepProfile.continuous_stepSpeed p (kinematic p)⁻¹ t).const_mul a).div_const _

/-- The horizontal jet `J_x` of the rising profile. -/
def jetX (p : Point) (a t s : ℝ) : ℝ :=
  (cut s - 1) * normalizedShear p a t s + normalizedSpeed p a t s * cutSlope p.1.depth s

/-- The jet's speed times the cutoff. -/
def carry (p : Point) (a t s : ℝ) : ℝ :=
  normalizedSpeed p a t s * cut s

/-- The real horizontal lift, where `Q` is the squared physical wavenumber. -/
def liftXReal (p : Point) (a t Q s : ℝ) : ℝ :=
  kinematic p * (-2 * normalizedCurvature p a t s * cutSlope p.1.depth s -
      3 * normalizedShear p a t s * cutCurve p.1.depth s -
      normalizedSpeed p a t s * cutThird p.1.depth) +
    Q * (kinematic p * (normalizedShear p a t s * cut s +
      normalizedSpeed p a t s * cutSlope p.1.depth s))

/-- The imaginary horizontal lift, where `α` is the physical along-wind wavenumber. -/
def liftXImag (p : Point) (a t α s : ℝ) : ℝ :=
  α * (normalizedSpeed p a t s ^ 2 * cutSlope p.1.depth s)

/-- The real reduced vertical lift. -/
def liftZReal (p : Point) (a t α s : ℝ) : ℝ :=
  α * (normalizedSpeed p a t s ^ 2 * cut s)

/-- The imaginary reduced vertical lift. -/
def liftZImag (p : Point) (a t Q s : ℝ) : ℝ :=
  kinematic p * (2 * normalizedShear p a t s * cutSlope p.1.depth s +
      normalizedSpeed p a t s * cutCurve p.1.depth s) -
    kinematic p * Q * carry p a t s

private theorem normalizedSpeed_memLp_top (p : Point) (a : ℝ) {t : ℝ} (time : 0 < t) :
    MemLp (normalizedSpeed p a t) ∞ unitMeasure := by
  have continuousSpeed : ContinuousOn (normalizedSpeed p a t) (Icc 0 1) := by
    simpa only [uIcc_of_le zero_le_one] using (normalized_speedOf p a time).continuous.continuousOn
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn continuousSpeed
  have inside : ∀ᵐ s ∂unitMeasure, s ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  exact memLp_top_of_bound (continuousSpeed.aestronglyMeasurable measurableSet_Icc) C (inside.mono bound)

private theorem cut_profiles_memLp (p : Point) (a Q α : ℝ) {t : ℝ} (time : 0 < t) :
    MemLp (jetX p a t) 2 unitMeasure ∧ MemLp (carry p a t) 2 unitMeasure ∧
    MemLp (liftXReal p a t Q) 2 unitMeasure ∧ MemLp (liftXImag p a t α) 2 unitMeasure ∧
    MemLp (liftZReal p a t α) 2 unitMeasure ∧ MemLp (liftZImag p a t Q) 2 unitMeasure := by
  let U := normalizedSpeed p a t
  let g := normalizedShear p a t
  let H := normalizedCurvature p a t
  let slope := cutSlope p.1.depth
  let curve := cutCurve p.1.depth
  have uTop : MemLp U ∞ unitMeasure := normalizedSpeed_memLp_top p a time
  have u : MemLp U 2 unitMeasure := uTop.mono_exponent le_top
  have gMem : MemLp g 2 unitMeasure :=
    (Lp.memLp (normalizedShearL2 p a t)).ae_eq (normalizedShearL2_ae p a time)
  have hMem : MemLp H 2 unitMeasure := continuous_memLp (continuous_normalizedCurvature p a t)
  have chiContinuous : Continuous cut := by unfold cut; fun_prop
  have chi : MemLp cut ∞ unitMeasure := continuous_memLp_top chiContinuous
  have chiSub : MemLp (fun s => cut s - 1) ∞ unitMeasure :=
    continuous_memLp_top (chiContinuous.sub continuous_const)
  have slopeMem : MemLp slope ∞ unitMeasure := by
    apply continuous_memLp_top
    unfold slope cutSlope
    fun_prop
  have curveMem : MemLp curve ∞ unitMeasure := by
    apply continuous_memLp_top
    unfold curve cutCurve
    fun_prop
  have uChi : MemLp (carry p a t) 2 unitMeasure := chi.mul' u
  have uSlope : MemLp (fun s => U s * slope s) 2 unitMeasure := slopeMem.mul' u
  have uSquare : MemLp (fun s => U s ^ 2) 2 unitMeasure := by
    simpa only [pow_two] using
      (uTop.mul' u : MemLp (fun s => U s * U s) 2 unitMeasure)
  have curvatureSlope : MemLp (fun s => -2 * H s * slope s) 2 unitMeasure :=
    slopeMem.mul' (hMem.const_mul (-2))
  have shearCurve : MemLp (fun s => 3 * g s * curve s) 2 unitMeasure :=
    curveMem.mul' (gMem.const_mul 3)
  have shearChi : MemLp (fun s => g s * cut s) 2 unitMeasure := chi.mul' gMem
  have shearSlope : MemLp (fun s => 2 * g s * slope s) 2 unitMeasure :=
    slopeMem.mul' (gMem.const_mul 2)
  refine ⟨?_, uChi, ?_, ?_, ?_, ?_⟩
  · exact (gMem.mul' chiSub).add uSlope
  · exact (((curvatureSlope.sub shearCurve).sub (u.mul_const (cutThird p.1.depth))).const_mul
      (kinematic p)).add (((shearChi.add uSlope).const_mul (kinematic p)).const_mul Q)
  · exact ((slopeMem.mul' uSquare : MemLp (fun s => U s ^ 2 * slope s) 2 unitMeasure)).const_mul α
  · exact ((chi.mul' uSquare : MemLp (fun s => U s ^ 2 * cut s) 2 unitMeasure)).const_mul α
  · have uCurve : MemLp (fun s => U s * curve s) 2 unitMeasure := curveMem.mul' u
    exact ((shearSlope.add uCurve).const_mul (kinematic p)).sub (uChi.const_mul (kinematic p * Q))

private def positiveCoefficients (p : Point) (k0 : ℝ) (k : Frequency) (a : ℝ) {t : ℝ}
    (time : 0 < t) : DriftCoefficients :=
  let α := k0 * windWave k
  let Q := (k0 * waveNumber k) ^ 2
  let entries := cut_profiles_memLp p a Q α time
  ((normalizedSpeed_memLp_top p a time).toLp (normalizedSpeed p a t),
    normalizedShearL2 p a t, (entries.1.toLp (jetX p a t), entries.2.1.toLp (carry p a t)),
    ((entries.2.2.1.toLp (liftXReal p a t Q), entries.2.2.2.1.toLp (liftXImag p a t α)),
      (entries.2.2.2.2.1.toLp (liftZReal p a t α), entries.2.2.2.2.2.toLp (liftZImag p a t Q))),
    normalizedSpeed p a t 1)

/-- The physical coefficient tuple at the original mode and physical time, extended by rest
at nonpositive time. The eventual model rescaling acts on this tuple afterward. -/
def profileCoefficients (p : Point) (k0 : ℝ) (k : Frequency) (a t : ℝ) : DriftCoefficients :=
  if time : 0 < t then positiveCoefficients p k0 k a time else 0

variable (p : Point) (k0 : ℝ) (k : Frequency) (a : ℝ) {t : ℝ}

theorem speed_profile (time : 0 < t) :
    (DriftLoad.speed (profileCoefficients p k0 k a t) : ℝ → ℝ) =ᵐ[unitMeasure]
      normalizedSpeed p a t := by
  rw [profileCoefficients, dif_pos time]
  exact MemLp.coeFn_toLp (normalizedSpeed_memLp_top p a time)

theorem shear_coefficients :
    DriftLoad.shear (profileCoefficients p k0 k a t) = normalizedShearL2 p a t := by
  by_cases time : 0 < t
  · rw [profileCoefficients, dif_pos time]
    rfl
  · rw [profileCoefficients, dif_neg time, normalizedShearL2, dif_neg time, map_zero]

theorem shear_profile (time : 0 < t) :
    (DriftLoad.shear (profileCoefficients p k0 k a t) : ℝ → ℝ) =ᵐ[unitMeasure]
      normalizedShear p a t := by
  rw [shear_coefficients]
  exact normalizedShearL2_ae p a time

theorem jet_profile (time : 0 < t) :
    ((jet (profileCoefficients p k0 k a t)).1 : ℝ → ℝ) =ᵐ[unitMeasure] jetX p a t ∧
    ((jet (profileCoefficients p k0 k a t)).2 : ℝ → ℝ) =ᵐ[unitMeasure] carry p a t := by
  rw [profileCoefficients, dif_pos time]
  let entries := cut_profiles_memLp p a ((k0 * waveNumber k) ^ 2) (k0 * windWave k) time
  exact ⟨MemLp.coeFn_toLp entries.1, MemLp.coeFn_toLp entries.2.1⟩

theorem lift_profile (time : 0 < t) :
    let α := k0 * windWave k
    let Q := (k0 * waveNumber k) ^ 2
    ((lift (profileCoefficients p k0 k a t)).1.1 : ℝ → ℝ) =ᵐ[unitMeasure] liftXReal p a t Q ∧
    ((lift (profileCoefficients p k0 k a t)).1.2 : ℝ → ℝ) =ᵐ[unitMeasure] liftXImag p a t α ∧
    ((lift (profileCoefficients p k0 k a t)).2.1 : ℝ → ℝ) =ᵐ[unitMeasure] liftZReal p a t α ∧
    ((lift (profileCoefficients p k0 k a t)).2.2 : ℝ → ℝ) =ᵐ[unitMeasure] liftZImag p a t Q := by
  rw [profileCoefficients, dif_pos time]
  let entries := cut_profiles_memLp p a ((k0 * waveNumber k) ^ 2) (k0 * windWave k) time
  exact ⟨MemLp.coeFn_toLp entries.2.2.1, MemLp.coeFn_toLp entries.2.2.2.1,
    MemLp.coeFn_toLp entries.2.2.2.2.1, MemLp.coeFn_toLp entries.2.2.2.2.2⟩

theorem surface_profile (time : 0 < t) :
    surface (profileCoefficients p k0 k a t) = speed p a t 0 := by
  rw [profileCoefficients, dif_pos time]
  change speed p a t (p.1.depth * (1 - 1)) = _
  rw [sub_self, mul_zero]

/-- The physical tuple supplies the exact ramp's speed invariant on occupied cells. -/
theorem ae_speedOf_profileCoefficients {first last : ℝ} (start : 0 ≤ first) :
    ∀ᵐ t ∂timeMeasure first last,
      SpeedOf p (DriftLoad.shear (profileCoefficients p k0 k a t)) (normalizedSpeed p a t) :=
  (ae_normalized_speedOf p a start).mono fun _ body => by
    rw [shear_coefficients]
    exact body

end
end Navier.Semantics.DriftRisingRamp

/-- info: 'Navier.Semantics.DriftRisingRamp.hasDerivAt_normalizedShear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.hasDerivAt_normalizedShear

/-- info: 'Navier.Semantics.DriftRisingRamp.speed_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.speed_profile

/-- info: 'Navier.Semantics.DriftRisingRamp.shear_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.shear_profile

/-- info: 'Navier.Semantics.DriftRisingRamp.jet_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.jet_profile

/-- info: 'Navier.Semantics.DriftRisingRamp.lift_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.lift_profile

/-- info: 'Navier.Semantics.DriftRisingRamp.surface_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.surface_profile

/-- info: 'Navier.Semantics.DriftRisingRamp.ae_speedOf_profileCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRisingRamp.ae_speedOf_profileCoefficients
