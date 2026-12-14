import Navier.Semantics.DriftAffineKernelIdentity
import Navier.Semantics.DriftAffineSpectralIntegrals
import Navier.Semantics.DriftAffineRisingProfile
import Navier.Semantics.DriftRisingMomentEndpoint

/-! Affine norm bound for the unit-flux impulse of the physical slab. -/

namespace Navier.Semantics.DriftAffineKernelBound

open Set MeasureTheory
open DriftAffineYoungKernel DriftAffineSpectralCertificate DriftAffineSpectralIntegrals
open DriftAffineImpulseMixture FreeSurfaceModeFamily DriftPort

set_option autoImplicit false

theorem unit_impulse_le_affine {s : ℝ} (age : 0 < s) :
    Real.sqrt (moment s) ≤ (intercept : ℝ) + (slope : ℝ) * survival s := by
  by_cases young : s ≤ 1 / 20
  · simpa only [intercept, DriftAffineSpectralCertificate.slope, Rat.cast_div, Rat.cast_pow,
      Rat.cast_ofNat] using sqrt_moment_le_affine_young age young
  · let w := Real.exp (-(Real.pi ^ 2 * s / 4))
    have nonneg : 0 ≤ w := (Real.exp_pos _).le
    have upper : w ≤ 9 / 10 := DriftAffineSpectralTail.age_parameter_le (le_of_lt (lt_of_not_ge young))
    apply affine_of_spectral_column nonneg upper
    intro x hx
    rw [DriftAffineKernelIdentity.impulse_eq_tsum_cos age hx, mul_assoc]
    congr 1
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have factored := factor_mode s n
    change Real.exp (-(eigenvalue n ^ 2 * s)) = w * (w ^ 8) ^ triangular n at factored
    rw [show -(eigenvalue n ^ 2 * s) = -eigenvalue n ^ 2 * s by ring] at factored
    rw [show Real.exp (-(((n : ℝ) + 1 / 2) * Real.pi) ^ 2 * s) = _ from factored]
    unfold column eigenvalue
    ring

private theorem physical_impulse_eq (p : Point) {r y : ℝ} (age : 0 < r)
    (inside : y ∈ Icc 0 p.1.depth) :
    DriftRisingRamp.impulseColumn p r y =
      physicalColumn p.1.depth (impulse (kinematic p * r / p.1.depth ^ 2)) y := by
  have divided : y / p.1.depth ∈ Icc 0 1 :=
    ⟨div_nonneg inside.1 p.2.depth.le, (div_le_one p.2.depth).2 inside.2⟩
  have native : 1 - y / p.1.depth ∈ Icc 0 1 := ⟨by linarith [divided.2], by linarith [divided.1]⟩
  have scaled := hasDerivAt_normalized_unit_step p age divided
  have step := (DriftStepProfile.hasDerivAt_stepSpeed_time p (kinematic p)⁻¹ age native).const_mul p.1.depth
  have identity := step.unique (by simpa only [one_div] using scaled)
  change kinematic p * DriftStepProfile.stepCurve p (kinematic p)⁻¹ r
    (1 - y / p.1.depth) = _
  unfold physicalColumn
  rw [← identity]
  field_simp [p.2.depth.ne']

/-- The bound holds for the impulse columns in the existing rising-ramp representation. -/
theorem physical_impulse_le_affine (p : Point) {r : ℝ} (age : 0 < r) :
    Real.sqrt (DriftShearBound.profileMoment p.1.depth (DriftRisingRamp.impulseColumn p r)) ≤
      (intercept : ℝ) + (slope : ℝ) * ∫ y in 0..p.1.depth, DriftRisingRamp.impulseColumn p r y := by
  let h := p.1.depth
  let s := kinematic p * r / h ^ 2
  have s₀ : 0 < s := div_pos (mul_pos (div_pos p.2.viscosity p.2.density) age) (sq_pos_of_pos p.2.depth)
  have mass : (∫ y in 0..h, DriftRisingRamp.impulseColumn p r y) = survival s := by
    unfold survival
    rw [← physicalColumn_surviving p.2.depth]
    exact intervalIntegral.integral_congr fun y hy => physical_impulse_eq p age
      (by simpa only [h, uIcc_of_le p.2.depth.le] using hy)
  have norm : DriftShearBound.profileMoment h (DriftRisingRamp.impulseColumn p r) = moment s := by
    rw [← show DriftShearBound.profileMoment 1 (impulse s) = moment s from rfl,
      ← physicalColumn_moment p.2.depth]
    apply intervalIntegral.integral_congr
    intro y hy
    dsimp only
    rw [physical_impulse_eq p age (by simpa only [h, uIcc_of_le p.2.depth.le] using hy)]
  rw [mass, norm]
  exact unit_impulse_le_affine s₀

/-- The original from-rest ramp satisfies the affine physical moment bound at every age. -/
theorem ramp_moment_le_affine (p : Point) {a t : ℝ} (rise : 0 ≤ a) (time : 0 ≤ t) :
    DriftShearBound.profileMoment p.1.depth (DriftRisingRamp.speed p a t) ≤
      ((intercept : ℝ) * DriftRisingRamp.impulse a t +
        (slope : ℝ) * (∫ y in 0..p.1.depth, DriftRisingRamp.speed p a t y)) ^ 2 :=
  DriftRisingRamp.profileMoment_le_affine_of_impulseColumns p rise time
    (fun _ hr => physical_impulse_le_affine p hr.1)

/-- A supplied surviving-mass cap at the right endpoint covers the entire rising cell. -/
theorem ramp_moment_le_on_cell (p : Point) {a start stop Ihi Mb : ℝ}
    (rise : 0 ≤ a) (start_nonneg : 0 ≤ start) (ordered : start ≤ stop)
    (mass : (∫ y in 0..p.1.depth, DriftRisingRamp.speed p a stop y) ≤ Ihi)
    (budget : ((intercept : ℝ) * DriftRisingRamp.impulse a stop + (slope : ℝ) * Ihi) ^ 2 ≤ Mb) :
    ∀ t ∈ Icc start stop, DriftShearBound.profileMoment p.1.depth (DriftRisingRamp.speed p a t) ≤ Mb := by
  have nonneg : 0 ≤ ∫ y in 0..p.1.depth, DriftRisingRamp.speed p a stop y :=
    intervalIntegral.integral_nonneg p.2.depth.le
      (fun y hy => DriftRisingRamp.speed_nonneg p rise (start_nonneg.trans ordered) hy)
  have impulse_nonneg : 0 ≤ DriftRisingRamp.impulse a stop := by
    unfold DriftRisingRamp.impulse
    positivity
  have linear := mul_le_mul_of_nonneg_left mass slope_pos.le
  have sq := pow_le_pow_left₀
    (add_nonneg (mul_nonneg intercept_pos.le impulse_nonneg)
      (mul_nonneg slope_pos.le nonneg)) (add_le_add_right linear _) 2
  exact DriftRisingRamp.profileMoment_le_on_cell_of_endpoint p rise start_nonneg
    ((ramp_moment_le_affine p rise (start_nonneg.trans ordered)).trans (sq.trans budget))

/-- A physical affine comparison using the original rising-window operands. -/
theorem nativeMoment_le_of_ramp_words (p : Point) {T last Ihi Mb : ℝ}
    (duration : 0 < T) (stress : 0 ≤ last)
    (surviving : last * p.1.depth ^ 2 ≤ p.1.viscosity * Ihi)
    (budget : ((intercept : ℝ) * (last * T / (2 * p.1.density)) + (slope : ℝ) * Ihi) ^ 2 ≤ Mb) :
    let a := last / (T * p.1.density)
    ∀ t ∈ Icc 0 T, DriftShearNative.nativeMoment p.1.depth
      (fun s => DriftRisingRamp.speed p a t (p.1.depth * (1 - s))) ≤ Mb := by
  dsimp only
  let a := last / (T * p.1.density)
  have rise : 0 ≤ a := div_nonneg stress (mul_nonneg duration.le p.2.density.le)
  have q : DriftRisingRamp.impulse a T = last * T / (2 * p.1.density) := by
    unfold DriftRisingRamp.impulse a
    field_simp [duration.ne', p.2.density.ne']
  have same : a * T * p.1.depth ^ 2 / kinematic p = last * p.1.depth ^ 2 / p.1.viscosity := by
    unfold a kinematic
    field_simp [duration.ne', p.2.density.ne', p.2.viscosity.ne']
  have endpoint := DriftRisingRamp.cumulative_bed_le p rise duration.le
  rw [DriftRisingRamp.cumulative_bed_eq_integral p a duration.le, same] at endpoint
  have mass : (∫ y in 0..p.1.depth, DriftRisingRamp.speed p a T y) ≤ Ihi :=
    endpoint.trans ((div_le_iff₀ p.2.viscosity).2 (by simpa only [mul_comm Ihi] using surviving))
  rw [← q] at budget
  intro t ht
  rw [DriftShearNative.nativeMoment_eq]
  have depth (y : ℝ) : p.1.depth * (1 - (1 - y / p.1.depth)) = y := by
    rw [sub_sub_cancel, mul_div_cancel₀ _ p.2.depth.ne']
  simp only [depth]
  exact ramp_moment_le_on_cell p rise le_rfl duration.le mass budget t ht

/-- Unit-medium affine moment regression with the existing surviving-mass threshold. -/
theorem unit_ramp_moment (p : Point) (depth : p.1.depth = 1) (density : p.1.density = 1)
    (viscosity : p.1.viscosity = 1) :
    ∀ t ∈ Icc (0 : ℝ) (71 / 32), DriftShearNative.nativeMoment p.1.depth
      (fun x => DriftRisingRamp.speed p (1 / ((71 / 32) * p.1.density)) t (p.1.depth * (1 - x))) ≤
      23 / 64 := by
  have survives : 1 * p.1.depth ^ 2 ≤ p.1.viscosity * (1 : ℝ) := by norm_num [depth, viscosity]
  refine nativeMoment_le_of_ramp_words p (by norm_num) (by norm_num) survives ?_
  norm_num [intercept, DriftAffineSpectralCertificate.slope, density]

end Navier.Semantics.DriftAffineKernelBound

/-- info: 'Navier.Semantics.DriftAffineKernelBound.physical_impulse_le_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAffineKernelBound.physical_impulse_le_affine

/-- info: 'Navier.Semantics.DriftAffineKernelBound.ramp_moment_le_on_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAffineKernelBound.ramp_moment_le_on_cell

/-- info: 'Navier.Semantics.DriftAffineKernelBound.nativeMoment_le_of_ramp_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAffineKernelBound.nativeMoment_le_of_ramp_words

/-- info: 'Navier.Semantics.DriftAffineKernelBound.unit_ramp_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftAffineKernelBound.unit_ramp_moment
