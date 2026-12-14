import Navier.FreeSurfaceResponseCurl.NonlinearWetStage.Convection
import Navier.FreeSurfaceResponse.CatalogueObservation.Mean

/-! Energy bounds for the physical weak Cartesian advection form on the frozen wet column. -/

namespace Navier.FreeSurfaceResponseCurl.NonlinearWetStage

open Navier.FreeSurfaceResponse Navier.Semantics FreeSurfaceHorizontalRealization
open GraphKinetic (columnMean columnIntegral columnIntegral_continuous depth_continuous)
open Transport (SlabScalar SlabVelocity SmoothVelocity packed gradient_smooth)
open Stretching (cartesianGradient)
open ReciprocalGraph (Coordinates Metric)
open Set
open scoped BigOperators ContDiff RealInnerProductSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000

noncomputable section

/-- The Cartesian speed and the Frobenius size of the Cartesian gradient. -/
def velocityLength (u : SlabVelocity) : SlabScalar :=
  fun z x => Real.sqrt (∑ i, u z x i ^ 2)

def gradientLength (u : SlabVelocity) : SlabScalar :=
  fun z x => Real.sqrt (∑ i, ∑ j, cartesianGradient u z x i j ^ 2)

private theorem continuous_velocityLength {u : SlabVelocity} (smooth : SmoothVelocity u) :
    Continuous (packed (velocityLength u)) :=
  (continuous_finsetSum _ fun i _ => (smooth i).continuous.pow 2).sqrt

private theorem continuous_gradientLength {u : SlabVelocity} (smooth : SmoothVelocity u) :
    Continuous (packed (gradientLength u)) :=
  (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (gradient_smooth smooth i j).continuous.pow 2).sqrt

/-- Density-weighted physical depth integral per unit projected area. -/
private def wetMoment (p : Parameters) (eta : Horizontal → ℝ) (f : SlabScalar) : ℝ :=
  columnMean p eta (fun z x => p.physical.1.density * f z x)

/-- The wet L² norm, with the density and period normalization of the mass form. -/
def wetL2 (p : Parameters) (eta : Horizontal → ℝ) (f : SlabScalar) : ℝ :=
  Real.sqrt (wetMoment p eta (fun z x => f z x ^ 2))

private theorem wetMoment_add (p : Parameters) {eta : Horizontal → ℝ} (heta : Continuous eta)
    {f g : SlabScalar} (hf : Continuous (packed f)) (hg : Continuous (packed g)) :
    wetMoment p eta (fun z x => f z x + g z x) = wetMoment p eta f + wetMoment p eta g := by
  simp_rw [wetMoment, mul_add]
  exact GraphKinetic.columnMean_add p heta (hf.const_mul _) (hg.const_mul _)

private theorem wetMoment_const_mul (p : Parameters) (eta : Horizontal → ℝ) (c : ℝ)
    (f : SlabScalar) : wetMoment p eta (fun z x => c * f z x) = c * wetMoment p eta f := by
  change normalizedMean p (fun x => ∫ z in -p.physical.1.depth..eta x,
      p.physical.1.density * (c * f z x)) =
    c * normalizedMean p (fun x => ∫ z in -p.physical.1.depth..eta x,
      p.physical.1.density * f z x)
  simp_rw [mul_left_comm p.physical.1.density c, intervalIntegral.integral_const_mul]
  exact GraphKinetic.normalizedMean_const_mul p c _

private theorem wetMoment_nonneg (p : Parameters) {eta : Horizontal → ℝ} {f : SlabScalar}
    (wet : ∀ x, -p.physical.1.depth ≤ eta x)
    (nonnegative : ∀ z x, z ∈ Icc (-p.physical.1.depth) (eta x) → 0 ≤ f z x) :
    0 ≤ wetMoment p eta f :=
  GraphKinetic.normalizedMean_nonneg p fun x =>
    intervalIntegral.integral_nonneg (wet x) fun z hz =>
      mul_nonneg p.physical.2.density.le (nonnegative z x hz)

private theorem wetMoment_mono (p : Parameters) {eta : Horizontal → ℝ} (heta : Continuous eta)
    (wet : ∀ x, -p.physical.1.depth ≤ eta x)
    {f g : SlabScalar} (hf : Continuous (packed f)) (hg : Continuous (packed g))
    (size : ∀ z x, z ∈ Icc (-p.physical.1.depth) (eta x) → f z x ≤ g z x) :
    wetMoment p eta f ≤ wetMoment p eta g := by
  let ρ := p.physical.1.density
  have hfρ : Continuous (packed fun z x => ρ * f z x) := hf.const_mul ρ
  have hgρ : Continuous (packed fun z x => ρ * g z x) := hg.const_mul ρ
  have compare (x : Horizontal) :
      columnIntegral p eta (fun z y => ρ * f z y) x ≤
        columnIntegral p eta (fun z y => ρ * g z y) x :=
    intervalIntegral.integral_mono_on (wet x)
      ((depth_continuous hfρ x).intervalIntegrable _ _)
      ((depth_continuous hgρ x).intervalIntegrable _ _)
      (fun z hz => mul_le_mul_of_nonneg_left (size z x hz) p.physical.2.density.le)
  exact CatalogueObservation.mean_mono
    ((columnIntegral_continuous p heta hfρ).comp (continuous_id.const_smul _))
    ((columnIntegral_continuous p heta hgρ).comp (continuous_id.const_smul _))
    (fun x => compare (p.fundamental⁻¹ • x))

private theorem wetL2_sq (p : Parameters) {eta : Horizontal → ℝ} (f : SlabScalar)
    (wet : ∀ x, -p.physical.1.depth ≤ eta x) :
    wetL2 p eta f ^ 2 = wetMoment p eta (fun z x => f z x ^ 2) :=
  Real.sq_sqrt (wetMoment_nonneg p wet fun _ _ _ => sq_nonneg _)

private theorem wetMoment_quadratic (p : Parameters) {eta : Horizontal → ℝ} (heta : Continuous eta)
    {f g : SlabScalar} (hf : Continuous (packed f)) (hg : Continuous (packed g)) (t : ℝ) :
    wetMoment p eta (fun z x => (t * f z x + g z x) ^ 2) =
      wetMoment p eta (fun z x => f z x ^ 2) * (t * t) +
        (2 * wetMoment p eta (fun z x => f z x * g z x)) * t +
          wetMoment p eta (fun z x => g z x ^ 2) := by
  have expansion : (fun z x => (t * f z x + g z x) ^ 2) =
      fun z x => (t ^ 2 * f z x ^ 2 + (2 * t) * (f z x * g z x)) + g z x ^ 2 := by
    funext z x
    ring
  have h₁ : Continuous (packed fun z x => t ^ 2 * f z x ^ 2) := (hf.pow 2).const_mul _
  have h₂ : Continuous (packed fun z x => (2 * t) * (f z x * g z x)) := (hf.mul hg).const_mul _
  have h₁₂ : Continuous (packed fun z x => t ^ 2 * f z x ^ 2 + (2 * t) * (f z x * g z x)) :=
    h₁.add h₂
  have h₃ : Continuous (packed fun z x => g z x ^ 2) := hg.pow 2
  rw [expansion, wetMoment_add p heta h₁₂ h₃, wetMoment_add p heta h₁ h₂,
    wetMoment_const_mul, wetMoment_const_mul]
  ring

/-- Cauchy–Schwarz for the density-weighted integral over the variable wet depth. -/
private theorem wet_cauchy_schwarz (p : Parameters) {eta : Horizontal → ℝ} (heta : Continuous eta)
    (wet : ∀ x, -p.physical.1.depth ≤ eta x)
    {f g : SlabScalar} (hf : Continuous (packed f)) (hg : Continuous (packed g)) :
    |wetMoment p eta (fun z x => f z x * g z x)| ≤ wetL2 p eta f * wetL2 p eta g := by
  let a := wetMoment p eta (fun z x => f z x ^ 2)
  let b := wetMoment p eta (fun z x => g z x ^ 2)
  let c := wetMoment p eta (fun z x => f z x * g z x)
  have quadratic (t : ℝ) : 0 ≤ a * (t * t) + (2 * c) * t + b := by
    rw [← wetMoment_quadratic p heta hf hg t]
    exact wetMoment_nonneg p wet fun _ _ _ => sq_nonneg _
  have disc := discrim_le_zero quadratic
  unfold discrim at disc
  have cs : c ^ 2 ≤ a * b := by nlinarith
  apply abs_le_of_sq_le_sq
  · rw [mul_pow, wetL2_sq p f wet, wetL2_sq p g wet]
    exact cs
  · exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private theorem wetL2_mul_le (p : Parameters) {eta : Horizontal → ℝ} (heta : Continuous eta)
    (wet : ∀ x, -p.physical.1.depth ≤ eta x)
    {f g : SlabScalar} (hf : Continuous (packed f)) (hg : Continuous (packed g)) {C : ℝ}
    (nonnegative : 0 ≤ C)
    (size : ∀ z x, z ∈ Icc (-p.physical.1.depth) (eta x) → |f z x| ≤ C) :
    wetL2 p eta (fun z x => f z x * g z x) ≤ C * wetL2 p eta g := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg nonnegative (Real.sqrt_nonneg _))).mp
  change wetL2 p eta (fun z x => f z x * g z x) ^ 2 ≤ (C * wetL2 p eta g) ^ 2
  rw [wetL2_sq _ _ wet, mul_pow, wetL2_sq _ _ wet, ← wetMoment_const_mul]
  have hfg : Continuous (packed fun z x => (f z x * g z x) ^ 2) := (hf.mul hg).pow 2
  have hCg : Continuous (packed fun z x => C ^ 2 * g z x ^ 2) := (hg.pow 2).const_mul _
  apply wetMoment_mono p heta wet hfg hCg
  intro z x hz
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← sq_abs (f z x)]
  exact (sq_le_sq₀ (abs_nonneg _) nonnegative).mpr (size z x hz)

private theorem vector_abs_inner_le (u v : Fin 3 → ℝ) :
    |∑ i, u i * v i| ≤ Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ i, v i ^ 2) := by
  apply abs_le_of_sq_le_sq
  · rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  · exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private theorem cartesian_pointwise (t a : Fin 3 → ℝ) (G : Fin 3 → Fin 3 → ℝ) :
    |∑ i, t i * (∑ j, a j * G i j)| ≤
      Real.sqrt (∑ i, t i ^ 2) *
        (Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, ∑ j, G i j ^ 2)) := by
  apply (vector_abs_inner_le t (fun i => ∑ j, a j * G i j)).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (G i)

private theorem wetMoment_abs_le (p : Parameters) {eta : Horizontal → ℝ} (heta : Continuous eta)
    (wet : ∀ x, -p.physical.1.depth ≤ eta x)
    {f g : SlabScalar} (hf : Continuous (packed f)) (hg : Continuous (packed g))
    (size : ∀ z x, z ∈ Icc (-p.physical.1.depth) (eta x) → |f z x| ≤ g z x) :
    |wetMoment p eta f| ≤ wetMoment p eta g := by
  have hn : Continuous (packed fun z x => (-1 : ℝ) * f z x) := hf.const_mul _
  have neg : wetMoment p eta (fun z x => (-1 : ℝ) * f z x) ≤ wetMoment p eta g :=
    wetMoment_mono p heta wet hn hg fun z x hz => by
      rw [neg_one_mul]
      exact (neg_le_abs _).trans (size z x hz)
  rw [wetMoment_const_mul, neg_one_mul] at neg
  exact abs_le.mpr ⟨by linarith, wetMoment_mono p heta wet hf hg
    fun z x hz => (le_abs_self _).trans (size z x hz)⟩

section TrialSpace

variable {ν H : Type} [Fintype ν] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
local notation "V" => Coordinates ν

private theorem physical_pair_bound (p : Parameters) {eta : Horizontal → ℝ} (heta : Continuous eta)
    (wet : ∀ x, -p.physical.1.depth ≤ eta x)
    (basis : ν → SlabVelocity) (smooth : ∀ n, SmoothVelocity (basis n)) (test a b : V) :
    |inner ℝ test (weakBilinear (wetTensor p eta basis) a b)| ≤
      wetL2 p eta (velocityLength (WetVolume.velocity basis test)) *
        wetL2 p eta (fun z x => velocityLength (WetVolume.velocity basis a) z x *
          gradientLength (WetVolume.velocity basis b) z x) := by
  let t := WetVolume.velocity basis test
  let u := WetVolume.velocity basis a
  let v := WetVolume.velocity basis b
  let field : SlabScalar := fun z x =>
    ∑ i, t z x i * (∑ j, u z x j * cartesianGradient v z x i j)
  let speed := velocityLength t
  let product : SlabScalar := fun z x => velocityLength u z x * gradientLength v z x
  have ct : SmoothVelocity t := WetVolume.velocity_smooth basis smooth test
  have cu : SmoothVelocity u := WetVolume.velocity_smooth basis smooth a
  have cv : SmoothVelocity v := WetVolume.velocity_smooth basis smooth b
  have cf : Continuous (packed field) := continuous_finsetSum _ fun i _ =>
    (ct i).continuous.mul (continuous_finsetSum _ fun j _ =>
      (cu j).continuous.mul (gradient_smooth cv i j).continuous)
  have cs : Continuous (packed speed) := continuous_velocityLength ct
  have cp : Continuous (packed product) := (continuous_velocityLength cu).mul (continuous_gradientLength cv)
  have csp : Continuous (packed fun z x => speed z x * product z x) := cs.mul cp
  rw [weakBilinear_pair p heta basis smooth]
  change |wetMoment p eta field| ≤ wetL2 p eta speed * wetL2 p eta product
  have pointwise (z : ℝ) (x : Horizontal) :
      |field z x| ≤ speed z x * product z x :=
    cartesian_pointwise (t z x) (u z x) (cartesianGradient v z x)
  exact (wetMoment_abs_le p heta wet cf csp fun z x _ => pointwise z x).trans
    ((le_abs_self _).trans (wet_cauchy_schwarz p heta wet cs cp))

private theorem kinetic_norm (s : Metric V H) (p : Parameters) (eta : Horizontal → ℝ)
    (basis : ν → SlabVelocity)
    (mass : ∀ a, ‖s.velocity a‖ ^ 2 =
      WetVolume.massPair p eta (WetVolume.velocity basis a) (WetVolume.velocity basis a))
    (a : V) : wetL2 p eta (velocityLength (WetVolume.velocity basis a)) = ‖s.velocity a‖ := by
  let u := WetVolume.velocity basis a
  have integrand (z : ℝ) (x : Horizontal) :
      (velocityLength u z x) ^ 2 = ∑ i, u z x i * u z x i := by
    unfold velocityLength
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [pow_two]
  change Real.sqrt (columnMean p eta (fun z x => p.physical.1.density * (velocityLength u z x) ^ 2)) = _
  simp_rw [integrand]
  change Real.sqrt (WetVolume.massPair p eta u u) = ‖s.velocity a‖
  rw [← mass a, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

private theorem norm_bound_of_tests {f : V} {C : ℝ} (nonneg : 0 ≤ C)
    (tests : ∀ t : V, |inner ℝ t f| ≤ ‖t‖ * C) : ‖f‖ ≤ C := by
  by_cases hf : ‖f‖ = 0
  · rwa [hf]
  have square := tests f
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), pow_two] at square
  exact (mul_le_mul_iff_right₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf))).mp square

private theorem energy_product_bound (s : Metric V H) (p : Parameters) {eta : Horizontal → ℝ}
    (heta : Continuous eta) (wet : ∀ x, -p.physical.1.depth ≤ eta x)
    (basis : ν → SlabVelocity) (smooth : ∀ n, SmoothVelocity (basis n))
    (mass : ∀ a, ‖s.velocity a‖ ^ 2 =
      WetVolume.massPair p eta (WetVolume.velocity basis a) (WetVolume.velocity basis a)) (a b : V) :
    ‖energyBilinear s (weakBilinear (wetTensor p eta basis)) (s.velocity a) (s.velocity b)‖ ≤
      wetL2 p eta (fun z x => velocityLength (WetVolume.velocity basis a) z x *
        gradientLength (WetVolume.velocity basis b) z x) := by
  refine norm_bound_of_tests (C := wetL2 p eta (fun z x => velocityLength (WetVolume.velocity basis a) z x *
    gradientLength (WetVolume.velocity basis b) z x)) (Real.sqrt_nonneg _) ?_
  intro test
  have tested := physical_pair_bound p heta wet basis smooth (s.velocity.symm test) a b
  rw [kinetic_norm s p eta basis mass, ContinuousLinearEquiv.apply_symm_apply] at tested
  simpa [Metric.dual, ContinuousLinearMap.adjoint_inner_right] using tested

/-- The four physical bounds used by the native certificate. Their scales
are the amplitude, wet gradient norm, and the two pointwise center caps. -/
structure CartesianCaps (s : Metric V H) (p : Parameters) (eta : Horizontal → ℝ)
    (basis : ν → SlabVelocity) (center : Fin 2 → V) (Θ Γ : ℝ) (S G : Fin 2 → ℝ) : Prop where
  evaluation_nonneg : 0 ≤ Θ
  gradient_nonneg : 0 ≤ Γ
  center_speed_nonneg : ∀ j, 0 ≤ S j
  center_gradient_nonneg : ∀ j, 0 ≤ G j
  evaluation : ∀ a z x, z ∈ Icc (-p.physical.1.depth) (eta x) →
    velocityLength (WetVolume.velocity basis a) z x ≤ Θ * ‖s.velocity a‖
  gradient : ∀ a, wetL2 p eta (gradientLength (WetVolume.velocity basis a)) ≤ Γ * ‖s.velocity a‖
  center_speed : ∀ j z x, z ∈ Icc (-p.physical.1.depth) (eta x) →
    velocityLength (WetVolume.velocity basis (center j)) z x ≤ S j
  center_gradient : ∀ j z x, z ∈ Icc (-p.physical.1.depth) (eta x) →
    gradientLength (WetVolume.velocity basis (center j)) z x ≤ G j

/-- A physical velocity evaluation cap and wet gradient cap yield the
bilinear bound. The two center bounds yield the norm of the linearization. -/
theorem energy_caps (s : Metric V H) (p : Parameters) {eta : Horizontal → ℝ} (heta : Continuous eta)
    (wet : ∀ x, -p.physical.1.depth ≤ eta x)
    (basis : ν → SlabVelocity) (smooth : ∀ n, SmoothVelocity (basis n))
    (mass : ∀ a, ‖s.velocity a‖ ^ 2 =
      WetVolume.massPair p eta (WetVolume.velocity basis a) (WetVolume.velocity basis a))
    (center : Fin 2 → V) {Θ Γ : ℝ} {S G : Fin 2 → ℝ}
    (caps : CartesianCaps s p eta basis center Θ Γ S G) :
    let Q := energyBilinear s (weakBilinear (wetTensor p eta basis))
    0 ≤ Θ * Γ ∧ (∀ u v, ‖Q u v‖ ≤ Θ * Γ * ‖u‖ * ‖v‖) ∧
      ∀ j v, ‖jacobian Q (s.velocity (center j)) v‖ ≤ (S j * Γ + G j) * ‖v‖ := by
  let Q := energyBilinear s (weakBilinear (wetTensor p eta basis))
  have speed (a : V) := continuous_velocityLength (WetVolume.velocity_smooth basis smooth a)
  have grad (b : V) := continuous_gradientLength (WetVolume.velocity_smooth basis smooth b)
  have advecting (a b : V) {C : ℝ} (nonneg : 0 ≤ C)
      (upper : ∀ z x, z ∈ Icc (-p.physical.1.depth) (eta x) →
        velocityLength (WetVolume.velocity basis a) z x ≤ C) :
      ‖Q (s.velocity a) (s.velocity b)‖ ≤ C * (Γ * ‖s.velocity b‖) := by
    apply (energy_product_bound s p heta wet basis smooth mass a b).trans
    refine (wetL2_mul_le p heta wet (speed a) (grad b) nonneg ?_).trans
      (mul_le_mul_of_nonneg_left (caps.gradient b) nonneg)
    intro z x hz
    rw [abs_of_nonneg (show 0 ≤ velocityLength (WetVolume.velocity basis a) z x from Real.sqrt_nonneg _)]
    exact upper z x hz
  have differentiated (a b : V) {C : ℝ} (nonneg : 0 ≤ C)
      (upper : ∀ z x, z ∈ Icc (-p.physical.1.depth) (eta x) →
        gradientLength (WetVolume.velocity basis b) z x ≤ C) :
      ‖Q (s.velocity a) (s.velocity b)‖ ≤ C * ‖s.velocity a‖ := by
    apply (energy_product_bound s p heta wet basis smooth mass a b).trans
    simp_rw [mul_comm (velocityLength _ _ _) (gradientLength _ _ _)]
    rw [← kinetic_norm s p eta basis mass a]
    apply wetL2_mul_le p heta wet (grad b) (speed a) nonneg
    intro z x hz
    rw [abs_of_nonneg (show 0 ≤ gradientLength (WetVolume.velocity basis b) z x from Real.sqrt_nonneg _)]
    exact upper z x hz
  refine ⟨mul_nonneg caps.evaluation_nonneg caps.gradient_nonneg, ?_, ?_⟩
  · intro u v
    have h := advecting (s.velocity.symm u) (s.velocity.symm v)
      (mul_nonneg caps.evaluation_nonneg (norm_nonneg _)) (caps.evaluation (s.velocity.symm u))
    simp only [ContinuousLinearEquiv.apply_symm_apply] at h
    change ‖Q u v‖ ≤ _
    exact h.trans_eq (by ring)
  · intro j v
    let b := s.velocity.symm v
    have front := advecting (center j) b (caps.center_speed_nonneg j) (caps.center_speed j)
    have back := differentiated b (center j) (caps.center_gradient_nonneg j) (caps.center_gradient j)
    have vb : s.velocity b = v := s.velocity.apply_symm_apply v
    rw [vb] at front back
    change ‖jacobian Q (s.velocity (center j)) v‖ ≤ _
    rw [jacobian, LinearMap.add_apply, LinearMap.flip_apply]
    exact (norm_add_le _ _).trans ((add_le_add front back).trans_eq (by ring))

end TrialSpace
end
end Navier.FreeSurfaceResponseCurl.NonlinearWetStage

/-- info: 'Navier.FreeSurfaceResponseCurl.NonlinearWetStage.energy_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurfaceResponseCurl.NonlinearWetStage.energy_caps
