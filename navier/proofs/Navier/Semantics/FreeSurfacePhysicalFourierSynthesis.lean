import Navier.Semantics.FreeSurfacePhysicalFourierBasis
import Navier.Semantics.FreeSurfaceGlobalEvolution

/-! Bounded physical synthesis from the accepted unweighted modal energy state. -/

namespace Navier.Semantics.FreeSurfacePhysicalFourier

open Set Filter MeasureTheory FreeSurfaceCellCertificate FreeSurfaceModeFamily
open FreeSurfaceHorizontalRealization FreeSurfaceModeIndex FreeSurfaceModeStateSpace
open FreeSurfaceGlobalStateSpace
open scoped Topology ENNReal BigOperators RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

theorem gravity_pos (p : Point) : 0 < p.1.gravity := p.2.gravity

theorem tension_pos (p : Point) : 0 < p.1.surfaceTension := p.2.surfaceTension

theorem restoringWeight_ge_kappa (p : Point) (i : Index) :
    FreeSurfacePhysical.kappa p.1 ≤ restoringWeight p (frequency i) := by
  have capillary := le_mul_of_one_le_right (tension_pos p).le
    (show 1 ≤ waveNumber (frequency i) ^ 2 from by
      nlinarith [waveNumber_ge_one (frequency i)])
  unfold restoringWeight FreeSurfacePhysical.kappa
  linarith

/-- The unit floor belongs to the admitted profile, not to arbitrary positive tuples. -/
theorem restoringWeight_ge_one (p : FreeSurfaceHilbert.AdmittedPoint) (i : Index) :
    1 ≤ restoringWeight (FreeSurfaceHilbert.toPositivePoint p) (frequency i) := by
  have floor := (FreeSurfacePhysical.kappa_bounds p.2).1
  have bound := restoringWeight_ge_kappa (FreeSurfaceHilbert.toPositivePoint p) i
  norm_num [FreeSurfacePhysical.lower] at floor
  change FreeSurfacePhysical.kappa p.1 ≤ _ at bound
  linarith

def heightCoefficientBound (p : Point) : ℝ := (Real.sqrt (FreeSurfacePhysical.kappa p.1))⁻¹
def slopeCoefficientBound (p : Point) : ℝ := (Real.sqrt p.1.surfaceTension)⁻¹

theorem kappa_pos (p : Point) : 0 < FreeSurfacePhysical.kappa p.1 := by
  have := p.2.density
  have := p.2.gravity
  have := p.2.surfaceTension
  unfold FreeSurfacePhysical.kappa
  positivity

theorem heightCoefficientBound_pos (p : Point) : 0 < heightCoefficientBound p := by
  unfold heightCoefficientBound
  exact inv_pos.mpr (Real.sqrt_pos.mpr (kappa_pos p))

theorem slopeCoefficientBound_pos (p : Point) : 0 < slopeCoefficientBound p := by
  unfold slopeCoefficientBound
  exact inv_pos.mpr (Real.sqrt_pos.mpr (tension_pos p))

theorem physicalHeight_norm_le (p : Point) (i : Index) (z : X p (frequency i)) :
    ‖physicalHeight p (frequency i) z‖ ≤ heightCoefficientBound p * ‖z‖ := by
  have energy := physical_state_norm_sq p (frequency i) z
  have weight := restoringWeight_ge_kappa p i
  have product := mul_le_mul_of_nonneg_right weight
    (sq_nonneg ‖physicalHeight p (frequency i) z‖)
  have square : (Real.sqrt (FreeSurfacePhysical.kappa p.1) *
      ‖physicalHeight p (frequency i) z‖) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (kappa_pos p).le]
    nlinarith [sq_nonneg ‖velocity p (frequency i) z‖]
  have bound := (sq_le_sq₀ (by positivity) (norm_nonneg z)).mp square
  have divided : ‖physicalHeight p (frequency i) z‖ ≤
      ‖z‖ / Real.sqrt (FreeSurfacePhysical.kappa p.1) :=
    (le_div_iff₀ (Real.sqrt_pos.mpr (kappa_pos p))).mpr
    (by simpa only [mul_comm] using bound)
  simpa only [heightCoefficientBound, div_eq_mul_inv, mul_comm] using divided

theorem gradientCoefficient_norm_le (p : Point) (i : Index) (z : X p (frequency i)) :
    ‖waveNumber (frequency i) • physicalHeight p (frequency i) z‖ ≤ slopeCoefficientBound p * ‖z‖ := by
  have energy := physical_state_norm_sq p (frequency i) z
  have gravitational := mul_nonneg (mul_nonneg p.2.density.le p.2.gravity.le)
    (sq_nonneg ‖physicalHeight p (frequency i) z‖)
  have square : (Real.sqrt p.1.surfaceTension *
      ‖waveNumber (frequency i) • physicalHeight p (frequency i) z‖) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (tension_pos p).le, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    unfold restoringWeight at energy
    nlinarith [sq_nonneg ‖velocity p (frequency i) z‖]
  have bound := (sq_le_sq₀ (by positivity) (norm_nonneg z)).mp square
  have divided : ‖waveNumber (frequency i) • physicalHeight p (frequency i) z‖ ≤
      ‖z‖ / Real.sqrt p.1.surfaceTension :=
    (le_div_iff₀ (Real.sqrt_pos.mpr (tension_pos p))).mpr
    (by simpa only [mul_comm] using bound)
  simpa only [slopeCoefficientBound, div_eq_mul_inv, mul_comm] using divided

private def heightFamily (p : Point) (x : State p) : lp (fun _ : Index => PhaseVector) 2 :=
  ofFamily (fun i => physicalHeight p (frequency i) (x i))
       (Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
         (fun i => (sq_le_sq₀ (norm_nonneg _)
           (mul_nonneg (heightCoefficientBound_pos p).le (norm_nonneg _))).mpr
           (physicalHeight_norm_le p i (x i)))
         (by simpa only [mul_pow] using (lp2_summable x).mul_left (heightCoefficientBound p ^ 2)))

def heightCoefficients (p : Point) : State p →L[ℝ] lp (fun _ : Index => PhaseVector) 2 :=
  ({ toFun := heightFamily p
     map_add' := fun x y => lp.ext (funext (fun i => by
       simp only [heightFamily, ofFamily_apply, lp.coeFn_add, Pi.add_apply, map_add]))
     map_smul' := fun c x => lp.ext (funext (fun i => by
       simp only [heightFamily, ofFamily_apply, lp.coeFn_smul, Pi.smul_apply, map_smul, RingHom.id_apply])) } :
       State p →ₗ[ℝ] lp (fun _ : Index => PhaseVector) 2).mkContinuous (heightCoefficientBound p) (fun x => by
    change ‖heightFamily p x‖ ≤ heightCoefficientBound p * ‖x‖
    have positive := heightCoefficientBound_pos p
    have bound : ‖heightFamily p x‖ ≤
        ‖heightCoefficientBound p • x‖ := by
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro i
      simpa only [heightFamily, ofFamily_apply, lp.coeFn_smul, Pi.smul_apply, norm_smul,
        Real.norm_eq_abs, abs_of_pos positive] using physicalHeight_norm_le p i (x i)
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos positive] using bound)

theorem heightCoefficients_apply (p : Point) (x : State p) (i : Index) :
    heightCoefficients p x i = physicalHeight p (frequency i) (x i) := rfl

private def slopeFamily (p : Point) (x : State p) : lp (fun _ : Index => PhaseVector) 2 :=
  ofFamily (fun i => waveNumber (frequency i) • physicalHeight p (frequency i) (x i))
    (Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun i => (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (slopeCoefficientBound_pos p).le (norm_nonneg _))).mpr
        (gradientCoefficient_norm_le p i (x i)))
      (by simpa only [mul_pow] using (lp2_summable x).mul_left (slopeCoefficientBound p ^ 2)))

def slopeCoefficients (p : Point) : State p →L[ℝ] lp (fun _ : Index => PhaseVector) 2 :=
  ({ toFun := slopeFamily p
     map_add' := fun x y => lp.ext (funext (fun i => by
       simp only [slopeFamily, ofFamily_apply, lp.coeFn_add, Pi.add_apply, map_add, smul_add]))
     map_smul' := fun c x => lp.ext (funext (fun i => by
       simp only [slopeFamily, ofFamily_apply, lp.coeFn_smul, Pi.smul_apply, map_smul, RingHom.id_apply]
       exact smul_comm _ _ _)) } :
       State p →ₗ[ℝ] lp (fun _ : Index => PhaseVector) 2).mkContinuous (slopeCoefficientBound p) (fun x => by
    change ‖slopeFamily p x‖ ≤ slopeCoefficientBound p * ‖x‖
    have bound : ‖slopeFamily p x‖ ≤ ‖slopeCoefficientBound p • x‖ := by
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro i
      simpa only [slopeFamily, ofFamily_apply, lp.coeFn_smul, Pi.smul_apply, norm_smul,
        Real.norm_eq_abs, abs_of_pos (slopeCoefficientBound_pos p)] using
        gradientCoefficient_norm_le p i (x i)
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (slopeCoefficientBound_pos p)] using bound)

theorem slopeCoefficients_apply (p : Point) (x : State p) (i : Index) :
    slopeCoefficients p x i = waveNumber (frequency i) • physicalHeight p (frequency i) (x i) := rfl

/-- These maps consume physical unweighted states. Weighted states require explicit erasure. -/
def heightL2 (p : Point) : State p →L[ℝ] HeightL2 :=
  heightSynthesis.toContinuousLinearMap.comp (heightCoefficients p)

def slopeL2 (p : Point) : State p →L[ℝ] SlopeL2 :=
  slopeSynthesis.toContinuousLinearMap.comp (slopeCoefficients p)

theorem slopeMode_scaled (i : Index) (a : PhaseVector) :
    slopeMode i (waveNumber (frequency i) • a) = gradientL2 i a := by
  change gradientL2 i ((waveNumber (frequency i))⁻¹ • (waveNumber (frequency i) • a)) = _
  rw [smul_smul, inv_mul_cancel₀ (waveNumber_pos (frequency i)).ne', one_smul]

theorem heightL2_hasSum (p : Point) (x : State p) :
    HasSum (fun i => heightMode i (physicalHeight p (frequency i) (x i))) (heightL2 p x) :=
  heightMode_orthogonal.hasSum_linearIsometry (heightCoefficients p x)

theorem slopeL2_hasSum (p : Point) (x : State p) :
    HasSum (fun i => gradientL2 i (physicalHeight p (frequency i) (x i))) (slopeL2 p x) := by
  change HasSum (fun i => gradientL2 i (physicalHeight p (frequency i) (x i)))
    (slopeMode_orthogonal.linearIsometry (slopeCoefficients p x))
  have h := slopeMode_orthogonal.hasSum_linearIsometry (slopeCoefficients p x)
  simpa only [slopeCoefficients_apply, slopeMode_scaled] using h

theorem heightL2_norm_sq (p : Point) (x : State p) :
    ‖heightL2 p x‖ ^ 2 = ∑' i, ‖physicalHeight p (frequency i) (x i)‖ ^ 2 := by
  change ‖heightSynthesis (heightCoefficients p x)‖ ^ 2 = _
  rw [heightSynthesis.norm_map, lp2_norm_sq]
  rfl

theorem slopeL2_norm_sq (p : Point) (x : State p) :
    ‖slopeL2 p x‖ ^ 2 = ∑' i,
      waveNumber (frequency i) ^ 2 * ‖physicalHeight p (frequency i) (x i)‖ ^ 2 := by
  change ‖slopeSynthesis (slopeCoefficients p x)‖ ^ 2 = _
  rw [slopeSynthesis.norm_map, lp2_norm_sq]
  apply tsum_congr
  intro i
  simp only [slopeCoefficients_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem height_squared_summable (p : Point) (x : State p) :
    Summable (fun i => ‖physicalHeight p (frequency i) (x i)‖ ^ 2) :=
  lp2_summable (heightCoefficients p x)

theorem slope_squared_summable (p : Point) (x : State p) :
    Summable (fun i => waveNumber (frequency i) ^ 2 * ‖physicalHeight p (frequency i) (x i)‖ ^ 2) := by
  simpa only [slopeCoefficients_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] using
    lp2_summable (slopeCoefficients p x)

theorem surface_energy (p : Point) (x : State p) :
    p.1.density * p.1.gravity * ‖heightL2 p x‖ ^ 2 +
      p.1.surfaceTension * ‖slopeL2 p x‖ ^ 2 =
        ∑' i, restoringWeight p (frequency i) * ‖physicalHeight p (frequency i) (x i)‖ ^ 2 := by
  rw [heightL2_norm_sq, slopeL2_norm_sq, ← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_add ((height_squared_summable p x).mul_left (p.1.density * p.1.gravity))
      ((slope_squared_summable p x).mul_left p.1.surfaceTension)]
  apply tsum_congr
  intro i
  simp only [restoringWeight]
  ring

theorem surface_energy_le_state (p : Point) (x : State p) :
    p.1.density * p.1.gravity * ‖heightL2 p x‖ ^ 2 +
      p.1.surfaceTension * ‖slopeL2 p x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [surface_energy, FreeSurfaceGlobalStateSpace.state_norm_sq]
  apply Summable.tsum_le_tsum (fun i => by
    have h := physical_state_norm_sq p (frequency i) (x i)
    nlinarith [sq_nonneg ‖velocity p (frequency i) (x i)‖])
    (Summable.of_nonneg_of_le (fun i =>
      mul_nonneg (restoringWeight_pos p (frequency i)).le (sq_nonneg _))
      (fun i => by
        have h := physical_state_norm_sq p (frequency i) (x i)
        nlinarith [sq_nonneg ‖velocity p (frequency i) (x i)‖]) (lp2_summable x)) (lp2_summable x)

theorem slopeL2_energy_bound (p : Point) (x : State p) :
    ‖slopeL2 p x‖ ^ 2 ≤ ‖x‖ ^ 2 / p.1.surfaceTension := by
  apply (le_div_iff₀ (tension_pos p)).mpr
  have gravitational := mul_nonneg
    (mul_nonneg (p.2.density).le (gravity_pos p).le)
    (sq_nonneg ‖heightL2 p x‖)
  have bound := surface_energy_le_state p x
  nlinarith

theorem solution_height_continuous {p : Point} {a b : ℝ}
    {f : FreeSurfaceGlobalTraction.Input p a b} {initial : State p}
    (solution : FreeSurfaceGlobalEvolution.Solution f initial) :
    ContinuousOn (fun t => heightL2 p (solution.trace t)) (Icc a b) :=
  (heightL2 p).continuous.comp_continuousOn solution.continuous

theorem solution_slope_continuous {p : Point} {a b : ℝ}
    {f : FreeSurfaceGlobalTraction.Input p a b} {initial : State p}
    (solution : FreeSurfaceGlobalEvolution.Solution f initial) :
    ContinuousOn (fun t => slopeL2 p (solution.trace t)) (Icc a b) :=
  (slopeL2 p).continuous.comp_continuousOn solution.continuous

end
end Navier.Semantics.FreeSurfacePhysicalFourier
