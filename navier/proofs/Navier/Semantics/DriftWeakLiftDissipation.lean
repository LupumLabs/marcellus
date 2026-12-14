import Navier.Semantics.DriftWeakLiftTime

/-! The signed lift regrouped against the two physical viscous squares. -/

namespace Navier.Semantics.DriftWeakLift

open MeasureTheory FreeSurfaceVertical FreeSurfacePrimitive FreeSurfaceCellCertificate
open FreeSurfaceModeFamily FreeSurfaceModeStateSpace FreeSurfaceModeTraction
open DriftKernel DriftLoad

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 16

noncomputable section

/-- The normal/longitudinal square already present in the viscous form. -/
def squareTest (p : Point) (k : Frequency) : V p k →L[ℝ] PhasePair :=
  slopeDerivative p k + (waveNumber k * p.1.depth) ^ 2 • valueTest p k

/-- The effective real kernel, including the contribution from `Q`. -/
def effectiveReal (p : Point) (k : Frequency) (g : L2) : L2 :=
  realHorizontal p k g - (waveNumber k ^ 2 * p.1.depth) •
    Kstar (imagVertical p k g + (2 * nu p) • mulP p.1.depth g)

/-- Both squared-speed entries retain the signed inner factor `α`. -/
def effectiveImag (p : Point) (k : Frequency) (g : L2) : L2 :=
  windWave k • (mulP p.1.depth (squareSpeed p g) +
    (waveNumber k ^ 2 * p.1.depth) • Kstar (mulChi (squareSpeed p g)))

/-- The coefficient four in (L8) includes the two copies created by `Q`. -/
theorem effectiveReal_expanded (p : Point) (k : Frequency) (g : L2) :
    effectiveReal p k g = realHorizontal p k g -
      (nu p * waveNumber k ^ 2 * p.1.depth) •
        Kstar ((4 : ℝ) • mulP p.1.depth g + mulD p.1.depth (speedL2 p g) -
          waveNumber k ^ 2 • mulChi (speedL2 p g)) := by
  simp only [effectiveReal, imagVertical, smul_apply,
    sub_apply, add_apply,
    ContinuousLinearMap.comp_apply, map_add, map_sub, map_smul, map_nsmul]
  module

/-- The full signed identity (L9) in the same viscous dual. -/
theorem weakLift_square_apply (p : Point) (k : Frequency) (g : L2)
    (ξ : PhaseVector) (v : V p k) :
    weakLift p k g ξ v = windWave k * p.1.density / waveNumber k ^ 2 *
      (2 * nu p / p.1.depth *
        inner ℝ (outer (mulP p.1.depth g) (-phaseTurn ξ)) (squareTest p k v) +
      inner ℝ (outer (effectiveReal p k g) (-phaseTurn ξ) +
        outer (effectiveImag p k g) ξ) (slopeTest p k v)) := by
  rw [weakLift_apply]
  simp only [squareTest, add_apply, sub_apply, smul_apply,
    inner_add_right, inner_smul_right, valueTest_eq, inner_sub_left, inner_add_left,
    outer_inner_K, effectiveReal, effectiveImag, map_sub, map_add, map_smul,
    inner_sub_left, inner_add_left, real_inner_smul_left]
  field_simp [p.2.depth.ne', waveNumber_ne_zero k]
  ring

/-- The exact physical modal dissipation, including the transverse sector. -/
def dissipation (p : Point) (k : Frequency) (v : V p k) : ℝ :=
  ∑ i : Fin 2,
    (normalLongitudinalDissipation p k ((strainCoordinates p k).symm (v i) 0) +
      transverseDissipation p k ((strainCoordinates p k).symm (v i) 1))

theorem dissipation_eq_norm_sq (p : Point) (k : Frequency) (v : V p k) :
    dissipation p k v = ‖v‖ ^ 2 := (form_dissipation p k v).symm

theorem dissipation_nonneg (p : Point) (k : Frequency) (v : V p k) :
    0 ≤ dissipation p k v := by
  rw [dissipation_eq_norm_sq]
  exact sq_nonneg _

theorem sqrt_dissipation (p : Point) (k : Frequency) (v : V p k) :
    Real.sqrt (dissipation p k v) = ‖v‖ := by
  rw [dissipation_eq_norm_sq, Real.sqrt_sq (norm_nonneg v)]

/-- The two squares are charged together, leaving the transverse terms unused. -/
theorem square_readers_le_dissipation (p : Point) (k : Frequency) (v : V p k) :
    p.1.viscosity / (waveNumber k ^ 2 * p.1.depth ^ 3) * ‖squareTest p k v‖ ^ 2 +
      (4 * p.1.viscosity / p.1.depth) * ‖slopeTest p k v‖ ^ 2 ≤
        dissipation p k v := by
  have h := p.2.depth
  have μ := p.2.viscosity
  have κ := waveNumber_pos k
  have phase : ∀ i : Fin 2,
      p.1.viscosity / (waveNumber k ^ 2 * p.1.depth ^ 3) *
          ‖squareTest p k v i‖ ^ 2 +
        (4 * p.1.viscosity / p.1.depth) * ‖slopeTest p k v i‖ ^ 2 ≤
      normalLongitudinalDissipation p k ((strainCoordinates p k).symm (v i) 0) +
        transverseDissipation p k ((strainCoordinates p k).symm (v i) 1) := by
    intro i
    have transverse : 0 ≤
        transverseDissipation p k ((strainCoordinates p k).symm (v i) 1) := by
      unfold transverseDissipation
      positivity
    simp only [squareTest, add_apply, smul_apply,
      PiLp.add_apply, PiLp.smul_apply, valueTest_eq, slopeTest_eq, pairMap_apply,
      slopeDerivative_apply, normalLongitudinalDissipation] at *
    linarith
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
    Fin.sum_univ_two, dissipation, Fin.sum_univ_two]
  linarith [phase 0, phase 1]

/-- The exact squared coefficient (E3), with dimensional depth and wavenumber. -/
def betaSq (p : Point) (k : Frequency) (g : L2) : ℝ :=
  4 * windWave k ^ 2 * p.1.viscosity * p.1.depth / waveNumber k ^ 2 *
      ‖mulP p.1.depth g‖ ^ 2 +
    windWave k ^ 2 * p.1.density ^ 2 * p.1.depth /
      (4 * p.1.viscosity * waveNumber k ^ 4) *
      (‖effectiveReal p k g‖ ^ 2 + ‖effectiveImag p k g‖ ^ 2)

def beta (p : Point) (k : Frequency) (g : L2) : ℝ := Real.sqrt (betaSq p k g)

theorem betaSq_nonneg (p : Point) (k : Frequency) (g : L2) : 0 ≤ betaSq p k g := by
  have := p.2.depth
  have := p.2.viscosity
  unfold betaSq
  positivity

theorem beta_nonneg (p : Point) (k : Frequency) (g : L2) : 0 ≤ beta p k g :=
  Real.sqrt_nonneg _

theorem beta_sq (p : Point) (k : Frequency) (g : L2) : beta p k g ^ 2 = betaSq p k g :=
  Real.sq_sqrt (betaSq_nonneg p k g)

private theorem weighted_two_square (a b x y w z : ℝ) (hw : 0 < w) (hz : 0 < z) :
    (a * x + b * y) ^ 2 ≤ (a ^ 2 / w + b ^ 2 / z) * (w * x ^ 2 + z * y ^ 2) := by
  have identity : (a ^ 2 / w + b ^ 2 / z) * (w * x ^ 2 + z * y ^ 2) -
      (a * x + b * y) ^ 2 = (a * z * y - b * w * x) ^ 2 / (w * z) := by
    field_simp
    ring
  have positive := div_nonneg (sq_nonneg (a * z * y - b * w * x)) (mul_pos hw hz).le
  linarith

private theorem betaSq_weighted (p : Point) (k : Frequency) (g : L2) :
    betaSq p k g = (windWave k * p.1.density / waveNumber k ^ 2) ^ 2 *
      ((2 * nu p / p.1.depth * ‖mulP p.1.depth g‖) ^ 2 /
          (p.1.viscosity / (waveNumber k ^ 2 * p.1.depth ^ 3)) +
        (Real.sqrt (‖effectiveReal p k g‖ ^ 2 + ‖effectiveImag p k g‖ ^ 2)) ^ 2 /
          (4 * p.1.viscosity / p.1.depth)) := by
  rw [Real.sq_sqrt (by positivity)]
  unfold betaSq nu
  field_simp [p.2.depth.ne', p.2.viscosity.ne', p.2.density.ne', waveNumber_ne_zero k]
  ring

/-- Full lift control by the physical viscous norm, with the coefficient (E3). -/
theorem weakLift_norm_bound (p : Point) (k : Frequency) (g : L2)
    (ξ : PhaseVector) (v : V p k) :
    |weakLift p k g ξ v| ≤ beta p k g * ‖ξ‖ * ‖v‖ := by
  have h := p.2.depth
  have μ := p.2.viscosity
  have ρ := p.2.density
  have κ := waveNumber_pos k
  let a := 2 * nu p / p.1.depth * ‖mulP p.1.depth g‖
  let b := Real.sqrt (‖effectiveReal p k g‖ ^ 2 + ‖effectiveImag p k g‖ ^ 2)
  let x := ‖squareTest p k v‖
  let y := ‖slopeTest p k v‖
  let w := p.1.viscosity / (waveNumber k ^ 2 * p.1.depth ^ 3)
  let z := 4 * p.1.viscosity / p.1.depth
  let c := windWave k * p.1.density / waveNumber k ^ 2
  have a0 : 0 ≤ a := by dsimp [a, nu]; positivity
  have b0 : 0 ≤ b := Real.sqrt_nonneg _
  have x0 : 0 ≤ x := norm_nonneg _
  have y0 : 0 ≤ y := norm_nonneg _
  have w0 : 0 < w := by dsimp [w]; positivity
  have z0 : 0 < z := by dsimp [z]; positivity
  have m0 : 0 ≤ a ^ 2 / w + b ^ 2 / z := by positivity
  have direct : |weakLift p k g ξ v| ≤ |c| * ‖ξ‖ * (a * x + b * y) := by
    rw [weakLift_square_apply, abs_mul]
    have first := outer_inner_le (mulP p.1.depth g) (-phaseTurn ξ) (squareTest p k v)
    rw [norm_neg, phaseTurn_norm] at first
    have second := turn_cauchy (effectiveReal p k g) (effectiveImag p k g) ξ (slopeTest p k v)
    have coeff : 0 ≤ 2 * nu p / p.1.depth := by unfold nu; positivity
    calc
      _ ≤ |c| * (|2 * nu p / p.1.depth *
          inner ℝ (outer (mulP p.1.depth g) (-phaseTurn ξ)) (squareTest p k v)| +
          |inner ℝ (outer (effectiveReal p k g) (-phaseTurn ξ) +
            outer (effectiveImag p k g) ξ) (slopeTest p k v)|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg c)
      _ ≤ |c| * ((2 * nu p / p.1.depth) *
          (‖mulP p.1.depth g‖ * ‖ξ‖ * ‖squareTest p k v‖) +
          (b * ‖ξ‖ * ‖slopeTest p k v‖)) := by
        rw [abs_mul, abs_of_nonneg coeff]
        gcongr
      _ = _ := by dsimp [a, x, y]; ring
  have directSq := (sq_le_sq₀ (abs_nonneg _) (by positivity :
    0 ≤ |c| * ‖ξ‖ * (a * x + b * y))).2 direct
  simp only [mul_pow, sq_abs] at directSq
  have joint := weighted_two_square a b x y w z w0 z0
  have readers : w * x ^ 2 + z * y ^ 2 ≤ ‖v‖ ^ 2 := by
    simpa only [w, x, z, y, dissipation_eq_norm_sq] using
      square_readers_le_dissipation p k v
  have weighted : (a * x + b * y) ^ 2 ≤ (a ^ 2 / w + b ^ 2 / z) * ‖v‖ ^ 2 :=
    joint.trans (mul_le_mul_of_nonneg_left readers m0)
  have scaled := mul_le_mul_of_nonneg_left weighted
    (show 0 ≤ c ^ 2 * ‖ξ‖ ^ 2 by positivity)
  have betaIdentity : betaSq p k g = c ^ 2 * (a ^ 2 / w + b ^ 2 / z) :=
    betaSq_weighted p k g
  have squared : (weakLift p k g ξ v) ^ 2 ≤ betaSq p k g * ‖ξ‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [betaIdentity]
    nlinarith [directSq, scaled]
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg
    (mul_nonneg (beta_nonneg p k g) (norm_nonneg ξ)) (norm_nonneg v))).1
  simpa only [sq_abs, mul_pow, beta_sq] using squared

/-- The computed coefficient bounds the height-to-viscous-dual operator norm. -/
theorem weakLift_opNorm_le (p : Point) (k : Frequency) (g : L2) :
    ‖weakLift p k g‖ ≤ beta p k g := by
  apply ContinuousLinearMap.opNorm_le_bound _ (beta_nonneg p k g)
  intro ξ
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (beta_nonneg p k g) (norm_nonneg ξ))
  intro v
  simpa only [Real.norm_eq_abs] using weakLift_norm_bound p k g ξ v

/-- The first inequality in (E4), with the exact physical dissipation. -/
theorem weakLift_dissipation_bound (p : Point) (k : Frequency) (g : L2)
    (ξ : PhaseVector) (v : V p k) :
    |weakLift p k g ξ v| ≤ beta p k g * ‖ξ‖ * Real.sqrt (dissipation p k v) := by
  rw [sqrt_dissipation]
  exact weakLift_norm_bound p k g ξ v

/-- One Young inequality spends exactly one positive share on the full lift. -/
theorem weakLift_share_bound (p : Point) (k : Frequency) (g : L2)
    (ξ : PhaseVector) (v : V p k) (δ : ℝ) (positive : 0 < δ) :
    |weakLift p k g ξ v| ≤ δ * dissipation p k v + betaSq p k g / (4 * δ) * ‖ξ‖ ^ 2 := by
  have young : beta p k g * ‖ξ‖ * ‖v‖ ≤
      δ * ‖v‖ ^ 2 + betaSq p k g / (4 * δ) * ‖ξ‖ ^ 2 := by
    have square := sq_nonneg (2 * δ * ‖v‖ - beta p k g * ‖ξ‖)
    have cancel : 4 * δ * (betaSq p k g / (4 * δ) * ‖ξ‖ ^ 2) =
        betaSq p k g * ‖ξ‖ ^ 2 := by field_simp
    nlinarith [beta_sq p k g]
  rw [dissipation_eq_norm_sq]
  exact (weakLift_norm_bound p k g ξ v).trans young

/-- The state energy pays the restoring-height factor in the second part of (E4). -/
theorem weakLift_energy_bound (p : Point) (k : Frequency) (g : L2)
    (x : X p k) (v : V p k) (δ : ℝ) (positive : 0 < δ) :
    |weakLift p k g (physicalHeight p k x) v| ≤ δ * dissipation p k v +
      betaSq p k g / (4 * δ * restoringWeight p k) * ‖x‖ ^ 2 := by
  have restoring := restoringWeight_pos p k
  have height : restoringWeight p k * ‖physicalHeight p k x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [physical_state_norm_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have scaled := mul_le_mul_of_nonneg_left height
    (show 0 ≤ betaSq p k g / (4 * δ * restoringWeight p k) by
      exact div_nonneg (betaSq_nonneg p k g) (by positivity))
  have cancel : betaSq p k g / (4 * δ * restoringWeight p k) *
      (restoringWeight p k * ‖physicalHeight p k x‖ ^ 2) =
        betaSq p k g / (4 * δ) * ‖physicalHeight p k x‖ ^ 2 := by
    field_simp
  rw [cancel] at scaled
  exact (weakLift_share_bound p k g (physicalHeight p k x) v δ positive).trans
    (add_le_add le_rfl scaled)

/-- The effective real kernel uses only fixed bounded linear maps of the slope. -/
theorem effectiveReal_memLp (p : Point) (k : Frequency) {μ : Measure ℝ} {g : ℝ → L2}
    (hg : MemLp g 2 μ) : MemLp (fun t => effectiveReal p k (g t)) 2 μ := by
  have horizontal := (realHorizontal p k).comp_memLp' hg
  have vertical := (imagVertical p k).comp_memLp' hg
  have slope := (mulP p.1.depth).comp_memLp' hg
  exact horizontal.sub
    ((Kstar.comp_memLp' (vertical.add (slope.const_smul (2 * nu p)))).const_smul
      (waveNumber k ^ 2 * p.1.depth))

/-- The same anchored speed bound controls both nonlinear effective entries. -/
theorem effectiveImag_memLp (p : Point) (k : Frequency) {μ : Measure ℝ}
    {g : ℝ → L2} {A : ℝ} (hg : MemLp g 2 μ)
    (boundedSpeed : ∀ᵐ t ∂μ, ‖speedL2 p (g t)‖ ≤ A) :
    MemLp (fun t => effectiveImag p k (g t)) 2 μ := by
  have square := squareSpeed_memLp p hg boundedSpeed
  have horizontal := (mulP p.1.depth).comp_memLp' square
  have vertical := Kstar.comp_memLp' (mulChi.comp_memLp' square)
  exact (horizontal.add (vertical.const_smul (waveNumber k ^ 2 * p.1.depth))).const_smul
    (windWave k)

/-- The exact coefficient (E3) is integrable on the original time measure. -/
theorem betaSq_integrable (p : Point) (k : Frequency) {μ : Measure ℝ}
    {g : ℝ → L2} {A : ℝ} (hg : MemLp g 2 μ)
    (boundedSpeed : ∀ᵐ t ∂μ, ‖speedL2 p (g t)‖ ≤ A) :
    Integrable (fun t => betaSq p k (g t)) μ := by
  have slope := ((mulP p.1.depth).comp_memLp' hg).integrable_norm_pow (by norm_num)
  have realKernel := (effectiveReal_memLp p k hg).integrable_norm_pow (by norm_num)
  have imagKernel := (effectiveImag_memLp p k hg boundedSpeed).integrable_norm_pow
    (by norm_num)
  exact (slope.const_mul _).add ((realKernel.add imagKernel).const_mul _)

/-- The full-dual envelope belongs to `L2` without a surface-cap assumption. -/
theorem beta_memLp (p : Point) (k : Frequency) {μ : Measure ℝ}
    {g : ℝ → L2} {A : ℝ} (hg : MemLp g 2 μ)
    (boundedSpeed : ∀ᵐ t ∂μ, ‖speedL2 p (g t)‖ ≤ A) :
    MemLp (fun t => beta p k (g t)) 2 μ := by
  have integrable := betaSq_integrable p k hg boundedSpeed
  have measurable : AEStronglyMeasurable (fun t => beta p k (g t)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable integrable.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq measurable).2
  simpa only [beta_sq] using integrable

/-- The rate in (E4) is integrable for every fixed share. -/
theorem liftRate_integrable (p : Point) (k : Frequency) (δ : ℝ) {μ : Measure ℝ}
    {g : ℝ → L2} {A : ℝ} (hg : MemLp g 2 μ)
    (boundedSpeed : ∀ᵐ t ∂μ, ‖speedL2 p (g t)‖ ≤ A) :
    Integrable (fun t => betaSq p k (g t) / (4 * δ * restoringWeight p k)) μ :=
  (betaSq_integrable p k hg boundedSpeed).div_const _

end
end Navier.Semantics.DriftWeakLift
