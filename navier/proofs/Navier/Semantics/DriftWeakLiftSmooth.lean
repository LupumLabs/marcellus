import Navier.Semantics.DriftWeakLift

/-! Signed agreement with the strong four-kernel load. Curvature is required
only for this comparison, never for constructing `weakLift`. -/

namespace Navier.Semantics.DriftWeakLift

open Set Filter MeasureTheory FreeSurfaceVertical FreeSurfacePrimitive
open FreeSurfaceModeFamily FreeSurfaceModeTraction FreeSurfaceCellCertificate
open DriftKernel DriftLoad
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

noncomputable section

/-- Extra regularity of the actual input slope for comparison with the strong
formula: `H=g_s/h`. The representative must denote that same `L2` slope. -/
structure SmoothSlope (p : Point) (g : L2) where
  representative : ℝ → ℝ
  curvature : L2
  ac : AbsolutelyContinuousOnInterval representative 0 1
  same : representative =ᵐ[unitMeasure] g
  derivative : ∀ᵐ s ∂unitMeasure,
    HasDerivAt representative (p.1.depth * curvature s) s

/-- The test used for the moved derivative, in one real phase. -/
def weightedTest (h : ℝ) (f : L2) (s : ℝ) : ℝ := chiZ h s * primitive f s

theorem weightedTest_ac (h : ℝ) (f : L2) :
    AbsolutelyContinuousOnInterval (weightedTest h f) 0 1 := by
  have polynomial : ContDiff ℝ 1 (chiZ h) := by unfold chiZ; fun_prop
  exact polynomial.contDiffOn.absolutelyContinuousOnInterval.mul (primitive_ac f)

/-- The bed value is zero because the slope test is anchored. -/
theorem weightedTest_bed (h : ℝ) (f : L2) : weightedTest h f 0 = 0 := by
  simp only [weightedTest, primitive_zero, mul_zero]

/-- The surface value is zero because the cubic derivative vanishes. -/
theorem weightedTest_surface (h : ℝ) (f : L2) : weightedTest h f 1 = 0 := by
  simp only [weightedTest, chiZ_surface, zero_mul]

theorem weightedTest_derivative (h : ℝ) (f : L2) :
    ∀ᵐ s ∂unitMeasure, HasDerivAt (weightedTest h f)
      (h * chiZZ h s * primitive f s + chiZ h s * f s) s := by
  filter_upwards [primitive_derivative f, zeroExtend_ae f] with s hd he
  exact ((hasDerivAt_chiZ h s).mul hd).congr_deriv (by rw [he])

/-- A concrete representative of `H¹₀(0,1)`: an absolutely continuous value,
its `L2` weak derivative, and the two zero traces. -/
structure ZeroTraceH1 where
  value : ℝ → ℝ
  derivative : L2
  ac : AbsolutelyContinuousOnInterval value 0 1
  memLp : MemLp value 2 unitMeasure
  hasDeriv : ∀ᵐ s ∂unitMeasure, HasDerivAt value (derivative s) s
  bed : value 0 = 0
  surface : value 1 = 0

/-- The cubic-weighted slope test belongs to `H¹₀` for every viscous test
coordinate, before any extra regularity or endpoint value of the drift. -/
def weightedTestH1 (h : ℝ) (f : L2) : ZeroTraceH1 where
  value := weightedTest h f
  derivative := h • mulD h (K f) + mulP h f
  ac := weightedTest_ac h f
  memLp := (Lp.memLp (mulP h (K f))).ae_eq (by
    filter_upwards [mulP_coe h (K f), K_coe f] with s hp hk
    rw [hp, hk]
    rfl)
  hasDeriv := by
    filter_upwards [weightedTest_derivative h f,
      Lp.coeFn_add (h • mulD h (K f)) (mulP h f), Lp.coeFn_smul h (mulD h (K f)),
      mulD_coe h (K f), mulP_coe h f, K_coe f] with s hd ha hm hD hP hK
    apply hd.congr_deriv
    rw [ha, Pi.add_apply, hm, Pi.smul_apply, smul_eq_mul, hD, hP, hK]
    ring
  bed := weightedTest_bed h f
  surface := weightedTest_surface h f

/-- Exact endpoint annihilation, independent of the representative's endpoint
values, the phase orientation, and the sign of the along-wind wavenumber. -/
theorem smooth_endpoint_annihilation (p : Point) (k : Frequency) (G : ℝ → ℝ)
    (ξ : PhaseVector) (f : Fin 2 → L2) :
    -(2 * windWave k * p.1.viscosity) / (waveNumber k ^ 2 * p.1.depth) *
      ((G 1 * ((-phaseTurn ξ) 0 * weightedTest p.1.depth (f 0) 1 +
        (-phaseTurn ξ) 1 * weightedTest p.1.depth (f 1) 1)) -
      (G 0 * ((-phaseTurn ξ) 0 * weightedTest p.1.depth (f 0) 0 +
        (-phaseTurn ξ) 1 * weightedTest p.1.depth (f 1) 0))) = 0 := by
  simp only [weightedTest_bed, weightedTest_surface, mul_zero, zero_add, sub_self]

private theorem inner_eq_integral (f g : L2) :
    inner ℝ f g = ∫ s, f s * g s ∂unitMeasure := by
  rw [L2.inner_def]
  congr 1
  funext s
  change g s * f s = f s * g s
  ring

/-- The actual integration-by-parts identity. Its premise is the derivative of
the slope representative, not agreement of the resulting functionals. -/
theorem smooth_moved_derivative (p : Point) {g : L2} (smooth : SmoothSlope p g) (f : L2) :
    inner ℝ (mulP p.1.depth smooth.curvature) (K f) =
      -(1 / p.1.depth) * inner ℝ (mulP p.1.depth g) f -
        inner ℝ (mulD p.1.depth g) (K f) := by
  have parts := integrate_by_parts smooth.ac (weightedTest_ac p.1.depth f)
    smooth.derivative (weightedTest_derivative p.1.depth f)
  rw [weightedTest_surface, weightedTest_bed, mul_zero, mul_zero, sub_self, zero_sub] at parts
  have iD := integrable_product (Lp.memLp (mulD p.1.depth g)) (Lp.memLp (K f))
  have iP := integrable_product (Lp.memLp (mulP p.1.depth g)) (Lp.memLp f)
  have left : (∫ s, smooth.representative s *
      (p.1.depth * chiZZ p.1.depth s * primitive f s + chiZ p.1.depth s * f s)
        ∂unitMeasure) = p.1.depth * inner ℝ (mulD p.1.depth g) (K f) +
          inner ℝ (mulP p.1.depth g) f := by
    rw [inner_eq_integral, inner_eq_integral]
    calc
      _ = ∫ s, (p.1.depth * (mulD p.1.depth g s * K f s) +
          mulP p.1.depth g s * f s) ∂unitMeasure := by
        apply integral_congr_ae
        filter_upwards [smooth.same, mulD_coe p.1.depth g, mulP_coe p.1.depth g, K_coe f]
          with s hg hd hp hk
        rw [hg, hd, hp, hk]
        ring
      _ = _ := by rw [integral_add (iD.const_mul _) iP, integral_const_mul]
  have right : (∫ s, (p.1.depth * smooth.curvature s) * weightedTest p.1.depth f s
      ∂unitMeasure) = p.1.depth * inner ℝ (mulP p.1.depth smooth.curvature) (K f) := by
    rw [inner_eq_integral, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [mulP_coe p.1.depth smooth.curvature, K_coe f] with s hp hk
    rw [weightedTest, hp, hk]
    ring
  rw [left, right] at parts
  apply (mul_left_cancel₀ p.2.depth.ne')
  field_simp [p.2.depth.ne']
  linarith

/-- The exact smooth horizontal entry, with the original curvature factor two
and shear factor three. -/
def strongHorizontal (p : Point) (k : Frequency) (g H : L2) : L2 :=
  nu p • ((-2 : ℝ) • mulP p.1.depth H - (3 : ℝ) • mulD p.1.depth g -
    chiZZZ p.1.depth • speedL2 p g + waveNumber k ^ 2 • mulChi g +
    waveNumber k ^ 2 • mulP p.1.depth (speedL2 p g))

/-- The strong four-kernel tuple, reconstructed from the same speed and slope.
The horizontal imaginary and vertical real entries are both present. -/
def strongKernels (p : Point) (k : Frequency) (g H : L2) : (L2 × L2) × (L2 × L2) :=
  ((strongHorizontal p k g H, windWave k • mulP p.1.depth (squareSpeed p g)),
    (windWave k • mulChi (squareSpeed p g), imagVertical p k g))

private theorem add_coe {a b : L2} {f j : ℝ → ℝ}
    (ha : a =ᵐ[unitMeasure] f) (hb : b =ᵐ[unitMeasure] j) :
    a + b =ᵐ[unitMeasure] fun s => f s + j s :=
  (Lp.coeFn_add a b).trans (ha.add hb)

private theorem sub_coe {a b : L2} {f j : ℝ → ℝ}
    (ha : a =ᵐ[unitMeasure] f) (hb : b =ᵐ[unitMeasure] j) :
    a - b =ᵐ[unitMeasure] fun s => f s - j s :=
  (Lp.coeFn_sub a b).trans (ha.sub hb)

private theorem smul_coe (c : ℝ) {a : L2} {f : ℝ → ℝ}
    (ha : a =ᵐ[unitMeasure] f) : c • a =ᵐ[unitMeasure] fun s => c * f s :=
  (Lp.coeFn_smul c a).trans (ha.const_smul c)

/-- The generated strong horizontal kernel is the actual smooth formula. -/
theorem strongHorizontal_coe (p : Point) (k : Frequency) (g H : L2) :
    strongHorizontal p k g H =ᵐ[unitMeasure] fun s => nu p *
      (-2 * H s * chiZ p.1.depth s - 3 * g s * chiZZ p.1.depth s -
        speed p g s * chiZZZ p.1.depth + waveNumber k ^ 2 * g s * chi s +
        waveNumber k ^ 2 * speed p g s * chiZ p.1.depth s) := by
  have last : mulP p.1.depth (speedL2 p g) =ᵐ[unitMeasure]
      fun s => chiZ p.1.depth s * speed p g s := by
    filter_upwards [mulP_coe p.1.depth (speedL2 p g), speedL2_coe p g] with s hp hu
    rw [hp, hu]
  have formula := smul_coe (nu p)
    (add_coe (add_coe (sub_coe (sub_coe
      (smul_coe (-2) (mulP_coe p.1.depth H)) (smul_coe 3 (mulD_coe p.1.depth g)))
        (smul_coe (chiZZZ p.1.depth) (speedL2_coe p g)))
          (smul_coe (waveNumber k ^ 2) (mulChi_coe g)))
            (smul_coe (waveNumber k ^ 2) last))
  exact formula.mono fun s hs => hs.trans (by ring)

/-- Both ordinary squared-speed entries denote the same anchored speed squared,
and retain the signed inner `α`. -/
theorem strongKernels_nonlinear_coe (p : Point) (k : Frequency) (g H : L2) :
    ((strongKernels p k g H).1.2 =ᵐ[unitMeasure]
      fun s => windWave k * speed p g s ^ 2 * chiZ p.1.depth s) ∧
    ((strongKernels p k g H).2.1 =ᵐ[unitMeasure]
      fun s => windWave k * speed p g s ^ 2 * chi s) := by
  constructor
  · have product : mulP p.1.depth (squareSpeed p g) =ᵐ[unitMeasure]
        fun s => chiZ p.1.depth s * speed p g s ^ 2 := by
      filter_upwards [mulP_coe p.1.depth (squareSpeed p g), squareSpeed_coe p g] with s hp hs
      rw [hp, hs]
    exact (smul_coe (windWave k) product).mono fun s hs => hs.trans (by ring)
  · have product : mulChi (squareSpeed p g) =ᵐ[unitMeasure]
        fun s => chi s * speed p g s ^ 2 := by
      filter_upwards [mulChi_coe (squareSpeed p g), squareSpeed_coe p g] with s hp hs
      rw [hp, hs]
    exact (smul_coe (windWave k) product).mono fun s hs => hs.trans (by ring)

theorem strongHorizontal_decomposition (p : Point) (k : Frequency) (g H : L2) :
    strongHorizontal p k g H = realHorizontal p k g -
      (2 * nu p) • mulP p.1.depth H - (2 * nu p) • mulD p.1.depth g := by
  simp only [strongHorizontal, realHorizontal, smul_apply, add_apply, sub_apply,
    neg_apply, ContinuousLinearMap.comp_apply]
  module

theorem smooth_horizontal_pairing (p : Point) (k : Frequency) {g : L2}
    (smooth : SmoothSlope p g) (ξ : PhaseVector) (v : V p k) :
    inner ℝ (outer (strongHorizontal p k g smooth.curvature) (-phaseTurn ξ)) (slopeTest p k v) =
      2 * nu p / p.1.depth *
        inner ℝ (outer (mulP p.1.depth g) (-phaseTurn ξ)) (slopeDerivative p k v) +
      inner ℝ (outer (realHorizontal p k g) (-phaseTurn ξ)) (slopeTest p k v) := by
  rw [strongHorizontal_decomposition, outer_inner, outer_inner, outer_inner, slopeTest_eq]
  simp only [pairMap_apply, inner_sub_left, real_inner_smul_left]
  rw [smooth_moved_derivative p smooth, smooth_moved_derivative p smooth]
  ring

/-- Full signed smooth agreement against the actual inclusion `V→H`.
Only the real horizontal entry changes during integration by parts. -/
theorem weakLift_eq_cVolume (p : Point) (k : Frequency) {g : L2}
    (smooth : SmoothSlope p g) (ξ : PhaseVector) (v : V p k) :
    weakLift p k g ξ v =
      cVolume p k (strongKernels p k g smooth.curvature) ξ (inclusion p k v) := by
  rw [weakLift_apply, cVolume_apply]
  change _ = windWave k * (p.1.density / waveNumber k ^ 2 *
    inner ℝ (outer (strongHorizontal p k g smooth.curvature) (-phaseTurn ξ) +
      outer (windWave k • mulP p.1.depth (squareSpeed p g)) ξ) (slopeTest p k v) +
    p.1.density * p.1.depth *
      inner ℝ (outer (windWave k • mulChi (squareSpeed p g)) ξ -
        outer (imagVertical p k g) (-phaseTurn ξ)) (valueTest p k v))
  rw [inner_add_left, inner_add_left, smooth_horizontal_pairing p k smooth]
  ring

/-- Independent jet and physical tangential traction remain separate loads.
Smooth agreement of the lift does not assert a cancellation with either. -/
theorem weakLift_eq_cVolume_with_ports (p : Point) (k : Frequency) {g : L2}
    (smooth : SmoothSlope p g) (j : L2 × L2) (z ξ : PhaseVector) (s : ℝ) (v : V p k) :
    weakLift p k g ξ v + jVolume p k j z (inclusion p k v) + tangential p k s ξ v =
      cVolume p k (strongKernels p k g smooth.curvature) ξ (inclusion p k v) +
        jVolume p k j z (inclusion p k v) + tangential p k s ξ v := by
  rw [weakLift_eq_cVolume p k smooth]

end
end Navier.Semantics.DriftWeakLift
