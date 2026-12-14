import Navier.Semantics.DriftLoad

/-! The lift in the viscous dual. Its only profile input is the signed
native slope `g`; the speed is reconstructed from the bed anchor. In particular
no curvature, endpoint value of `g`, or independently supplied speed is read. -/

namespace Navier.Semantics.DriftWeakLift

open Set Filter MeasureTheory FreeSurfaceVertical FreeSurfacePrimitive
open FreeSurfaceModeFamily FreeSurfaceModeTraction FreeSurfaceCellCertificate
open DriftKernel DriftLoad
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 16

noncomputable section

/-- The fixed cubic lift. -/
def chi (s : ℝ) : ℝ := 1 - (1 - s) ^ 3

/-- First dimensional derivative of the cubic lift. -/
def chiZ (h s : ℝ) : ℝ := 3 * (1 - s) ^ 2 / h

/-- Second dimensional derivative of the cubic lift. -/
def chiZZ (h s : ℝ) : ℝ := -(6 * (1 - s)) / h ^ 2

/-- Third dimensional derivative of the cubic lift. -/
def chiZZZ (h : ℝ) : ℝ := 6 / h ^ 3

theorem chiZ_surface (h : ℝ) : chiZ h 1 = 0 := by simp [chiZ]

theorem hasDerivAt_chiZ (h s : ℝ) :
    HasDerivAt (chiZ h) (h * chiZZ h s) s := by
  have d : HasDerivAt (chiZ h)
      (3 * ((2 : ℝ) * (1 - s) ^ (2 - 1) * (0 - 1)) / h) s :=
    ((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).pow 2).const_mul 3).div_const h
  apply d.congr_deriv
  simp only [chiZZ, Nat.reduceSub, pow_one]
  by_cases hz : h = 0
  · simp [hz]
  · field_simp
    ring

private theorem continuous_memLp_infty {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f ∞ unitMeasure := by
  obtain ⟨C, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hf.continuousOn
  exact memLp_top_of_bound hf.aestronglyMeasurable C (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs using bound s hs)

/-- A fixed continuous coefficient acts on the entire `L2` space. -/
def multiply {f : ℝ → ℝ} (hf : Continuous f) : L2 →L[ℝ] L2 :=
  mulL ((continuous_memLp_infty hf).toLp f)

theorem multiply_coe {f : ℝ → ℝ} (hf : Continuous f) (g : L2) :
    multiply hf g =ᵐ[unitMeasure] fun s => f s * g s := by
  filter_upwards [mulL_coe ((continuous_memLp_infty hf).toLp f) g,
    (continuous_memLp_infty hf).coeFn_toLp] with s hm hf
  rw [multiply, hm, hf]

/-- Multiplication by `χ`. -/
def mulChi : L2 →L[ℝ] L2 := multiply (f := chi) (by unfold chi; fun_prop)

/-- Multiplication by `χ_z`. -/
def mulP (h : ℝ) : L2 →L[ℝ] L2 := multiply (f := chiZ h) (by unfold chiZ; fun_prop)

/-- Multiplication by `χ_zz`. -/
def mulD (h : ℝ) : L2 →L[ℝ] L2 := multiply (f := chiZZ h) (by unfold chiZZ; fun_prop)

theorem mulChi_coe (g : L2) : mulChi g =ᵐ[unitMeasure] fun s => chi s * g s :=
  multiply_coe _ g

theorem mulP_coe (h : ℝ) (g : L2) : mulP h g =ᵐ[unitMeasure] fun s => chiZ h s * g s :=
  multiply_coe _ g

theorem mulD_coe (h : ℝ) (g : L2) : mulD h g =ᵐ[unitMeasure] fun s => chiZZ h s * g s :=
  multiply_coe _ g

/-- Canonical bed-anchored speed, as an actual continuous representative. -/
def speed (p : Point) (g : L2) (s : ℝ) : ℝ := p.1.depth * primitive g s

/-- The same speed in `L2`. -/
def speedL2 (p : Point) : L2 →L[ℝ] L2 := p.1.depth • K

theorem speedL2_coe (p : Point) (g : L2) :
    speedL2 p g =ᵐ[unitMeasure] speed p g := by
  filter_upwards [K_coe g, Lp.coeFn_smul p.1.depth (K g)] with s hk hm
  change (p.1.depth • K g) s = _
  rw [hm, Pi.smul_apply, smul_eq_mul, hk]
  rfl

theorem speed_bed (p : Point) (g : L2) : speed p g 0 = 0 := by
  simp [speed, primitive_zero]

theorem speed_continuous (p : Point) (g : L2) : Continuous (speed p g) :=
  continuous_const.mul (primitive_continuous g)

theorem speed_derivative (p : Point) (g : L2) :
    ∀ᵐ s ∂unitMeasure, HasDerivAt (speed p g) (p.1.depth * g s) s := by
  filter_upwards [primitive_derivative g, zeroExtend_ae g] with s hd he
  exact (hd.const_mul p.1.depth).congr_deriv (by rw [he])

private theorem primitive_abs_le (g : L2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |primitive g s| ≤ ‖g‖ := by
  apply abs_le.2
  apply abs_le_of_sq_le_sq' _ (norm_nonneg g)
  exact (primitive_pointwise_sq g hs).trans (by nlinarith [sq_nonneg ‖g‖, hs.2])

private theorem primitive_memLp_infty (g : L2) : MemLp (primitive g) ∞ unitMeasure :=
  memLp_top_of_bound (primitive_continuous g).aestronglyMeasurable ‖g‖ (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact primitive_abs_le g hs)

/-- The anchored primitive takes `L2` continuously to `L∞`, with norm at most one. -/
def primitiveInfty : L2 →L[ℝ] Lp ℝ ∞ unitMeasure :=
  LinearMap.mkContinuous
    { toFun := fun g => (primitive_memLp_infty g).toLp (primitive g)
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [(primitive_memLp_infty (f + g)).coeFn_toLp,
          (primitive_memLp_infty f).coeFn_toLp, (primitive_memLp_infty g).coeFn_toLp,
          Lp.coeFn_add ((primitive_memLp_infty f).toLp (primitive f))
            ((primitive_memLp_infty g).toLp (primitive g))] with s hfg hf hg ha
        rw [hfg, ha, Pi.add_apply, hf, hg, primitive_add]
      map_smul' := by
        intro c g
        apply Lp.ext
        filter_upwards [(primitive_memLp_infty (c • g)).coeFn_toLp,
          (primitive_memLp_infty g).coeFn_toLp,
          Lp.coeFn_smul c ((primitive_memLp_infty g).toLp (primitive g))] with s hcg hg hm
        rw [hcg, RingHom.id_apply, hm, Pi.smul_apply, hg, primitive_smul, smul_eq_mul] }
    1 (fun g => by
      change ‖(primitive_memLp_infty g).toLp (primitive g)‖ ≤ 1 * ‖g‖
      have bound := Lp.norm_le_of_ae_bound (norm_nonneg g)
        (f := (primitive_memLp_infty g).toLp (primitive g)) (by
          filter_upwards [(primitive_memLp_infty g).coeFn_toLp,
            ae_restrict_mem measurableSet_Icc] with s he hs
          rw [he, Real.norm_eq_abs]
          exact primitive_abs_le g hs)
      simpa only [ENNReal.toReal_top, inv_zero, Real.rpow_zero, one_mul] using bound)

theorem primitiveInfty_coe (g : L2) : primitiveInfty g =ᵐ[unitMeasure] primitive g :=
  (primitive_memLp_infty g).coeFn_toLp

theorem primitiveInfty_norm_le (g : L2) : ‖primitiveInfty g‖ ≤ ‖g‖ := by
  have bound : ‖primitiveInfty‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact (primitiveInfty.le_opNorm g).trans (by nlinarith [norm_nonneg g])

/-- The same anchored speed in `L∞`. -/
def speedInfty (p : Point) : L2 →L[ℝ] Lp ℝ ∞ unitMeasure := p.1.depth • primitiveInfty

theorem speedInfty_coe (p : Point) (g : L2) :
    speedInfty p g =ᵐ[unitMeasure] speed p g := by
  filter_upwards [primitiveInfty_coe g, Lp.coeFn_smul p.1.depth (primitiveInfty g)] with s hp hm
  change (p.1.depth • primitiveInfty g) s = _
  rw [hm, Pi.smul_apply, smul_eq_mul, hp]
  rfl

theorem speedInfty_norm_le (p : Point) (g : L2) : ‖speedInfty p g‖ ≤ p.1.depth * ‖g‖ := by
  change ‖p.1.depth • primitiveInfty g‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos p.2.depth]
  exact mul_le_mul_of_nonneg_left (primitiveInfty_norm_le g) p.2.depth.le

/-- The squared speed uses both representations of the same anchored primitive. -/
def squareSpeed (p : Point) (g : L2) : L2 := mulL (speedInfty p g) (speedL2 p g)

theorem squareSpeed_coe (p : Point) (g : L2) :
    squareSpeed p g =ᵐ[unitMeasure] fun s => speed p g s ^ 2 := by
  filter_upwards [mulL_coe (speedInfty p g) (speedL2 p g), speedInfty_coe p g,
    speedL2_coe p g] with s hm hi hl
  rw [squareSpeed, hm, hi, hl, pow_two]

theorem squareSpeed_norm_le (p : Point) (g : L2) :
    ‖squareSpeed p g‖ ≤ p.1.depth * ‖g‖ * ‖speedL2 p g‖ := by
  have normMul : ‖mulL‖ ≤ 1 := by
    exact (ContinuousLinearMap.mul ℝ ℝ).norm_holderL_le.trans (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
  calc
    ‖squareSpeed p g‖ ≤ ‖mulL‖ * ‖speedInfty p g‖ * ‖speedL2 p g‖ := mulL.le_opNorm₂ _ _
    _ ≤ 1 * (p.1.depth * ‖g‖) * ‖speedL2 p g‖ := by
      gcongr
      exact speedInfty_norm_le p g
    _ = _ := by ring

/-- The physical slope derivative of the wave test, before taking its primitive. -/
def slopeDerivative (p : Point) (k : Frequency) : V p k →L[ℝ] PhasePair :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => L2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => ((PiLp.proj 2 (fun _ : Fin 2 => L2) 0).comp
      (strainCoordinates p k).symm.toContinuousLinearMap).comp
        (PiLp.proj 2 (fun _ : Fin 2 => ScalarV p k) i))

theorem slopeDerivative_apply (p : Point) (k : Frequency) (v : V p k) (i : Fin 2) :
    slopeDerivative p k v i = (strainCoordinates p k).symm (v i) 0 := rfl

/-- The actual slope test `S` of a viscous element. -/
def slopeTest (p : Point) (k : Frequency) : V p k →L[ℝ] PhasePair :=
  (slopes p k).comp (inclusion p k)

theorem slopeTest_eq (p : Point) (k : Frequency) (v : V p k) :
    slopeTest p k v = pairMap K (slopeDerivative p k v) := by
  ext i : 1
  exact slopes_inclusion p k v i

/-- The actual vertical value test `Φ=P S`. -/
def valueTest (p : Point) (k : Frequency) : V p k →L[ℝ] PhasePair :=
  (values p k).comp (inclusion p k)

theorem valueTest_eq (p : Point) (k : Frequency) (v : V p k) :
    valueTest p k v = pairMap K (slopeTest p k v) := rfl

/-- A kernel paired directly with a viscous test reader. -/
def viscousPair (p : Point) (k : Frequency) (T : V p k →L[ℝ] PhasePair) :
    PhasePair →L[ℝ] StrongDual ℝ (V p k) :=
  ((ContinuousLinearMap.compL ℝ (V p k) PhasePair ℝ).flip T).comp (innerSL ℝ)

/-- Kernel, height, and viscous test pairing, with the specified real phase map. -/
def phaseWork (p : Point) (k : Frequency) (T : V p k →L[ℝ] PhasePair)
    (E : PhaseVector →L[ℝ] PhaseVector) : L2 →L[ℝ] PhaseVector →L[ℝ] StrongDual ℝ (V p k) :=
  (ContinuousLinearMap.compL ℝ PhaseVector PhasePair (StrongDual ℝ (V p k))
    (viscousPair p k T)).comp (outer.bilinearComp (ContinuousLinearMap.id ℝ _) E)

theorem phaseWork_apply (p : Point) (k : Frequency) (T : V p k →L[ℝ] PhasePair)
    (E : PhaseVector →L[ℝ] PhaseVector) (f : L2) (ξ : PhaseVector) (v : V p k) :
    phaseWork p k T E f ξ v = inner ℝ (outer f (E ξ)) (T v) := rfl

/-- Wave kinematic viscosity; the diffusivity of the drift is not an input here. -/
def nu (p : Point) : ℝ := p.1.viscosity / p.1.density

/-- Ordinary real horizontal coefficient after moving the curvature derivative. -/
def realHorizontal (p : Point) (k : Frequency) : L2 →L[ℝ] L2 :=
  nu p • (-(mulD p.1.depth) - chiZZZ p.1.depth • speedL2 p +
    waveNumber k ^ 2 • mulChi + waveNumber k ^ 2 • (mulP p.1.depth).comp (speedL2 p))

/-- Imaginary vertical coefficient, with its original sign. -/
def imagVertical (p : Point) (k : Frequency) : L2 →L[ℝ] L2 :=
  nu p • (2 • mulP p.1.depth + (mulD p.1.depth).comp (speedL2 p) -
    waveNumber k ^ 2 • mulChi.comp (speedL2 p))

/-- Linear part of the full lift, including the moved derivative and vertical entry. -/
def linearLift (p : Point) (k : Frequency) :
    L2 →L[ℝ] PhaseVector →L[ℝ] StrongDual ℝ (V p k) :=
  (windWave k * p.1.density / waveNumber k ^ 2) •
    ((2 * nu p / p.1.depth) •
      (phaseWork p k (slopeDerivative p k) (-phaseTurn)).comp (mulP p.1.depth) +
      (phaseWork p k (slopeTest p k) (-phaseTurn)).comp (realHorizontal p k)) -
  (windWave k * p.1.density * p.1.depth) •
    (phaseWork p k (valueTest p k) (-phaseTurn)).comp (imagVertical p k)

/-- Both squared-speed entries, retaining the signed inner along-wind factor. -/
def nonlinearLift (p : Point) (k : Frequency) :
    L2 →L[ℝ] PhaseVector →L[ℝ] StrongDual ℝ (V p k) :=
  (windWave k * p.1.density / waveNumber k ^ 2) •
    (phaseWork p k (slopeTest p k) (ContinuousLinearMap.id ℝ _)).comp
      (windWave k • mulP p.1.depth) +
  (windWave k * p.1.density * p.1.depth) •
    (phaseWork p k (valueTest p k) (ContinuousLinearMap.id ℝ _)).comp (windWave k • mulChi)

/-- Canonical full height-to-`V*` lift of one signed energy-class slope. -/
def weakLift (p : Point) (k : Frequency) (g : L2) :
    PhaseVector →L[ℝ] StrongDual ℝ (V p k) :=
  linearLift p k g + nonlinearLift p k (squareSpeed p g)

/-- The signed full formula (L2). The two nonlinear entries remain separate. -/
theorem weakLift_apply (p : Point) (k : Frequency) (g : L2) (ξ : PhaseVector) (v : V p k) :
    weakLift p k g ξ v = windWave k * p.1.density / waveNumber k ^ 2 *
      (2 * nu p / p.1.depth *
        inner ℝ (outer (mulP p.1.depth g) (-phaseTurn ξ)) (slopeDerivative p k v) +
      inner ℝ (outer (realHorizontal p k g) (-phaseTurn ξ) +
        outer (windWave k • mulP p.1.depth (squareSpeed p g)) ξ) (slopeTest p k v)) +
    windWave k * p.1.density * p.1.depth *
      inner ℝ (outer (windWave k • mulChi (squareSpeed p g)) ξ -
        outer (imagVertical p k g) (-phaseTurn ξ)) (valueTest p k v) := by
  simp only [weakLift, linearLift, nonlinearLift, add_apply,
    sub_apply, smul_apply, neg_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    phaseWork_apply, smul_eq_mul, inner_add_left, inner_sub_left]
  ring

theorem weakLift_crosswind (p : Point) (k : Frequency) (g : L2)
    (crosswind : windWave k = 0) : weakLift p k g = 0 := by
  ext ξ v
  simp only [weakLift_apply, crosswind, zero_mul, zero_div, zero_add]
  rfl

end
end Navier.Semantics.DriftWeakLift
