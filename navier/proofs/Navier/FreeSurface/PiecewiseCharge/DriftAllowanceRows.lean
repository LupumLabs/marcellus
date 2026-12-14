import Navier.FreeSurface.PiecewiseCharge.DriftEnvelope
import Navier.Semantics.DriftAllowanceBound

/-! The drift allowance of a decoded cell from layer words and exact reader moments.

Over a cell `[a, b]` the layer words bound the coefficients almost everywhere and the readers of
a continuous reference (top slope, top value, upper curvature, curvature, slope, height) are
bounded in mean square by moments `M`. The pointwise `driftChannel_norm_le` and Cauchy-Schwarz
in time, `∫ f ≤ √(b - a) √(∫ f ^ 2)` term by term and `∫ |a| |z| ≤ √M_a √M_z`, give
`referenceAllowance ≤ cellAllowance`; the traction enters as `√(∫ ‖T‖ ^ 2) ≤ |α| √(μ q / 2) s √M_η`.
Words at the right end of a cell serve when they grow with time (`layer_ae_of_monotone`).
`AllowanceRows` are the rows a kernel checks on exact words: every root by its square, with
`q ^ 2 = waveSquare k`. `driftAllowance_le_of_rows` is the word `allowed` of
`drift_height_history` consumes for an along-wind mode; the crosswind mode has no allowance
(`allowed_of_rows`). At the scaled model point the speed words carry `k0 ^ 2`, the mass and
surface words `k0`, the shear and lift words nothing (`layerAt_model`). -/

namespace Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows

open Set Filter MeasureTheory Finset
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfacePrimitive
open Navier.Semantics.DriftKernel
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceCellCertificate
open Navier.Semantics.FreeSurfaceModeTraction
open Navier.Semantics.DriftLoad Navier.Semantics.DriftPort Navier.Semantics.DriftTube
open Navier.Semantics.DriftAllowanceBound
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open TensorCell PhysicalModeAdapter ModalCandidate DriftEnvelope

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-! ### Cauchy-Schwarz in time -/

/-- `∫_a^b f ≤ √(b - a) √(∫_a^b f ^ 2)` for a continuous `f`. -/
theorem integral_le_sqrt_duration {f : ℝ → ℝ} {a b : ℝ} (order : a ≤ b) (hf : Continuous f) :
    ∫ x in a..b, f x ≤ Real.sqrt (b - a) * Real.sqrt (∫ x in a..b, f x ^ 2) := by
  have continuous : ContinuousOn (fun x => (f x : ℂ)) (Icc a b) :=
    (Complex.continuous_ofReal.comp hf).continuousOn
  have cs := Navier.Semantics.DriftShearBound.norm_integral_sq_le order continuous
  simp only [intervalIntegral.integral_ofReal, Complex.norm_real, Real.norm_eq_abs,
    sq_abs] at cs
  rw [← Real.sqrt_mul (sub_nonneg.2 order)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt cs)

/-- Cauchy-Schwarz in time for two nonnegative continuous readers. -/
theorem integral_mul_le_sqrt {f g : ℝ → ℝ} {a b : ℝ} (order : a ≤ b) (hf : Continuous f)
    (hg : Continuous g) (nonnegativeF : ∀ x, 0 ≤ f x) (nonnegativeG : ∀ x, 0 ≤ g x) :
    ∫ x in a..b, f x * g x ≤
      Real.sqrt (∫ x in a..b, f x ^ 2) * Real.sqrt (∫ x in a..b, g x ^ 2) := by
  have holder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall nonnegativeF) (Eventually.of_forall nonnegativeG)
    (by simpa only [ENNReal.ofReal_ofNat] using continuous_time_memLp (a := a) (b := b) hf)
    (by simpa only [ENNReal.ofReal_ofNat] using continuous_time_memLp (a := a) (b := b) hg)
  have interval : ∀ F : ℝ → ℝ, ∫ x, F x ∂timeMeasure a b = ∫ x in a..b, F x := fun F => by
    simp only [timeMeasure, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le order]
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, interval] at holder
  exact holder

private theorem integral_le_of_ae {f g : ℝ → ℝ} {a b : ℝ} (order : a ≤ b)
    (hg : IntervalIntegrable g volume a b) (nonnegative : ∀ x ∈ Icc a b, 0 ≤ g x)
    (bound : ∀ᵐ x ∂timeMeasure a b, f x ≤ g x) :
    ∫ x in a..b, f x ≤ ∫ x in a..b, g x := by
  by_cases hf : IntervalIntegrable f volume a b
  · exact intervalIntegral.integral_mono_ae_restrict order hf hg bound
  · rw [intervalIntegral.integral_undef hf]
    exact intervalIntegral.integral_nonneg order nonnegative

/-! ### The cell allowance -/

/-- Mean-square moments of the readers of a reference over a cell: top slope, top value, upper
curvature, curvature, slope and height. -/
structure ReaderMoments where
  slope : ℝ
  value : ℝ
  upper : ℝ
  curvature : ℝ
  slopes : ℝ
  height : ℝ

/-- The readers of `C` over `[a, b]` are below the moments, `∫_a^b ‖reader (C t)‖ ^ 2 ≤ M`. -/
structure ReadersBelow (p : Point) (k : Frequency) (a b s0 : ℝ) (C : ℝ → W p k)
    (M : ReaderMoments) : Prop where
  slope : ∫ x in a..b, ‖topSlope p k (C x)‖ ^ 2 ≤ M.slope
  value : ∫ x in a..b, ‖topValue p k (C x)‖ ^ 2 ≤ M.value
  upper : ∫ x in a..b, ‖upperCurvature p k s0 (C x)‖ ^ 2 ≤ M.upper
  curvature : ∫ x in a..b, ‖curvature p k (C x)‖ ^ 2 ≤ M.curvature
  slopes : ∫ x in a..b, ‖formSlopes p k (C x)‖ ^ 2 ≤ M.slopes
  height : ∫ x in a..b, ‖formPhysicalHeight p k (C x)‖ ^ 2 ≤ M.height

/-- The allowance of one mode over a cell of duration `D` at the layer words and the reader
moments: the traction in time-`L2` and the kinetic channel by Cauchy-Schwarz in time. -/
def cellAllowance (p : Point) (k : Frequency) (D : ℝ) (w : LayerWords) (M : ReaderMoments) : ℝ :=
  |windWave k| * Real.sqrt (p.1.viscosity * waveNumber k / 2) * w.surface * Real.sqrt M.height +
    |windWave k| * Real.sqrt (waveNumber k ^ 2 * p.1.depth / p.1.density) * Real.sqrt D *
      (Real.sqrt ((p.1.density / (waveNumber k ^ 2 * p.1.depth)) ^ 2 * w.weight * M.slope +
          2 * (p.1.density / (waveNumber k ^ 2 * p.1.depth) * (p.1.density * p.1.depth)) *
            w.cross * (Real.sqrt M.slope * Real.sqrt M.value) +
          (p.1.density * p.1.depth) ^ 2 * w.carry * M.value) +
        p.1.density / (waveNumber k ^ 2 * p.1.depth) *
          (Real.sqrt (w.speed * M.upper + w.speedFar * M.curvature) +
            p.1.depth * Real.sqrt ((w.shear * M.upper + w.shearFar * M.curvature) / 2)) +
        p.1.density * p.1.depth * (w.mass * Real.sqrt M.slopes) +
        p.1.density / waveNumber k ^ 2 * (w.lift * Real.sqrt M.height))

private theorem integral_two {f g : ℝ → ℝ} {a b : ℝ} (hf : Continuous f) (hg : Continuous g)
    (c1 c2 : ℝ) :
    ∫ x in a..b, (c1 * f x + c2 * g x) = c1 * (∫ x in a..b, f x) + c2 * ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_add ((hf.intervalIntegrable a b).const_mul c1)
    ((hg.intervalIntegrable a b).const_mul c2), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

private theorem integral_three {f g h : ℝ → ℝ} {a b : ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (c1 c2 c3 : ℝ) :
    ∫ x in a..b, (c1 * f x + c2 * g x + c3 * h x) =
      c1 * (∫ x in a..b, f x) + c2 * (∫ x in a..b, g x) + c3 * ∫ x in a..b, h x := by
  rw [intervalIntegral.integral_add
    (((hf.intervalIntegrable a b).const_mul c1).add ((hg.intervalIntegrable a b).const_mul c2))
    ((hh.intervalIntegrable a b).const_mul c3), integral_two hf hg, intervalIntegral.integral_const_mul]

/-- The root of a nonnegative continuous reader in time: `∫ √f ≤ √(b - a) √Q` when `∫ f ≤ Q`. -/
private theorem integral_sqrt_le {f : ℝ → ℝ} {a b Q : ℝ} (order : a ≤ b) (hf : Continuous f)
    (nonnegative : ∀ x, 0 ≤ f x) (bound : ∫ x in a..b, f x ≤ Q) :
    ∫ x in a..b, Real.sqrt (f x) ≤ Real.sqrt (b - a) * Real.sqrt Q := by
  refine (integral_le_sqrt_duration order hf.sqrt).trans ?_
  have square : (fun x => Real.sqrt (f x) ^ 2) = f := funext fun x => Real.sq_sqrt (nonnegative x)
  rw [square]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt bound) (Real.sqrt_nonneg _)

/-- A nonnegative continuous reader in time: `∫ f ≤ √(b - a) √Q` when `∫ f ^ 2 ≤ Q`. -/
private theorem integral_reader_le {f : ℝ → ℝ} {a b Q : ℝ} (order : a ≤ b) (hf : Continuous f)
    (bound : ∫ x in a..b, f x ^ 2 ≤ Q) :
    ∫ x in a..b, f x ≤ Real.sqrt (b - a) * Real.sqrt Q :=
  (integral_le_sqrt_duration order hf).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt bound) (Real.sqrt_nonneg _))

section Cell

variable (p : Point) (k : Frequency)

/-- On a cell of positive length the layer holds at some time, so its words are nonnegative. -/
theorem layer_somewhere {a b : ℝ} (ordered : a < b) {c : ℝ → DriftCoefficients} {w : LayerWords}
    (layer : ∀ᵐ t ∂timeMeasure a b, LayerAt p k (c t) w) : ∃ t, LayerAt p k (c t) w := by
  have positive : timeMeasure a b ≠ 0 := by
    intro zero
    have size := congrArg (fun μ : Measure ℝ => μ (Icc a b)) zero
    simp only [timeMeasure, Measure.restrict_apply measurableSet_Icc, inter_self,
      Real.volume_Icc, Measure.coe_zero, Pi.zero_apply, ENNReal.ofReal_eq_zero] at size
    linarith
  haveI : (ae (timeMeasure a b)).NeBot := ae_neBot.2 positive
  exact layer.exists

/-- **One mode over one cell.** For a continuous reference `C` and coefficients below the layer
words almost everywhere on `[a, b]`, the drift allowance of `C` is below the cell allowance of
the words and the mean-square moments of the readers of `C`. -/
theorem referenceAllowance_le {a b : ℝ} (ordered : a < b) (c : ℝ → DriftCoefficients)
    (C : ℝ → W p k) (hC : Continuous C) (w : LayerWords)
    (layer : ∀ᵐ t ∂timeMeasure a b, LayerAt p k (c t) w) (M : ReaderMoments)
    (below : ReadersBelow p k a b w.level C M) :
    referenceAllowance p k a b c C ≤ cellAllowance p k (b - a) w M := by
  have order := ordered.le
  obtain ⟨t0, layer0⟩ := layer_somewhere p k ordered layer
  obtain ⟨hW, hV, hX, h1, h1f, h3, h3f, hm, hl, hs⟩ := layer0.nonneg
  have ρ := p.2.density
  have h := p.2.depth
  have q := waveNumber_pos k
  have ω : 0 < p.1.density / (waveNumber k ^ 2 * p.1.depth) := by positivity
  have ρh : 0 < p.1.density * p.1.depth := mul_pos ρ h
  have hlam : 0 < p.1.density / waveNumber k ^ 2 := by positivity
  have cA : Continuous fun x => ‖topSlope p k (C x)‖ := ((topSlope p k).continuous.comp hC).norm
  have cZ : Continuous fun x => ‖topValue p k (C x)‖ := ((topValue p k).continuous.comp hC).norm
  have cT : Continuous fun x => ‖upperCurvature p k w.level (C x)‖ :=
    ((upperCurvature p k w.level).continuous.comp hC).norm
  have cN : Continuous fun x => ‖curvature p k (C x)‖ := ((curvature p k).continuous.comp hC).norm
  have cS : Continuous fun x => ‖formSlopes p k (C x)‖ := ((formSlopes p k).continuous.comp hC).norm
  have cE : Continuous fun x => ‖formPhysicalHeight p k (C x)‖ :=
    ((formPhysicalHeight p k).continuous.comp hC).norm
  -- the traction
  set rt := Real.sqrt (p.1.viscosity * waveNumber k / 2)
  have traction : Real.sqrt (∫ x in a..b,
      ‖tangential p k (surface (c x)) (formPhysicalHeight p k (C x))‖ ^ 2) ≤
      |windWave k| * rt * w.surface * Real.sqrt M.height := by
    have K0 : 0 ≤ |windWave k| * rt * w.surface := by positivity
    have pointwise : ∀ᵐ x ∂timeMeasure a b,
        ‖tangential p k (surface (c x)) (formPhysicalHeight p k (C x))‖ ^ 2 ≤
          (|windWave k| * rt * w.surface) ^ 2 * ‖formPhysicalHeight p k (C x)‖ ^ 2 := by
      filter_upwards [layer] with x lx
      have bound := tangential_norm_le p k (surface (c x)) (formPhysicalHeight p k (C x))
      have speed : |windWave k| * rt * |surface (c x)| * ‖formPhysicalHeight p k (C x)‖ ≤
          |windWave k| * rt * w.surface * ‖formPhysicalHeight p k (C x)‖ := by
        gcongr
        exact lx.surfaceBound
      have := pow_le_pow_left₀ (norm_nonneg _) (bound.trans speed) 2
      rwa [mul_pow] at this
    have integral := integral_le_of_ae order
      (((cE.pow 2).const_mul ((|windWave k| * rt * w.surface) ^ 2)).intervalIntegrable a b)
      (fun x _ => by positivity) pointwise
    rw [intervalIntegral.integral_const_mul] at integral
    calc _ ≤ Real.sqrt ((|windWave k| * rt * w.surface) ^ 2 * M.height) :=
          Real.sqrt_le_sqrt (integral.trans
            (mul_le_mul_of_nonneg_left below.height (sq_nonneg _)))
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq K0]
  -- the kinetic channel, pointwise
  set ω1 := p.1.density / (waveNumber k ^ 2 * p.1.depth)
  set m := p.1.density * p.1.depth
  set l := p.1.density / waveNumber k ^ 2
  set r := Real.sqrt (waveNumber k ^ 2 * p.1.depth / p.1.density)
  set gram := fun x => ω1 ^ 2 * w.weight * ‖topSlope p k (C x)‖ ^ 2 +
    2 * (ω1 * m) * w.cross * (‖topSlope p k (C x)‖ * ‖topValue p k (C x)‖) +
    m ^ 2 * w.carry * ‖topValue p k (C x)‖ ^ 2
  set speedPart := fun x => w.speed * ‖upperCurvature p k w.level (C x)‖ ^ 2 +
    w.speedFar * ‖curvature p k (C x)‖ ^ 2
  set shearPart := fun x => (w.shear * ‖upperCurvature p k w.level (C x)‖ ^ 2 +
    w.shearFar * ‖curvature p k (C x)‖ ^ 2) / 2
  have cGram : Continuous gram := by fun_prop
  have cSpeed : Continuous speedPart := by fun_prop
  have cShear : Continuous shearPart := by fun_prop
  have gram0 : ∀ x, 0 ≤ gram x := fun x => by positivity
  have speed0 : ∀ x, 0 ≤ speedPart x := fun x => by positivity
  have shear0 : ∀ x, 0 ≤ shearPart x := fun x => by positivity
  set G := fun x => Real.sqrt (gram x) + ω1 * (Real.sqrt (speedPart x) +
    p.1.depth * Real.sqrt (shearPart x)) + m * (w.mass * ‖formSlopes p k (C x)‖) +
    l * (w.lift * ‖formPhysicalHeight p k (C x)‖)
  have cG : Continuous G := by fun_prop
  have channel : ∫ x in a..b, ‖driftChannel p k (c x) (C x)‖ ≤
      |windWave k| * r * ∫ x in a..b, G x := by
    rw [← intervalIntegral.integral_const_mul]
    apply integral_le_of_ae order ((cG.const_mul _).intervalIntegrable a b)
      (fun x _ => by positivity)
    filter_upwards [layer] with x lx
    exact driftChannel_norm_le p k lx (C x)
  -- Cauchy-Schwarz term by term
  have gramBound : ∫ x in a..b, gram x ≤ ω1 ^ 2 * w.weight * M.slope +
      2 * (ω1 * m) * w.cross * (Real.sqrt M.slope * Real.sqrt M.value) +
      m ^ 2 * w.carry * M.value := by
    have cA2 : Continuous fun x => ‖topSlope p k (C x)‖ ^ 2 := cA.pow 2
    have cAZ : Continuous fun x => ‖topSlope p k (C x)‖ * ‖topValue p k (C x)‖ := cA.mul cZ
    have cZ2 : Continuous fun x => ‖topValue p k (C x)‖ ^ 2 := cZ.pow 2
    have linear := integral_three (a := a) (b := b) cA2 cAZ cZ2
      (ω1 ^ 2 * w.weight) (2 * (ω1 * m) * w.cross) (m ^ 2 * w.carry)
    have cross := integral_mul_le_sqrt order cA cZ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have crossBound : Real.sqrt (∫ x in a..b, ‖topSlope p k (C x)‖ ^ 2) *
        Real.sqrt (∫ x in a..b, ‖topValue p k (C x)‖ ^ 2) ≤
        Real.sqrt M.slope * Real.sqrt M.value :=
      mul_le_mul (Real.sqrt_le_sqrt below.slope) (Real.sqrt_le_sqrt below.value)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    simp only [gram]
    rw [linear]
    have e1 := mul_le_mul_of_nonneg_left below.slope (by positivity : 0 ≤ ω1 ^ 2 * w.weight)
    have e2 := mul_le_mul_of_nonneg_left (cross.trans crossBound)
      (by positivity : 0 ≤ 2 * (ω1 * m) * w.cross)
    have e3 := mul_le_mul_of_nonneg_left below.value (by positivity : 0 ≤ m ^ 2 * w.carry)
    linarith
  have speedBound : ∫ x in a..b, speedPart x ≤ w.speed * M.upper + w.speedFar * M.curvature := by
    have cT2 : Continuous fun x => ‖upperCurvature p k w.level (C x)‖ ^ 2 := cT.pow 2
    have cN2 : Continuous fun x => ‖curvature p k (C x)‖ ^ 2 := cN.pow 2
    simp only [speedPart]
    rw [integral_two cT2 cN2]
    have := mul_le_mul_of_nonneg_left below.upper h1
    have := mul_le_mul_of_nonneg_left below.curvature h1f
    linarith
  have shearBound : ∫ x in a..b, shearPart x ≤
      (w.shear * M.upper + w.shearFar * M.curvature) / 2 := by
    have cT2 : Continuous fun x => ‖upperCurvature p k w.level (C x)‖ ^ 2 := cT.pow 2
    have cN2 : Continuous fun x => ‖curvature p k (C x)‖ ^ 2 := cN.pow 2
    have split : shearPart = fun x => w.shear / 2 * ‖upperCurvature p k w.level (C x)‖ ^ 2 +
        w.shearFar / 2 * ‖curvature p k (C x)‖ ^ 2 := by
      funext x
      simp only [shearPart]
      ring
    rw [split, integral_two cT2 cN2]
    have := mul_le_mul_of_nonneg_left below.upper (by positivity : 0 ≤ w.shear / 2)
    have := mul_le_mul_of_nonneg_left below.curvature (by positivity : 0 ≤ w.shearFar / 2)
    linarith
  have linear : ∫ x in a..b, G x = (∫ x in a..b, Real.sqrt (gram x)) +
      ω1 * ((∫ x in a..b, Real.sqrt (speedPart x)) +
        p.1.depth * ∫ x in a..b, Real.sqrt (shearPart x)) +
      m * (w.mass * ∫ x in a..b, ‖formSlopes p k (C x)‖) +
      l * (w.lift * ∫ x in a..b, ‖formPhysicalHeight p k (C x)‖) := by
    have i1 := cGram.sqrt.intervalIntegrable (μ := volume) a b
    have i2 := cSpeed.sqrt.intervalIntegrable (μ := volume) a b
    have i3 := cShear.sqrt.intervalIntegrable (μ := volume) a b
    have iS := cS.intervalIntegrable (μ := volume) a b
    have iE := cE.intervalIntegrable (μ := volume) a b
    simp only [G]
    rw [intervalIntegral.integral_add (((i1.add ((i2.add (i3.const_mul _)).const_mul _))).add
        ((iS.const_mul _).const_mul _)) ((iE.const_mul _).const_mul _),
      intervalIntegral.integral_add (i1.add ((i2.add (i3.const_mul _)).const_mul _))
        ((iS.const_mul _).const_mul _),
      intervalIntegral.integral_add i1 ((i2.add (i3.const_mul _)).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add i2 (i3.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have t1 := integral_sqrt_le order cGram gram0 gramBound
  have t2 := integral_sqrt_le order cSpeed speed0 speedBound
  have t3 := integral_sqrt_le order cShear shear0 shearBound
  have tS := integral_reader_le order cS below.slopes
  have tE := integral_reader_le order cE below.height
  have kinetic : ∫ x in a..b, G x ≤ Real.sqrt (b - a) *
      (Real.sqrt (ω1 ^ 2 * w.weight * M.slope +
          2 * (ω1 * m) * w.cross * (Real.sqrt M.slope * Real.sqrt M.value) +
          m ^ 2 * w.carry * M.value) +
        ω1 * (Real.sqrt (w.speed * M.upper + w.speedFar * M.curvature) +
          p.1.depth * Real.sqrt ((w.shear * M.upper + w.shearFar * M.curvature) / 2)) +
        m * (w.mass * Real.sqrt M.slopes) + l * (w.lift * Real.sqrt M.height)) := by
    rw [linear]
    have u2 := mul_le_mul_of_nonneg_left (add_le_add t2 (mul_le_mul_of_nonneg_left t3 h.le)) ω.le
    have uS := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left tS hm) ρh.le
    have uE := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left tE hl) hlam.le
    nlinarith
  unfold referenceAllowance cellAllowance
  have scaled := mul_le_mul_of_nonneg_left kinetic (by positivity : 0 ≤ |windWave k| * r)
  calc _ ≤ |windWave k| * rt * w.surface * Real.sqrt M.height +
        |windWave k| * r * ∫ x in a..b, G x := add_le_add traction channel
    _ ≤ _ := by nlinarith

end Cell

/-- **Monotone words on a cell.** Layer words at each time of the cell that grow with time give
the layer at the right-end words almost everywhere on the cell. -/
theorem layer_ae_of_monotone {p : Point} {k : Frequency} {a b : ℝ} {c : ℝ → DriftCoefficients}
    {words : ℝ → LayerWords}
    (layer : ∀ t ∈ Icc a b, LayerAt p k (c t) (words t))
    (monotone : ∀ t ∈ Icc a b, (words t).Below (words b)) :
    ∀ᵐ t ∂timeMeasure a b, LayerAt p k (c t) (words b) := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact layer_of_monotone layer monotone t ht

/-! ### The kernel rows -/

/-- The root words of the allowance rows of one mode on one cell. -/
structure AllowanceRoots where
  /-- `≥ √D`. -/
  duration : ℝ
  /-- `≥ √(q ^ 2 h / ρ)`, the slope weight. -/
  scale : ℝ
  /-- `≥ √(μ q / 2)`, the trace weight of the traction. -/
  traction : ℝ
  /-- `≥ √M_a`. -/
  slope : ℝ
  /-- `≥ √M_z`. -/
  value : ℝ
  /-- `≥ √M_S`. -/
  slopes : ℝ
  /-- `≥ √M_η`. -/
  height : ℝ
  /-- `≥` the root of the leading Gram form. -/
  lead : ℝ
  /-- `≥ √(γ_1 M_t + γ_1f M_N)`. -/
  speed : ℝ
  /-- `≥ √((γ_3 M_t + γ_3f M_N) / 2)`. -/
  shear : ℝ

/-- The rows an allowance kernel checks on exact words for one mode on one cell of duration `D`:
every root by its square (`q ^ 2 = waveSquare k`, no root of `q` is taken), then the allowance
word above the traction and the kinetic channel. -/
structure AllowanceRows (p : Point) (k : Frequency) (D : ℝ) (w : LayerWords) (M : ReaderMoments)
    (r : AllowanceRoots) (allowance : ℝ) : Prop where
  durationRow : 0 ≤ r.duration ∧ D ≤ r.duration ^ 2
  scaleRow : 0 ≤ r.scale ∧ waveSquare k * p.1.depth ≤ p.1.density * r.scale ^ 2
  tractionRow : 0 ≤ r.traction ∧ p.1.viscosity ^ 2 * waveSquare k ≤ 4 * r.traction ^ 4
  slopeRow : 0 ≤ r.slope ∧ M.slope ≤ r.slope ^ 2
  valueRow : 0 ≤ r.value ∧ M.value ≤ r.value ^ 2
  slopesRow : 0 ≤ r.slopes ∧ M.slopes ≤ r.slopes ^ 2
  heightRow : 0 ≤ r.height ∧ M.height ≤ r.height ^ 2
  leadRow : 0 ≤ r.lead ∧
    (p.1.density / (waveSquare k * p.1.depth)) ^ 2 * w.weight * M.slope +
      2 * (p.1.density / (waveSquare k * p.1.depth) * (p.1.density * p.1.depth)) * w.cross *
        (r.slope * r.value) +
      (p.1.density * p.1.depth) ^ 2 * w.carry * M.value ≤ r.lead ^ 2
  speedRow : 0 ≤ r.speed ∧ w.speed * M.upper + w.speedFar * M.curvature ≤ r.speed ^ 2
  shearRow : 0 ≤ r.shear ∧ w.shear * M.upper + w.shearFar * M.curvature ≤ 2 * r.shear ^ 2
  total : |windWave k| * r.traction * w.surface * r.height +
      |windWave k| * r.scale * r.duration *
        (r.lead + p.1.density / (waveSquare k * p.1.depth) * (r.speed + p.1.depth * r.shear) +
          p.1.density * p.1.depth * (w.mass * r.slopes) +
          p.1.density / waveSquare k * (w.lift * r.height)) ≤ allowance

private theorem sqrt_le_root {x r : ℝ} (hr : 0 ≤ r) (row : x ≤ r ^ 2) : Real.sqrt x ≤ r := by
  calc Real.sqrt x ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt row
    _ = r := Real.sqrt_sq hr

/-- **The rows give the allowance.** With nonnegative cross, mass, lift and surface words the
rows put the cell allowance below the allowance word. -/
theorem cellAllowance_le_of_rows (p : Point) (k : Frequency) {D allowance : ℝ} {w : LayerWords}
    {M : ReaderMoments} {r : AllowanceRoots} (cross : 0 ≤ w.cross) (mass : 0 ≤ w.mass)
    (lift : 0 ≤ w.lift) (surface : 0 ≤ w.surface) (rows : AllowanceRows p k D w M r allowance) :
    cellAllowance p k D w M ≤ allowance := by
  have ρ := p.2.density
  have h := p.2.depth
  have μ := p.2.viscosity
  have q := waveNumber_pos k
  have wsq := waveSquare_pos k
  have square := waveNumber_sq k
  have d0 := rows.durationRow.1
  have s0 := rows.scaleRow.1
  have t0 := rows.tractionRow.1
  have h0 := rows.heightRow.1
  have l0 := rows.leadRow.1
  have p0 := rows.speedRow.1
  have r0 := rows.shearRow.1
  have S0 := rows.slopesRow.1
  have duration := sqrt_le_root rows.durationRow.1 rows.durationRow.2
  have slope := sqrt_le_root rows.slopeRow.1 rows.slopeRow.2
  have value := sqrt_le_root rows.valueRow.1 rows.valueRow.2
  have slopes := sqrt_le_root rows.slopesRow.1 rows.slopesRow.2
  have height := sqrt_le_root rows.heightRow.1 rows.heightRow.2
  have speed := sqrt_le_root rows.speedRow.1 rows.speedRow.2
  have shear := sqrt_le_root rows.shearRow.1 (by linarith [rows.shearRow.2] :
    (w.shear * M.upper + w.shearFar * M.curvature) / 2 ≤ r.shear ^ 2)
  have scale : Real.sqrt (waveNumber k ^ 2 * p.1.depth / p.1.density) ≤ r.scale := by
    apply sqrt_le_root rows.scaleRow.1
    rw [div_le_iff₀ ρ, square]
    linarith [rows.scaleRow.2]
  have traction : Real.sqrt (p.1.viscosity * waveNumber k / 2) ≤ r.traction := by
    apply sqrt_le_root rows.tractionRow.1
    have fourth : (p.1.viscosity * waveNumber k / 2) ^ 2 ≤ (r.traction ^ 2) ^ 2 := by
      rw [div_pow, mul_pow, square, ← pow_mul]
      linarith [rows.tractionRow.2]
    exact (sq_le_sq₀ (by positivity) (sq_nonneg _)).1 fourth
  have lead : Real.sqrt ((p.1.density / (waveNumber k ^ 2 * p.1.depth)) ^ 2 * w.weight * M.slope +
      2 * (p.1.density / (waveNumber k ^ 2 * p.1.depth) * (p.1.density * p.1.depth)) * w.cross *
        (Real.sqrt M.slope * Real.sqrt M.value) +
      (p.1.density * p.1.depth) ^ 2 * w.carry * M.value) ≤ r.lead := by
    apply sqrt_le_root rows.leadRow.1
    rw [square]
    refine le_trans ?_ rows.leadRow.2
    have product := mul_le_mul slope value (Real.sqrt_nonneg _) rows.slopeRow.1
    have weight : 0 ≤ 2 * (p.1.density / (waveSquare k * p.1.depth) * (p.1.density * p.1.depth)) *
        w.cross := by
      have := waveSquare_pos k
      positivity
    nlinarith [mul_le_mul_of_nonneg_left product weight]
  have ω : 0 ≤ p.1.density / (waveSquare k * p.1.depth) := by
    have := waveSquare_pos k
    positivity
  have l : 0 ≤ p.1.density / waveSquare k := by
    have := waveSquare_pos k
    positivity
  unfold cellAllowance
  rw [square]
  rw [square] at scale lead
  have first : |windWave k| * Real.sqrt (p.1.viscosity * waveNumber k / 2) * w.surface *
      Real.sqrt M.height ≤ |windWave k| * r.traction * w.surface * r.height := by
    gcongr
  have bracket : Real.sqrt ((p.1.density / (waveSquare k * p.1.depth)) ^ 2 * w.weight * M.slope +
        2 * (p.1.density / (waveSquare k * p.1.depth) * (p.1.density * p.1.depth)) * w.cross *
          (Real.sqrt M.slope * Real.sqrt M.value) +
        (p.1.density * p.1.depth) ^ 2 * w.carry * M.value) +
      p.1.density / (waveSquare k * p.1.depth) *
        (Real.sqrt (w.speed * M.upper + w.speedFar * M.curvature) +
          p.1.depth * Real.sqrt ((w.shear * M.upper + w.shearFar * M.curvature) / 2)) +
      p.1.density * p.1.depth * (w.mass * Real.sqrt M.slopes) +
      p.1.density / waveSquare k * (w.lift * Real.sqrt M.height) ≤
      r.lead + p.1.density / (waveSquare k * p.1.depth) * (r.speed + p.1.depth * r.shear) +
        p.1.density * p.1.depth * (w.mass * r.slopes) +
        p.1.density / waveSquare k * (w.lift * r.height) := by
    gcongr
  have second := mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul scale duration
      (Real.sqrt_nonneg _) rows.scaleRow.1) (abs_nonneg (windWave k))) bracket
    (by positivity) (by positivity)
  refine le_trans (add_le_add first ?_) rows.total
  rw [mul_assoc (|windWave k|) (Real.sqrt (waveSquare k * p.1.depth / p.1.density)) (Real.sqrt D),
    mul_assoc (|windWave k|) r.scale r.duration]
  exact second

/-! ### The scaled model point -/

/-- The model coefficients of physical ones: the speed, `U χ`, `Ĉ_z` and the surface speed carry
`k0`; the shear, `J_x` and `C_x` are unchanged. -/
def modelCoefficients (k0 : ℝ) (c : DriftCoefficients) : DriftCoefficients :=
  (k0 • speed c, shear c, ((jet c).1, k0 • (jet c).2),
    ((lift c).1, (k0 • (lift c).2.1, k0 • (lift c).2.2)), k0 * surface c)

/-- The model words of physical ones: the speed words carry `k0 ^ 2`, the mass and the surface
word `k0`; the shear and lift words are unchanged. -/
def modelWords (k0 : ℝ) (w : LayerWords) : LayerWords where
  level := w.level
  weight := k0 ^ 2 * w.weight
  carry := k0 ^ 2 * w.carry
  cross := k0 ^ 2 * w.cross
  speed := k0 ^ 2 * w.speed
  speedFar := k0 ^ 2 * w.speedFar
  shear := w.shear
  shearFar := w.shearFar
  mass := k0 * w.mass
  lift := w.lift
  surface := k0 * w.surface

section Scaled

variable (p : Point) (k0 : ℝ) (hk0 : 0 < k0) (k : Frequency) (c : DriftCoefficients)

/-- The model weight profile is `k0` times the physical one. -/
theorem layerWeight_model :
    layerWeight (scaledPoint p k0 hk0) (modelCoefficients k0 c) = k0 • layerWeight p c := by
  change mulL (k0 • speed c) one + (k0 * p.1.depth) • shearMul (shear c) one =
    k0 • (mulL (speed c) one + p.1.depth • shearMul (shear c) one)
  rw [map_smul, smul_apply, smul_add, smul_smul]

/-- The physical carry profile at wavenumber `k0 q`. -/
def physicalCarry : L2 :=
  Kstar (mulL (speed c) one) + Kstar (jet c).2 + ((k0 * waveNumber k) ^ 2 * p.1.depth)⁻¹ • (jet c).1

/-- The model carry profile is `k0` times the physical one at wavenumber `k0 q`. -/
theorem layerCarry_model :
    layerCarry (scaledPoint p k0 hk0) k (modelCoefficients k0 c) = k0 • physicalCarry p k0 k c := by
  have := hk0.ne'
  have := p.2.depth.ne'
  have := waveNumber_ne_zero k
  change Kstar (mulL (k0 • speed c) one) + Kstar (k0 • (jet c).2) +
      (waveNumber k ^ 2 * (k0 * p.1.depth))⁻¹ • (jet c).1 =
    k0 • (Kstar (mulL (speed c) one) + Kstar (jet c).2 +
      ((k0 * waveNumber k) ^ 2 * p.1.depth)⁻¹ • (jet c).1)
  rw [map_smul, smul_apply, map_smul, map_smul, smul_add, smul_add, smul_smul]
  congr 2
  field_simp

private theorem speed_model_coe : ⇑(speed (modelCoefficients k0 c)) =ᵐ[unitMeasure]
    fun s => k0 * speed c s := by
  filter_upwards [Lp.coeFn_smul k0 (speed c)] with s hs
  exact hs

/-- The model speed moment is `k0 ^ 2` times the physical one, on any part of the depth. -/
theorem speedMoment_model (S : Set ℝ) :
    ∫ s in S, (1 - s) * speed (modelCoefficients k0 c) s ^ 2 ∂unitMeasure =
      k0 ^ 2 * ∫ s in S, (1 - s) * speed c s ^ 2 ∂unitMeasure := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (s := S) (speed_model_coe k0 c)] with s hs
  rw [hs]
  ring

include hk0 in
/-- The model speed mass is `k0` times the physical one. -/
theorem speedMass_model :
    ∫ s, |speed (modelCoefficients k0 c) s| * Real.sqrt (1 - s) ∂unitMeasure =
      k0 * ∫ s, |speed c s| * Real.sqrt (1 - s) ∂unitMeasure := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [speed_model_coe k0 c] with s hs
  rw [hs, abs_mul, abs_of_pos hk0]
  ring

/-- **The layer at the model point.** Physical profile facts, with the carry and the lift kernel
at wavenumber `k0 q`, give the layer premise of the model coefficients at the model words. -/
theorem layerAt_model (w : LayerWords)
    (weight : ‖layerWeight p c‖ ^ 2 ≤ w.weight)
    (carry : ‖physicalCarry p k0 k c‖ ^ 2 ≤ w.carry)
    (cross : |inner ℝ (layerWeight p c) (physicalCarry p k0 k c)| ≤ w.cross)
    (speedWord : ∫ s, (1 - s) * speed c s ^ 2 ∂unitMeasure ≤ w.speed)
    (speedFar : ∫ s in Icc 0 w.level, (1 - s) * speed c s ^ 2 ∂unitMeasure ≤ w.speedFar)
    (shearWord : ∫ s, (1 - s) ^ 3 * shear c s ^ 2 ∂unitMeasure ≤ w.shear)
    (shearFar : ∫ s in Icc 0 w.level, (1 - s) ^ 3 * shear c s ^ 2 ∂unitMeasure ≤ w.shearFar)
    (massWord : ∫ s, |speed c s| * Real.sqrt (1 - s) ∂unitMeasure ≤ w.mass)
    (liftWord : Real.sqrt (‖(lift c).1.1 - ((k0 * waveNumber k) ^ 2 * p.1.depth) • Kstar (lift c).2.2‖ ^ 2 +
        ‖(lift c).1.2 + ((k0 * waveNumber k) ^ 2 * p.1.depth) • Kstar (lift c).2.1‖ ^ 2) ≤ w.lift)
    (surfaceWord : |surface c| ≤ w.surface) :
    LayerAt (scaledPoint p k0 hk0) k (modelCoefficients k0 c) (modelWords k0 w) where
  weightBound := by
    rw [layerWeight_model, norm_smul, Real.norm_eq_abs, abs_of_pos hk0, mul_pow]
    exact mul_le_mul_of_nonneg_left weight (sq_nonneg _)
  carryBound := by
    rw [layerCarry_model, norm_smul, Real.norm_eq_abs, abs_of_pos hk0, mul_pow]
    exact mul_le_mul_of_nonneg_left carry (sq_nonneg _)
  crossBound := by
    rw [layerWeight_model, layerCarry_model, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k0 * k0), ← sq]
    exact mul_le_mul_of_nonneg_left cross (sq_nonneg _)
  speedBound := by
    have whole := speedMoment_model k0 c univ
    simp only [Measure.restrict_univ] at whole
    change ∫ s, (1 - s) * speed (modelCoefficients k0 c) s ^ 2 ∂unitMeasure ≤ k0 ^ 2 * w.speed
    rw [whole]
    exact mul_le_mul_of_nonneg_left speedWord (sq_nonneg _)
  speedFarBound := by
    change ∫ s in Icc 0 w.level, (1 - s) * speed (modelCoefficients k0 c) s ^ 2 ∂unitMeasure ≤
      k0 ^ 2 * w.speedFar
    rw [speedMoment_model]
    exact mul_le_mul_of_nonneg_left speedFar (sq_nonneg _)
  shearBound := shearWord
  shearFarBound := shearFar
  massBound := by
    change ∫ s, |speed (modelCoefficients k0 c) s| * Real.sqrt (1 - s) ∂unitMeasure ≤ k0 * w.mass
    rw [speedMass_model k0 hk0]
    exact mul_le_mul_of_nonneg_left massWord hk0.le
  liftBound := by
    change liftNorm (scaledPoint p k0 hk0) k ((lift c).1, (k0 • (lift c).2.1, k0 • (lift c).2.2)) ≤ _
    rw [liftNorm_scaled]
    exact liftWord
  surfaceBound := by
    change |k0 * surface c| ≤ k0 * w.surface
    rw [abs_mul, abs_of_pos hk0]
    exact mul_le_mul_of_nonneg_left surfaceWord hk0.le

end Scaled

/-! ### The cell statement -/

/-- **The allowance word of a decoded cell** (`driftAllowance_le_of_rows`). The coefficients of
mode `m` are below the layer words almost everywhere on the cell, the readers of the decoded
reference are below their mean-square moments, and the rows hold: the drift allowance of the
cell is below the word, in the form `allowed` of `drift_height_history` consumes. -/
theorem driftAllowance_le_of_rows (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    (cf : ℝ → DriftCoefficients) (w : LayerWords) (M : ReaderMoments) (r : AllowanceRoots)
    {allowance : ℝ}
    (layer : ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)),
      LayerAt (point c hc) (frequency m) (cf t) w)
    (below : ReadersBelow (point c hc) (frequency m) start (start + (c.duration : ℝ)) w.level
      (form c hc m start) M)
    (rows : AllowanceRows (point c hc) (frequency m) (c.duration : ℝ) w M r allowance) :
    driftAllowance c hc m start cf ≤ allowance := by
  have ordered : start < start + (c.duration : ℝ) :=
    lt_add_of_pos_right start (by exact_mod_cast hc.2)
  obtain ⟨t0, layer0⟩ := layer_somewhere _ _ ordered layer
  obtain ⟨_, _, cross, _, _, _, _, mass, lift, surface⟩ := layer0.nonneg
  have bound := referenceAllowance_le _ _ ordered cf (form c hc m start) (form_continuous c hc m start)
    w layer M below
  rw [add_sub_cancel_left] at bound
  exact bound.trans (cellAllowance_le_of_rows _ _ cross mass lift surface rows)

/-- **All three modes of a cell.** The along-wind modes carry rows; the crosswind mode `(0, 2)`
has no allowance, so any nonnegative word bounds it. -/
theorem allowed_of_rows (c : CellData) (hc : c.Valid) (start : ℝ)
    (cf : Fin 3 → ℝ → DriftCoefficients) (w : Fin 3 → LayerWords) (M : Fin 3 → ReaderMoments)
    (r : Fin 3 → AllowanceRoots) (allowance : Fin 3 → ℝ)
    (layer : ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)),
      LayerAt (point c hc) (frequency m) (cf m t) (w m))
    (below : ∀ m, m ≠ 1 → ReadersBelow (point c hc) (frequency m) start
      (start + (c.duration : ℝ)) (w m).level (form c hc m start) (M m))
    (rows : ∀ m, m ≠ 1 → AllowanceRows (point c hc) (frequency m) (c.duration : ℝ) (w m) (M m)
      (r m) (allowance m))
    (crosswind : 0 ≤ allowance 1) :
    ∀ m, driftAllowance c hc m start (cf m) ≤ allowance m := by
  intro m
  by_cases along : m = 1
  · subst along
    rw [driftAllowance_crosswind c hc 1 start (cf 1) frequency_one_crosswind]
    exact crosswind
  · exact driftAllowance_le_of_rows c hc m start (cf m) (w m) (M m) (r m) (layer m along)
      (below m along) (rows m along)

end

end Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows

/-! Axiom pins. -/

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.integral_le_sqrt_duration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.integral_le_sqrt_duration

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.integral_mul_le_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.integral_mul_le_sqrt

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.ReaderMoments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.ReaderMoments

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.ReadersBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.ReadersBelow

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.cellAllowance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.cellAllowance

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.layer_somewhere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.layer_somewhere

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.referenceAllowance_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.referenceAllowance_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.layer_ae_of_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.layer_ae_of_monotone

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.AllowanceRoots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.AllowanceRoots

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.AllowanceRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.AllowanceRows

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.cellAllowance_le_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.cellAllowance_le_of_rows

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.modelCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.modelCoefficients

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.modelWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.modelWords

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.layerWeight_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.layerWeight_model

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.physicalCarry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.physicalCarry

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.layerCarry_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.layerCarry_model

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.speedMoment_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.speedMoment_model

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.speedMass_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.speedMass_model

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.layerAt_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.layerAt_model

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.driftAllowance_le_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.driftAllowance_le_of_rows

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.allowed_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows.allowed_of_rows
