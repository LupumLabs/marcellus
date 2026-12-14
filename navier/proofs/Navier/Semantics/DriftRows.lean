import Navier.Semantics.DriftPort

/-! Kernel rows for one drift cell.

Each rate of `DriftPort` is bounded by a word through a polynomial inequality on exact words:
`α = k.wavevector 0`, `q ^ 2 = waveSquare k`, the parameters `h, ρ, μ` of the point and the
restoring weight `R`. Square roots and `tanh` enter only through checks by squaring and through
upper words:
* main, closed form: `(4 - 3.141592) α ^ 2 τ ^ 2 t1 ^ 2 ≤ 4 · 3.141592 e1 μ ρ κm` at the step
  moment of stress `τ` read at `t1` (`mainRate_le_of_check`);
* jet: `α ^ 2 h T J ^ 2 ≤ κJ ^ 2 q ^ 2`, with `T ≥ q tanh (q h)`; `q ^ 2 ≤ T ^ 2` gives such a
  word through `tanh ≤ 1`;
* lift: `α ^ 2 ρ h C ^ 2 ≤ 4 κC ^ 2 q ^ 2 R`;
* surface: `μ ^ 2 α ^ 4 q ^ 2 s ^ 4 ≤ 64 e2 ^ 2 R ^ 2 κs ^ 2`;
* curvature: `e1 (θ + 1) μ (q ^ 2) ^ 2 h ^ 2 ≤ 2 θ ρ κc`.
Profile functionals enter as upper premise words `J ≥ ‖jetKernel‖`, `C ≥ liftNorm`,
`s ≥ |U_s|`; the moment enters through the step row of `mainRate_le_of_check`, or the whole main
term through a supplied `MainBound`. The rows `small`, `split`, `rate`, `range` and `growth` then
give the tube's rate hypotheses at a constant rate and the growth factor of the cell. -/

namespace Navier.Semantics.DriftRows

open Set Filter MeasureTheory FreeSurfaceVertical FreeSurfaceCellCertificate
open FreeSurfaceModeFamily FreeSurfaceModeStateSpace FreeSurfaceModeSharpTrace
open FreeSurfaceModeDissipativePort FreeSurfaceModePortStability DriftLoad DriftShearNative DriftPort
open FreeSurfaceHilbertTimeRegularization (timeMeasure)

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-! ### One rate, one row -/

section Rows

variable (p : Point) (k : Frequency)

private theorem trace_pos : 0 < waveNumber k * Real.tanh (waveNumber k * p.1.depth) := by
  have := sharpTraceConstant_pos p k
  unfold sharpTraceConstant at this
  exact (div_pos_iff_of_pos_right p.2.density).1 this

/-- The deep-water upper word for `q tanh (q h)`: any `T ≥ 0` with `q ^ 2 ≤ T ^ 2`. -/
theorem waveTrace_le_of_check {T : ℝ} (nonnegative : 0 ≤ T) (check : waveSquare k ≤ T ^ 2) :
    waveNumber k * Real.tanh (waveNumber k * p.1.depth) ≤ T := by
  have q := waveNumber_pos k
  have tanh := Real.tanh_lt_one (waveNumber k * p.1.depth)
  have root : waveNumber k ≤ T := by
    rw [waveNumber, ← Real.sqrt_sq nonnegative]
    exact Real.sqrt_le_sqrt check
  nlinarith

/-- The jet row. `T` is an upper word for `q tanh (q h)`. -/
theorem jetRate_le_of_check {T J κ : ℝ}
    (trace : waveNumber k * Real.tanh (waveNumber k * p.1.depth) ≤ T) (rate : 0 ≤ κ)
    (check : windWave k ^ 2 * p.1.depth * T * J ^ 2 ≤ κ ^ 2 * waveSquare k) :
    jetRate p k J ≤ κ := by
  have q := waveNumber_pos k
  have h := p.2.depth
  have t0 := trace_pos p k
  set A := |windWave k| * Real.sqrt (p.1.depth * (waveNumber k * Real.tanh (waveNumber k * p.1.depth))) /
    waveNumber k with hA
  have A0 : 0 ≤ A := by positivity
  change A * J ≤ κ
  rcases le_or_gt J 0 with negative | positive
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos A0 negative]
  · apply (sq_le_sq₀ (mul_nonneg A0 positive.le) rate).1
    have root : Real.sqrt (p.1.depth * (waveNumber k * Real.tanh (waveNumber k * p.1.depth))) ^ 2 =
        p.1.depth * (waveNumber k * Real.tanh (waveNumber k * p.1.depth)) :=
      Real.sq_sqrt (by positivity)
    have square : (A * J) ^ 2 = windWave k ^ 2 * p.1.depth * J ^ 2 *
        (waveNumber k * Real.tanh (waveNumber k * p.1.depth)) / waveSquare k := by
      rw [hA, mul_pow, div_pow, mul_pow, sq_abs, root, waveNumber_sq]
      ring
    have upper := mul_le_mul_of_nonneg_left trace
      (by positivity : 0 ≤ windWave k ^ 2 * p.1.depth * J ^ 2)
    rw [square, div_le_iff₀ (waveSquare_pos k)]
    nlinarith

/-- The lift row. -/
theorem liftRate_le_of_check {C κ : ℝ} (rate : 0 ≤ κ)
    (check : windWave k ^ 2 * p.1.density * p.1.depth * C ^ 2 ≤
      4 * κ ^ 2 * waveSquare k * restoringWeight p k) :
    liftRate p k C ≤ κ := by
  have q := waveNumber_pos k
  have h := p.2.depth
  have ρ := p.2.density
  have R := restoringWeight_pos p k
  set A := |windWave k| * Real.sqrt (p.1.density * p.1.depth / restoringWeight p k) /
    (2 * waveNumber k) with hA
  have A0 : 0 ≤ A := by positivity
  change A * C ≤ κ
  rcases le_or_gt C 0 with negative | positive
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos A0 negative]
  · apply (sq_le_sq₀ (mul_nonneg A0 positive.le) rate).1
    have root : Real.sqrt (p.1.density * p.1.depth / restoringWeight p k) ^ 2 =
        p.1.density * p.1.depth / restoringWeight p k := Real.sq_sqrt (by positivity)
    have square : (A * C) ^ 2 = windWave k ^ 2 * p.1.density * p.1.depth * C ^ 2 /
        (4 * waveSquare k * restoringWeight p k) := by
      rw [hA, mul_pow, div_pow, mul_pow, mul_pow, sq_abs, root, waveNumber_sq]
      field_simp
      ring
    have wave := waveSquare_pos k
    rw [square, div_le_iff₀ (by positivity)]
    linarith

/-- The surface row. -/
theorem surfaceRate_le_of_check {e2 s κ : ℝ} (share : 0 < e2) (rate : 0 ≤ κ)
    (check : p.1.viscosity ^ 2 * windWave k ^ 4 * waveSquare k * s ^ 4 ≤
      64 * e2 ^ 2 * restoringWeight p k ^ 2 * κ ^ 2) :
    surfaceRate p k e2 s ≤ κ := by
  have q := waveNumber_pos k
  have μ := p.2.viscosity
  have R := restoringWeight_pos p k
  apply (sq_le_sq₀ (by unfold surfaceRate; positivity) rate).1
  have square : surfaceRate p k e2 s ^ 2 = p.1.viscosity ^ 2 * windWave k ^ 4 * waveSquare k *
      s ^ 4 / (64 * e2 ^ 2 * restoringWeight p k ^ 2) := by
    unfold surfaceRate
    rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, waveNumber_sq]
    ring
  rw [square, div_le_iff₀ (by positivity)]
  linarith

/-- The curvature row: the second part of the main rate. -/
theorem curvature_le_of_check {e1 θ κ : ℝ} (split : 0 < θ)
    (check : e1 * (θ + 1) * p.1.viscosity * waveSquare k ^ 2 * p.1.depth ^ 2 ≤
      2 * θ * p.1.density * κ) :
    e1 * (1 + 1 / θ) * kinematic p * waveNumber k ^ 4 * p.1.depth ^ 2 / 2 ≤ κ := by
  have ρ := p.2.density
  have fourth : waveNumber k ^ 4 = waveSquare k ^ 2 := by rw [← waveNumber_sq]; ring
  have rewrite : e1 * (1 + 1 / θ) * kinematic p * waveNumber k ^ 4 * p.1.depth ^ 2 / 2 =
      e1 * (θ + 1) * p.1.viscosity * waveSquare k ^ 2 * p.1.depth ^ 2 /
        (2 * θ * p.1.density) := by
    unfold kinematic
    rw [fourth]
    field_simp
  rw [rewrite, div_le_iff₀ (by positivity)]
  linarith

/-- The main word of the step row is nonnegative. -/
theorem mainWord_nonneg {e1 τ t kMain : ℝ} (weight : 0 < e1)
    (check : (4 - 3.141592) * windWave k ^ 2 * τ ^ 2 * t ^ 2 ≤
      4 * 3.141592 * e1 * p.1.viscosity * p.1.density * kMain) : 0 ≤ kMain := by
  have μ := p.2.viscosity
  have ρ := p.2.density
  have left : 0 ≤ (4 - 3.141592) * windWave k ^ 2 * τ ^ 2 * t ^ 2 := by positivity
  have positive : 0 < 4 * 3.141592 * e1 * p.1.viscosity * p.1.density := by positivity
  nlinarith

/-- The curvature word is nonnegative. -/
theorem curvatureWord_nonneg {e1 θ κ : ℝ} (weight : 0 < e1) (split : 0 < θ)
    (check : e1 * (θ + 1) * p.1.viscosity * waveSquare k ^ 2 * p.1.depth ^ 2 ≤
      2 * θ * p.1.density * κ) : 0 ≤ κ := by
  have μ := p.2.viscosity
  have ρ := p.2.density
  have left : 0 ≤ e1 * (θ + 1) * p.1.viscosity * waveSquare k ^ 2 * p.1.depth ^ 2 := by positivity
  have positive : 0 < 2 * θ * p.1.density := by positivity
  nlinarith

end Rows

/-! ### The growth of a cell -/

/-- A constant rate checked by `range` and `growth` bounds the factor over any part of a cell of
duration `D`. -/
theorem cell_growth_of_checks {a b D κ g : ℝ} (duration : b - a = D) (rate : 0 ≤ κ)
    (range : κ * D ≤ 1) (growth : 1 + κ * D + (κ * D) ^ 2 ≤ g) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → Real.exp (∫ _ in s..t, κ) ≤ g := by
  intro s hs t ht order
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have elapsed : (t - s) * κ ≤ κ * D := by nlinarith [hs.1, ht.2]
  have product : 0 ≤ κ * D := mul_nonneg rate (by nlinarith [hs.1, hs.2, ht.2])
  exact (Real.exp_le_exp.mpr elapsed).trans ((exp_le_quadratic product range).trans growth)

/-! ### What a checked cell gives the tube -/

/-- What one checked cell gives the tube: on every history the drift load is a dissipative port
with share `ε ≤ 1 / 2` at the constant rate `κ ≥ 0`, and the growth factor over any part of the
cell is at most `g`. -/
structure CellPort (p : Point) (k : Frequency) (c : ℝ → DriftCoefficients) (a b ε κ g : ℝ) :
    Prop where
  port : ∀ e : ℝ → W p k,
    DissipativePortBound p k (fun t => driftLoad p k (c t) (e t)) e ε (fun _ => κ) a b
  half : ε ≤ 1 / 2
  rate : 0 ≤ κ
  growth : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → Real.exp (∫ _ in s..t, κ) ≤ g

/-- The constant rate of a cell is integrable. -/
theorem CellPort.integrable {p : Point} {k : Frequency} {c : ℝ → DriftCoefficients}
    {a b ε κ g : ℝ} (_ : CellPort p k c a b ε κ g) :
    Integrable (fun _ : ℝ => κ) (timeMeasure a b) :=
  (continuousOn_const : ContinuousOn (fun _ : ℝ => κ) (Icc a b)).integrableOn_Icc

/-- The residual coefficient of a checked cell is at most one. -/
theorem CellPort.coefficient {p : Point} {k : Frequency} {c : ℝ → DriftCoefficients}
    {a b ε κ g : ℝ} (cell : CellPort p k c a b ε κ g) : 1 / (2 * (1 - ε)) ≤ 1 := by
  have half := cell.half
  rw [div_le_one (by linarith)]
  linarith

/-- Crosswind: with no along-wind wavenumber the drift load is a port at share and rate zero. -/
theorem crosswind_port (p : Point) (k : Frequency) (crosswind : k.wavevector 0 = 0)
    {a b : ℝ} (c : ℝ → DriftCoefficients) (e : ℝ → W p k) :
    DissipativePortBound p k (fun t => driftLoad p k (c t) (e t)) e 0 (fun _ => 0) a b := by
  unfold DissipativePortBound
  refine ae_of_all _ fun t => ?_
  rw [driftLoad_crosswind p k crosswind]
  simp

/-- Crosswind: the cell rows `range` and `growth` at any rate `κ ≥ 0` give a checked cell with
share zero. -/
theorem crosswind_cellPort (p : Point) (k : Frequency) (crosswind : k.wavevector 0 = 0)
    {a b D κ g : ℝ} (c : ℝ → DriftCoefficients) (duration : b - a = D) (rate : 0 ≤ κ)
    (range : κ * D ≤ 1) (growth : 1 + κ * D + (κ * D) ^ 2 ≤ g) : CellPort p k c a b 0 κ g where
  port e := dissipative_rate_mono p k (crosswind_port p k crosswind c e) (ae_of_all _ fun _ => rate)
  half := by norm_num
  rate := rate
  growth := cell_growth_of_checks duration rate range growth

/-! ### The closed-form route -/

/-- The kernel rows of one drift cell on the closed-form route, at the point `p` and the mode
`k`, for a cell of duration `D` whose moment is read at `t1`: the step row `main` at stress `τ`,
the four small rows with the trace word `T` and the profile words `J, C, s`, then `small`,
`split`, `rate`, `range` and `growth`. -/
structure StepRows (p : Point) (k : Frequency)
    (e1 e2 θ τ t1 D T J C s kMain kCurve kJet kLift kSurface kSmall κ g : ℝ) : Prop where
  weight : 0 < e1
  ratio : 0 < θ
  share : 0 < e2
  main : (4 - 3.141592) * windWave k ^ 2 * τ ^ 2 * t1 ^ 2 ≤
    4 * 3.141592 * e1 * p.1.viscosity * p.1.density * kMain
  curvature : e1 * (θ + 1) * p.1.viscosity * waveSquare k ^ 2 * p.1.depth ^ 2 ≤
    2 * θ * p.1.density * kCurve
  traceWord : 0 ≤ T
  trace : waveSquare k ≤ T ^ 2
  jetWord : 0 ≤ kJet
  jet : windWave k ^ 2 * p.1.depth * T * J ^ 2 ≤ kJet ^ 2 * waveSquare k
  liftWord : 0 ≤ kLift
  lift : windWave k ^ 2 * p.1.density * p.1.depth * C ^ 2 ≤
    4 * kLift ^ 2 * waveSquare k * restoringWeight p k
  surfaceWord : 0 ≤ kSurface
  surface : p.1.viscosity ^ 2 * windWave k ^ 4 * waveSquare k * s ^ 4 ≤
    64 * e2 ^ 2 * restoringWeight p k ^ 2 * kSurface ^ 2
  small : kCurve + kJet + kLift + kSurface ≤ kSmall
  split : e1 * (1 + θ) + e2 ≤ 1 / 2
  rate : kMain + kSmall ≤ κ
  range : κ * D ≤ 1
  growth : 1 + κ * D + (κ * D) ^ 2 ≤ g

section Step

variable {p : Point} {k : Frequency}
variable {e1 e2 θ τ t1 D T J C s kMain kCurve kJet kLift kSurface kSmall κ g : ℝ}

/-- The rate word of the closed-form rows is nonnegative. -/
theorem StepRows.rate_nonneg
    (rows : StepRows p k e1 e2 θ τ t1 D T J C s kMain kCurve kJet kLift kSurface kSmall κ g) :
    0 ≤ κ := by
  have := mainWord_nonneg p k rows.weight rows.main
  have := curvatureWord_nonneg p k rows.weight rows.ratio rows.curvature
  linarith [rows.jetWord, rows.liftWord, rows.surfaceWord, rows.small, rows.rate]

/-- The closed-form rows bound the four rates at the words by the rate word. -/
theorem StepRows.cellRate_le
    (rows : StepRows p k e1 e2 θ τ t1 D T J C s kMain kCurve kJet kLift kSurface kSmall κ g) :
    cellRate p k e1 e2 θ (DriftShearBound.stepMoment (τ / p.1.viscosity) (kinematic p) t1)
      J C s ≤ κ := by
  have main := mainRate_le_of_check p k rows.weight rfl rows.main (θ := θ)
  have curve := curvature_le_of_check p k rows.ratio rows.curvature
  have jet := jetRate_le_of_check p k (waveTrace_le_of_check p k rows.traceWord rows.trace)
    rows.jetWord rows.jet
  have lift := liftRate_le_of_check p k rows.liftWord rows.lift
  have surface := surfaceRate_le_of_check p k rows.share rows.surfaceWord rows.surface
  unfold cellRate
  linarith [rows.small, rows.rate]

end Step

/-- The cell on the closed-form route. With the speed, moment, kernel and surface premises
almost everywhere on the cell, the rows give the hypotheses of `drift_height_tube` at the
constant rate `κ`: it dominates the drift rate, is integrable and nonnegative, the share is
below one with residual coefficient at most one, and the growth factor is at most `g`. -/
theorem drift_cell_of_checks (p : Point) (k : Frequency)
    {a b e1 e2 θ τ t1 D T J C s kMain kCurve kJet kLift kSurface kSmall κ g : ℝ}
    {c : ℝ → DriftCoefficients} {u : ℝ → ℝ → ℝ} (duration : b - a = D)
    (rows : StepRows p k e1 e2 θ τ t1 D T J C s kMain kCurve kJet kLift kSurface kSmall κ g)
    (moment : ∀ᵐ t ∂timeMeasure a b, nativeMoment p.1.depth (u t) ≤
      DriftShearBound.stepMoment (τ / p.1.viscosity) (kinematic p) t1)
    (jetWord : ∀ᵐ t ∂timeMeasure a b, ‖jetKernel p k (jet (c t))‖ ≤ J)
    (liftWord : ∀ᵐ t ∂timeMeasure a b, liftNorm p k (lift (c t)) ≤ C)
    (surfaceWord : ∀ᵐ t ∂timeMeasure a b, |surface (c t)| ≤ s) :
    (∀ᵐ t ∂timeMeasure a b, driftRate p k e1 e2 θ (c t) (u t) ≤ κ) ∧
      Integrable (fun _ : ℝ => κ) (timeMeasure a b) ∧ 0 ≤ κ ∧
      e1 * (1 + θ) + e2 < 1 ∧ 1 / (2 * (1 - (e1 * (1 + θ) + e2))) ≤ 1 ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → Real.exp (∫ _ in s..t, κ) ≤ g := by
  have rate := rows.rate_nonneg
  refine ⟨?_, (continuousOn_const : ContinuousOn (fun _ : ℝ => κ) (Icc a b)).integrableOn_Icc,
    rate, by linarith [rows.split], ?_,
    cell_growth_of_checks duration rate rows.range rows.growth⟩
  · filter_upwards [moment, jetWord, liftWord, surfaceWord] with t hM hJ hC hs
    exact (cellRate_mono p k rows.weight rows.share hM hJ hC hs).trans rows.cellRate_le
  · rw [div_le_one (by linarith [rows.split])]
    linarith [rows.split]

/-- The closed-form route as a checked cell, given the speed premise of P1. -/
theorem drift_cellPort_of_checks (p : Point) (k : Frequency)
    {a b e1 e2 θ τ t1 D T J C s kMain kCurve kJet kLift kSurface kSmall κ g : ℝ}
    {c : ℝ → DriftCoefficients} {u : ℝ → ℝ → ℝ} (duration : b - a = D)
    (rows : StepRows p k e1 e2 θ τ t1 D T J C s kMain kCurve kJet kLift kSurface kSmall κ g)
    (profile : ∀ᵐ t ∂timeMeasure a b, SpeedOf p (shear (c t)) (u t))
    (moment : ∀ᵐ t ∂timeMeasure a b, nativeMoment p.1.depth (u t) ≤
      DriftShearBound.stepMoment (τ / p.1.viscosity) (kinematic p) t1)
    (jetWord : ∀ᵐ t ∂timeMeasure a b, ‖jetKernel p k (jet (c t))‖ ≤ J)
    (liftWord : ∀ᵐ t ∂timeMeasure a b, liftNorm p k (lift (c t)) ≤ C)
    (surfaceWord : ∀ᵐ t ∂timeMeasure a b, |surface (c t)| ≤ s) :
    CellPort p k c a b (e1 * (1 + θ) + e2) κ g := by
  obtain ⟨larger, -, -, -, -, growth⟩ :=
    drift_cell_of_checks p k duration rows moment jetWord liftWord surfaceWord
  exact ⟨fun _ => dissipative_rate_mono p k
      (drift_port_bound p k rows.weight rows.ratio rows.share profile) larger,
    rows.split, rows.rate_nonneg, growth⟩

/-! ### The route with a supplied main bound -/

/-- The kernel rows of one drift cell with a supplied main bound of share `ε` and coefficient
`K` on the poloidal kinetic energy: the three small rows with the trace word `T` and the profile
words `J, C, s`, then `small`, `split`, `rate`, `range` and `growth`. -/
structure SuppliedRows (p : Point) (k : Frequency)
    (ε e2 K D T J C s kJet kLift kSurface kSmall κ g : ℝ) : Prop where
  fraction : 0 ≤ ε
  share : 0 < e2
  main : 0 ≤ K
  traceWord : 0 ≤ T
  trace : waveSquare k ≤ T ^ 2
  jetWord : 0 ≤ kJet
  jet : windWave k ^ 2 * p.1.depth * T * J ^ 2 ≤ kJet ^ 2 * waveSquare k
  liftWord : 0 ≤ kLift
  lift : windWave k ^ 2 * p.1.density * p.1.depth * C ^ 2 ≤
    4 * kLift ^ 2 * waveSquare k * restoringWeight p k
  surfaceWord : 0 ≤ kSurface
  surface : p.1.viscosity ^ 2 * windWave k ^ 4 * waveSquare k * s ^ 4 ≤
    64 * e2 ^ 2 * restoringWeight p k ^ 2 * kSurface ^ 2
  small : kJet + kLift + kSurface ≤ kSmall
  split : ε + e2 ≤ 1 / 2
  rate : K / 2 + kSmall ≤ κ
  range : κ * D ≤ 1
  growth : 1 + κ * D + (κ * D) ^ 2 ≤ g

section Supplied

variable {p : Point} {k : Frequency} {ε e2 K D T J C s kJet kLift kSurface kSmall κ g : ℝ}

/-- The rate word of the supplied rows is nonnegative. -/
theorem SuppliedRows.rate_nonneg
    (rows : SuppliedRows p k ε e2 K D T J C s kJet kLift kSurface kSmall κ g) : 0 ≤ κ := by
  linarith [rows.main, rows.jetWord, rows.liftWord, rows.surfaceWord, rows.small, rows.rate]

/-- The supplied rows bound the supplied rate at the words by the rate word. -/
theorem SuppliedRows.suppliedCellRate_le
    (rows : SuppliedRows p k ε e2 K D T J C s kJet kLift kSurface kSmall κ g) :
    suppliedCellRate p k e2 K J C s ≤ κ := by
  have jet := jetRate_le_of_check p k (waveTrace_le_of_check p k rows.traceWord rows.trace)
    rows.jetWord rows.jet
  have lift := liftRate_le_of_check p k rows.liftWord rows.lift
  have surface := surfaceRate_le_of_check p k rows.share rows.surfaceWord rows.surface
  unfold suppliedCellRate
  linarith [rows.small, rows.rate]

end Supplied

/-- The cell with a supplied main bound. With the kernel and surface premises almost everywhere
on the cell, the rows give the hypotheses of `drift_height_tube_of_main` at the constant rate
`κ`: it dominates the supplied rate, is integrable and nonnegative, the share is below one with
residual coefficient at most one, and the growth factor is at most `g`. -/
theorem supplied_cell_of_checks (p : Point) (k : Frequency)
    {a b ε e2 K D T J C s kJet kLift kSurface kSmall κ g : ℝ} {c : ℝ → DriftCoefficients}
    (duration : b - a = D)
    (rows : SuppliedRows p k ε e2 K D T J C s kJet kLift kSurface kSmall κ g)
    (jetWord : ∀ᵐ t ∂timeMeasure a b, ‖jetKernel p k (jet (c t))‖ ≤ J)
    (liftWord : ∀ᵐ t ∂timeMeasure a b, liftNorm p k (lift (c t)) ≤ C)
    (surfaceWord : ∀ᵐ t ∂timeMeasure a b, |surface (c t)| ≤ s) :
    (∀ᵐ t ∂timeMeasure a b, suppliedRate p k e2 K (c t) ≤ κ) ∧
      Integrable (fun _ : ℝ => κ) (timeMeasure a b) ∧ 0 ≤ κ ∧
      ε + e2 < 1 ∧ 1 / (2 * (1 - (ε + e2))) ≤ 1 ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → Real.exp (∫ _ in s..t, κ) ≤ g := by
  have rate := rows.rate_nonneg
  refine ⟨?_, (continuousOn_const : ContinuousOn (fun _ : ℝ => κ) (Icc a b)).integrableOn_Icc,
    rate, by linarith [rows.split], ?_,
    cell_growth_of_checks duration rate rows.range rows.growth⟩
  · filter_upwards [jetWord, liftWord, surfaceWord] with t hJ hC hs
    exact (suppliedCellRate_mono p k rows.share le_rfl hJ hC hs).trans rows.suppliedCellRate_le
  · rw [div_le_one (by linarith [rows.split])]
    linarith [rows.split]

/-- The route with a supplied main bound as a checked cell. -/
theorem supplied_cellPort_of_checks (p : Point) (k : Frequency)
    {a b ε e2 K D T J C s kJet kLift kSurface kSmall κ g : ℝ} {c : ℝ → DriftCoefficients}
    (duration : b - a = D)
    (rows : SuppliedRows p k ε e2 K D T J C s kJet kLift kSurface kSmall κ g)
    (main : ∀ᵐ t ∂timeMeasure a b, MainBound p k (shear (c t)) ε K)
    (jetWord : ∀ᵐ t ∂timeMeasure a b, ‖jetKernel p k (jet (c t))‖ ≤ J)
    (liftWord : ∀ᵐ t ∂timeMeasure a b, liftNorm p k (lift (c t)) ≤ C)
    (surfaceWord : ∀ᵐ t ∂timeMeasure a b, |surface (c t)| ≤ s) :
    CellPort p k c a b (ε + e2) κ g :=
  ⟨fun _ => dissipative_rate_mono p k
      (drift_port_bound_word_of_main p k rows.fraction rows.share rows.main main jetWord liftWord
        surfaceWord) (ae_of_all _ fun _ => rows.suppliedCellRate_le),
    rows.split, rows.rate_nonneg, cell_growth_of_checks duration rows.rate_nonneg rows.range rows.growth⟩

end

end Navier.Semantics.DriftRows

/-! Axiom pins. -/

/-- info: 'Navier.Semantics.DriftRows.waveTrace_le_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRows.waveTrace_le_of_check

/-- info: 'Navier.Semantics.DriftRows.jetRate_le_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRows.jetRate_le_of_check

/-- info: 'Navier.Semantics.DriftRows.liftRate_le_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRows.liftRate_le_of_check

/-- info: 'Navier.Semantics.DriftRows.surfaceRate_le_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRows.surfaceRate_le_of_check

/-- info: 'Navier.Semantics.DriftRows.curvature_le_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRows.curvature_le_of_check

/-- info: 'Navier.Semantics.DriftRows.mainWord_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRows.mainWord_nonneg

/-- info: 'Navier.Semantics.DriftRows.curvatureWord_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRows.curvatureWord_nonneg

/-- info: 'Navier.Semantics.DriftRows.cell_growth_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRows.cell_growth_of_checks

/-- info: 'Navier.Semantics.DriftRows.CellPort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRows.CellPort

/-- info: 'Navier.Semantics.DriftRows.CellPort.integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRows.CellPort.integrable

/-- info: 'Navier.Semantics.DriftRows.CellPort.coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRows.CellPort.coefficient

/-- info: 'Navier.Semantics.DriftRows.crosswind_port' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRows.crosswind_port

/-- info: 'Navier.Semantics.DriftRows.crosswind_cellPort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRows.crosswind_cellPort

/-- info: 'Navier.Semantics.DriftRows.StepRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRows.StepRows

/-- info: 'Navier.Semantics.DriftRows.StepRows.rate_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRows.StepRows.rate_nonneg

/-- info: 'Navier.Semantics.DriftRows.StepRows.cellRate_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRows.StepRows.cellRate_le

/-- info: 'Navier.Semantics.DriftRows.drift_cell_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRows.drift_cell_of_checks

/-- info: 'Navier.Semantics.DriftRows.drift_cellPort_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRows.drift_cellPort_of_checks

/-- info: 'Navier.Semantics.DriftRows.SuppliedRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRows.SuppliedRows

/-- info: 'Navier.Semantics.DriftRows.SuppliedRows.rate_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRows.SuppliedRows.rate_nonneg

/-- info: 'Navier.Semantics.DriftRows.SuppliedRows.suppliedCellRate_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRows.SuppliedRows.suppliedCellRate_le

/-- info: 'Navier.Semantics.DriftRows.supplied_cell_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRows.supplied_cell_of_checks

/-- info: 'Navier.Semantics.DriftRows.supplied_cellPort_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRows.supplied_cellPort_of_checks
