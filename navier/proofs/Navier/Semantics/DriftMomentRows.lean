import Navier.Semantics.DriftRows

/-! A supplied drift moment as the main input of the existing cell port. -/

namespace Navier.Semantics.DriftMomentRows

open Set Filter MeasureTheory FreeSurfaceVertical FreeSurfaceCellCertificate
open FreeSurfaceModeFamily FreeSurfaceModeSharpTrace
open FreeSurfaceModeDissipativePort DriftLoad DriftShearNative DriftPort DriftRows
open FreeSurfaceHilbertTimeRegularization (timeMeasure)

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The main rate check on a supplied moment. -/
theorem momentMain_iff (p : Point) (k : Frequency) {e1 Mb kMain : ℝ} (weight : 0 < e1) :
    windWave k ^ 2 * p.1.density * Mb ≤ 4 * e1 * p.1.viscosity * kMain ↔
      windWave k ^ 2 * Mb / (4 * e1 * kinematic p) ≤ kMain := by
  have μ := p.2.viscosity
  have ρ := p.2.density
  have rewrite : windWave k ^ 2 * Mb / (4 * e1 * kinematic p) =
      windWave k ^ 2 * p.1.density * Mb / (4 * e1 * p.1.viscosity) := by
    unfold kinematic
    field_simp
  rw [rewrite, div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- The mode rows with the main rate expressed using a moment upper word. -/
structure MomentModeRows (p : Point) (k : Frequency)
    (e1 e2 θ Mb T J C s kMain kCurve kJet kLift kSurface kSmall κ : ℝ) : Prop where
  weight : 0 < e1
  ratio : 0 < θ
  share : 0 < e2
  momentWord : 0 ≤ Mb
  main : windWave k ^ 2 * p.1.density * Mb ≤ 4 * e1 * p.1.viscosity * kMain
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

section Rates

variable {p : Point} {k : Frequency} {e1 e2 θ Mb T J C s kMain kCurve kJet kLift kSurface kSmall κ : ℝ}

theorem MomentModeRows.rate_nonneg
    (rows : MomentModeRows p k e1 e2 θ Mb T J C s kMain kCurve kJet kLift kSurface kSmall κ) :
    0 ≤ κ := by
  have ν : 0 < kinematic p := div_pos p.2.viscosity p.2.density
  have first := (momentMain_iff p k rows.weight).mp rows.main
  have main : 0 ≤ kMain := (by positivity [rows.weight, rows.momentWord] :
    0 ≤ windWave k ^ 2 * Mb / (4 * e1 * kinematic p)).trans first
  have curve := curvatureWord_nonneg p k rows.weight rows.ratio rows.curvature
  linarith [rows.jetWord, rows.liftWord, rows.surfaceWord, rows.small, rows.rate]

theorem MomentModeRows.cellRate_le
    (rows : MomentModeRows p k e1 e2 θ Mb T J C s kMain kCurve kJet kLift kSurface kSmall κ) :
    cellRate p k e1 e2 θ Mb J C s ≤ κ := by
  have main := (momentMain_iff p k rows.weight).mp rows.main
  have curve := curvature_le_of_check p k rows.ratio rows.curvature
  have jet := jetRate_le_of_check p k (waveTrace_le_of_check p k rows.traceWord rows.trace)
    rows.jetWord rows.jet
  have lift := liftRate_le_of_check p k rows.liftWord rows.lift
  have surface := surfaceRate_le_of_check p k rows.share rows.surfaceWord rows.surface
  unfold cellRate mainRate
  have main_eq : windWave k ^ 2 * Mb / (2 * e1 * kinematic p) / 2 =
      windWave k ^ 2 * Mb / (4 * e1 * kinematic p) := by ring
  linarith [rows.small, rows.rate]

end Rates

/-- Laminar step rows already supply the mode rows at their existing exact moment. -/
theorem _root_.Navier.Semantics.DriftRows.StepRows.toMomentModeRows {p : Point} {k : Frequency}
    {e1 e2 θ τ t1 D T J C s kMain kCurve kJet kLift kSurface kSmall κ g : ℝ}
    (rows : StepRows p k e1 e2 θ τ t1 D T J C s kMain kCurve kJet kLift kSurface kSmall κ g) :
    MomentModeRows p k e1 e2 θ (DriftShearBound.stepMoment (τ / p.1.viscosity) (kinematic p) t1)
      T J C s kMain kCurve kJet kLift kSurface kSmall κ where
  weight := rows.weight
  ratio := rows.ratio
  share := rows.share
  momentWord := by
    unfold DriftShearBound.stepMoment
    have := Real.pi_pos
    have : 0 ≤ 4 - Real.pi := by linarith [Real.pi_le_four]
    positivity
  main := by
    have row := DriftShearBound.shear_rate_of_check_d6 p.2.viscosity p.2.density rfl rfl
      rows.weight rows.main
    rw [momentMain_iff p k rows.weight]
    have coefficient : windWave k ^ 2 *
        DriftShearBound.stepMoment (τ / p.1.viscosity) (kinematic p) t1 /
        (4 * e1 * kinematic p) =
        windWave k ^ 2 * DriftShearBound.stepMoment (τ / p.1.viscosity) (kinematic p) t1 /
        (2 * e1 * kinematic p) / 2 := by ring
    rw [coefficient]
    unfold kinematic
    linarith
  curvature := rows.curvature
  traceWord := rows.traceWord
  trace := rows.trace
  jetWord := rows.jetWord
  jet := rows.jet
  liftWord := rows.liftWord
  lift := rows.lift
  surfaceWord := rows.surfaceWord
  surface := rows.surface
  small := rows.small
  split := rows.split
  rate := rows.rate

/-- The speed, measured moment, and independent profile words of one cell. -/
structure MomentCellPremise (p : Point) (k : Frequency) (c : ℝ → DriftCoefficients)
    (u : ℝ → ℝ → ℝ) (a b Mb J C s : ℝ) : Prop where
  speedWord : ∀ᵐ t ∂timeMeasure a b, SpeedOf p (shear (c t)) (u t)
  momentWord : ∀ᵐ t ∂timeMeasure a b, nativeMoment p.1.depth (u t) ≤ Mb
  jetWord : ∀ᵐ t ∂timeMeasure a b, ‖jetKernel p k (jet (c t))‖ ≤ J
  liftWord : ∀ᵐ t ∂timeMeasure a b, liftNorm p k (lift (c t)) ≤ C
  surfaceWord : ∀ᵐ t ∂timeMeasure a b, |surface (c t)| ≤ s

/-- The mode rows give the exact exponential growth word expected by the history. -/
theorem moment_cellPort_exp (p : Point) (k : Frequency)
    {a b e1 e2 θ Mb T J C s kMain kCurve kJet kLift kSurface kSmall κ : ℝ}
    {c : ℝ → DriftCoefficients} {u : ℝ → ℝ → ℝ}
    (rows : MomentModeRows p k e1 e2 θ Mb T J C s kMain kCurve kJet kLift kSurface kSmall κ)
    (premise : MomentCellPremise p k c u a b Mb J C s) :
    CellPort p k c a b (e1 * (1 + θ) + e2) κ (Real.exp (κ * (b - a))) where
  port e := dissipative_rate_mono p k
    (drift_port_bound_word p k (e := e) rows.weight rows.ratio rows.share premise.speedWord
      premise.momentWord premise.jetWord premise.liftWord premise.surfaceWord)
    (ae_of_all _ fun _ => rows.cellRate_le)
  half := rows.split
  rate := rows.rate_nonneg
  growth s hs t ht order := by
    rw [intervalIntegral.integral_const, smul_eq_mul, Real.exp_le_exp]
    have within : t - s ≤ b - a := by linarith [hs.1, ht.2]
    calc
      (t - s) * κ ≤ (b - a) * κ := mul_le_mul_of_nonneg_right within rows.rate_nonneg
      _ = κ * (b - a) := mul_comm _ _

end Navier.Semantics.DriftMomentRows

/-- info: 'Navier.Semantics.DriftMomentRows.MomentModeRows.cellRate_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftMomentRows.MomentModeRows.cellRate_le

/-- info: 'Navier.Semantics.DriftRows.StepRows.toMomentModeRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRows.StepRows.toMomentModeRows

/-- info: 'Navier.Semantics.DriftMomentRows.moment_cellPort_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftMomentRows.moment_cellPort_exp
