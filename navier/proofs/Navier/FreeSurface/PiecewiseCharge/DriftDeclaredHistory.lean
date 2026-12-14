import Navier.FreeSurface.PiecewiseCharge.DriftRadiusMeaning
import Navier.FreeSurface.PiecewiseCharge.DriftDeclared

/-! A drift history against declared kinetic loads.

Per radius cell `n` and mode `m` the reference's stepper declares a kinetic load `λ n m`; the
residual of the decoded reference against the cell load plus `massDual (λ n m)` is below the
declared charge `I n m`, its traction root below `T n m` and its mismatch below `Z n m`
(`DeclaredCells`). The traction word follows from the traction and height rows of
`AllowanceRows` (`cellTraction_le_of_rows`), the mismatch word from the allowance rows of the
surrogate difference and the projection remainder (`cellMismatch_le_of_rows`). The radius steps by `DeclaredStep`, either form of the declared cell, with
`I = ∑_m I n m`:
* traction inside the root,
  `√(R ^ 2 + (√(I / 2) + √(∑ T ^ 2) / √2) ^ 2) + √(D K / 2) + √(∑ Z ^ 2) / √2 ≤ R'`;
* traction outside, `√(R ^ 2 + I / 2) + √(D K / 2) + √(∑ (T + Z) ^ 2) / √2 ≤ R'`.
Each cell may take either. The second is `outward` of `drift_height_history` with the declared
charge for `I` and `T + Z` for the drift allowance. The first changes its shape: the residual
root and the traction root share one square root, so once the radius dominates the cell adds
`√(R ^ 2 + y ^ 2) - R ≤ y ^ 2 / (2 R)`, `y = √(I / 2) + √(∑ T ^ 2) / √2`, in place of the linear
traction term. `DeclaredRadiusRows` are the rows of the first form on exact words; the landed
`DriftRadiusRows` give the second (`DriftRadiusRows.declaredStep`).

The chain is that of `drift_poloidal_history` (`declared_poloidal_history`), the readout that of
`drift_height_history` (`declared_height_history`), the refinement that of
`refined_height_history` (`refined_declared_height_history`); the sharp kernel rows give the
ports of the radius cells as in `sharp_refined_height_history` (`sharp_radius_ports`,
`sharp_refined_declared_height_history`). -/

namespace Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory

open Set Filter MeasureTheory Finset Real
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceModeWeakEnergy
open Navier.Semantics.FreeSurfaceCellCertificate
open Navier.Semantics.FreeSurfaceModeCrosswind
open Navier.Semantics.FreeSurfaceModePortStability (exp_le_quadratic)
open Navier.Semantics.DriftLoad Navier.Semantics.DriftPort Navier.Semantics.DriftRows
open Navier.Semantics.DriftGalerkin Navier.Semantics.DefiniteCertificate
open Navier.Semantics.DriftSharp Navier.Semantics.DriftSharpPort
open Navier.Semantics.DriftSharpMeaning
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open TensorCell PhysicalModeAdapter ModalCandidate EnergyHistory
open DriftEnvelope DriftSharpEnvelope DriftHistory DriftSharpKernel DriftRefinedHistory
open DriftRadiusMeaning DriftDeclared
open Navier.Semantics.FreeSurfaceModeTraction Navier.Semantics.DriftAllowanceBound
open History (semanticStart semanticStart_zero semanticStart_real_succ semanticStart_strictMono
  errorRoot)

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-! ### The step -/

/-- The declared step of one radius cell from `R` to `R'`, in either form: the traction root
inside the residual root and the mismatch outside, or both outside. `I` is the declared charge
of the cell, `DK` its duration times its kinematic charge, `T`, `Z` the traction and mismatch
words of its modes. -/
def DeclaredStep (R R' I DK : ℝ) (T Z : Fin 3 → ℝ) : Prop :=
  Real.sqrt (R ^ 2 + (Real.sqrt (I / 2) + Real.sqrt (∑ m, T m ^ 2) / Real.sqrt 2) ^ 2) +
      Real.sqrt (DK / 2) + Real.sqrt (∑ m, Z m ^ 2) / Real.sqrt 2 ≤ R' ∨
    Real.sqrt (R ^ 2 + I / 2) + Real.sqrt (DK / 2) +
      Real.sqrt (∑ m, (T m + Z m) ^ 2) / Real.sqrt 2 ≤ R'

section Step

variable {R R' I DK : ℝ} {T Z : Fin 3 → ℝ}

/-- The radius after a declared step is nonnegative. -/
theorem DeclaredStep.nonneg (step : DeclaredStep R R' I DK T Z) : 0 ≤ R' := by
  have q {v : Fin 3 → ℝ} : 0 ≤ Real.sqrt (∑ m, v m ^ 2) / Real.sqrt 2 :=
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rcases step with root | sum
  · linarith [Real.sqrt_nonneg (R ^ 2 + (Real.sqrt (I / 2) +
      Real.sqrt (∑ m, T m ^ 2) / Real.sqrt 2) ^ 2), Real.sqrt_nonneg (DK / 2), q (v := Z)]
  · linarith [Real.sqrt_nonneg (R ^ 2 + I / 2), Real.sqrt_nonneg (DK / 2),
      q (v := fun m => T m + Z m)]

/-- A declared step does not decrease the radius. -/
theorem DeclaredStep.le (step : DeclaredStep R R' I DK T Z) (charge : 0 ≤ I) : R ≤ R' := by
  have q {v : Fin 3 → ℝ} : 0 ≤ Real.sqrt (∑ m, v m ^ 2) / Real.sqrt 2 :=
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have lower {y : ℝ} (hy : 0 ≤ y) : R ≤ Real.sqrt (R ^ 2 + y) :=
    (le_abs_self _).trans (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith))
  rcases step with root | sum
  · linarith [lower (sq_nonneg (Real.sqrt (I / 2) + Real.sqrt (∑ m, T m ^ 2) / Real.sqrt 2)),
      Real.sqrt_nonneg (DK / 2), q (v := Z)]
  · linarith [lower (by linarith : 0 ≤ I / 2), Real.sqrt_nonneg (DK / 2),
      q (v := fun m => T m + Z m)]

end Step

private theorem root_scale {E R y : ℝ} (unit : 1 ≤ E) (hy : 0 ≤ y) :
    Real.sqrt ((E * R) ^ 2 + y) ≤ E * Real.sqrt (R ^ 2 + y) := by
  have E0 : 0 ≤ E := zero_le_one.trans unit
  have square : 1 ≤ E ^ 2 := one_le_pow₀ unit
  have root : Real.sqrt ((E * R) ^ 2 + y) ≤ Real.sqrt (E ^ 2 * (R ^ 2 + y)) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr square) hy])
  rwa [Real.sqrt_mul (sq_nonneg E), Real.sqrt_sq E0] at root

/-! ### The declared data of a history -/

/-- The declared data of the radius cells `n < N`: square integrable declared loads `λ n m`, the
residual of the decoded reference against the cell load plus `massDual (λ n m)` below the
declared charge `I n m` over the cell, the traction root below `T n m` and the mismatch below
`Z n m`. -/
structure DeclaredCells (h : History.Data) (hv : h.Valid) (initial : ℚ) (N : ℕ)
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (lam : ℕ → (m : Fin 3) → ℝ → H (History.point h hv) (frequency m))
    (I T Z : ℕ → Fin 3 → ℝ) : Prop where
  memLp : ∀ n, n < N → ∀ m, MemLp (lam n m) 2
    (timeMeasure (semanticStart h initial n) (semanticStart h initial (n + 1)))
  charged : ∀ n, n < N → ∀ m,
    ∫ x in (semanticStart h initial n : ℝ)..(semanticStart h initial (n + 1)),
      ‖actualResidual _ _ (cellLoad h hv initial n m x + massDual _ _ (lam n m x))
        (form (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) x)
        (rate (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) x)‖ ^ 2 ≤ I n m
  traction : ∀ n, n < N → ∀ m,
    cellTraction (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) (cf m) ≤ T n m
  mismatch : ∀ n, n < N → ∀ m,
    cellMismatch (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) (cf m) (lam n m) ≤
      Z n m

/-- The declared charges are nonnegative. -/
theorem DeclaredCells.charge_nonneg {h : History.Data} {hv : h.Valid} {initial : ℚ} {N : ℕ}
    {cf : Fin 3 → ℝ → DriftCoefficients}
    {lam : ℕ → (m : Fin 3) → ℝ → H (History.point h hv) (frequency m)} {I T Z : ℕ → Fin 3 → ℝ}
    (cells : DeclaredCells h hv initial N cf lam I T Z) (n : ℕ) (hn : n < N) :
    0 ≤ ∑ m, I n m := by
  have order : (semanticStart h initial n : ℝ) ≤ semanticStart h initial (n + 1) := by
    rw [semanticStart_real_succ]
    linarith [(by exact_mod_cast (hv.2 n).le : (0 : ℝ) ≤ h.duration n)]
  exact sum_nonneg fun m _ =>
    (intervalIntegral.integral_nonneg order fun _ _ => sq_nonneg _).trans (cells.charged n hn m)

/-! ### The traction word -/

private theorem integral_le_of_ae {f g : ℝ → ℝ} {a b : ℝ} (order : a ≤ b)
    (hg : IntervalIntegrable g volume a b) (nonnegative : ∀ x ∈ Icc a b, 0 ≤ g x)
    (bound : ∀ᵐ x ∂timeMeasure a b, f x ≤ g x) :
    ∫ x in a..b, f x ≤ ∫ x in a..b, g x := by
  by_cases hf : IntervalIntegrable f volume a b
  · exact intervalIntegral.integral_mono_ae_restrict order hf hg bound
  · rw [intervalIntegral.integral_undef hf]
    exact intervalIntegral.integral_nonneg order nonnegative

/-- **The traction word from rows.** With the surface speed below `s ≥ 0` almost everywhere on
the cell, the height of the decoded reference below `M_η` in mean square, and the rows of
`AllowanceRows` for the trace weight `r_t` (`μ ^ 2 q ^ 2 ≤ 4 r_t ^ 4`) and the height root
`r_η` (`M_η ≤ r_η ^ 2`), the traction root is at most `|α| r_t s r_η`. -/
theorem cellTraction_le_of_rows (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    (cf : ℝ → DriftCoefficients) {s Mη rt rη T : ℝ} (word : 0 ≤ s)
    (surfaceWord : ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)), |surface (cf t)| ≤ s)
    (height : ∫ x in start..start + (c.duration : ℝ),
      ‖formPhysicalHeight _ _ (form c hc m start x)‖ ^ 2 ≤ Mη)
    (tractionRow : 0 ≤ rt ∧ (point c hc).1.viscosity ^ 2 * waveSquare (frequency m) ≤ 4 * rt ^ 4)
    (heightRow : 0 ≤ rη ∧ Mη ≤ rη ^ 2)
    (row : |windWave (frequency m)| * rt * s * rη ≤ T) :
    cellTraction c hc m start cf ≤ T := by
  set p := point c hc
  set k := frequency m
  have order : start ≤ start + (c.duration : ℝ) := le_add_of_nonneg_right (by exact_mod_cast hc.2.le)
  have μ := p.2.viscosity
  have q := waveNumber_pos k
  set r := Real.sqrt (p.1.viscosity * waveNumber k / 2)
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have weight : r ≤ rt := by
    have fourth : (p.1.viscosity * waveNumber k / 2) ^ 2 ≤ (rt ^ 2) ^ 2 := by
      rw [div_pow, mul_pow, waveNumber_sq, ← pow_mul]
      linarith [tractionRow.2]
    have square := (sq_le_sq₀ (by positivity) (sq_nonneg _)).1 fourth
    exact (Real.sqrt_le_sqrt square).trans (Real.sqrt_sq tractionRow.1).le
  have K0 : 0 ≤ |windWave k| * r * s := by positivity
  have hE : Continuous fun x => ‖formPhysicalHeight p k (form c hc m start x)‖ :=
    ((formPhysicalHeight p k).continuous.comp (form_continuous c hc m start)).norm
  have pointwise : ∀ᵐ x ∂timeMeasure start (start + (c.duration : ℝ)),
      ‖tangential p k (surface (cf x)) (formPhysicalHeight p k (form c hc m start x))‖ ^ 2 ≤
        (|windWave k| * r * s) ^ 2 * ‖formPhysicalHeight p k (form c hc m start x)‖ ^ 2 := by
    filter_upwards [surfaceWord] with x hx
    have bound := tangential_norm_le p k (surface (cf x)) (formPhysicalHeight p k (form c hc m start x))
    have speed : |windWave k| * r * |surface (cf x)| * ‖formPhysicalHeight p k (form c hc m start x)‖ ≤
        |windWave k| * r * s * ‖formPhysicalHeight p k (form c hc m start x)‖ := by
      gcongr
    have := pow_le_pow_left₀ (norm_nonneg _) (bound.trans speed) 2
    rwa [mul_pow] at this
  have integral := integral_le_of_ae order
    (((hE.pow 2).const_mul ((|windWave k| * r * s) ^ 2)).intervalIntegrable _ _)
    (fun x _ => by positivity) pointwise
  rw [intervalIntegral.integral_const_mul] at integral
  have root : cellTraction c hc m start cf ≤ |windWave k| * r * s * Real.sqrt Mη := by
    unfold cellTraction tractionRoot
    calc _ ≤ Real.sqrt ((|windWave k| * r * s) ^ 2 * Mη) :=
          Real.sqrt_le_sqrt (integral.trans (mul_le_mul_of_nonneg_left height (sq_nonneg _)))
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq K0]
  have heightRoot : Real.sqrt Mη ≤ rη :=
    (Real.sqrt_le_sqrt heightRow.2).trans (Real.sqrt_sq heightRow.1).le
  refine root.trans (le_trans ?_ row)
  have := Real.sqrt_nonneg Mη
  have : 0 ≤ |windWave k| * rt * s := mul_nonneg (mul_nonneg (abs_nonneg _) tractionRow.1) word
  gcongr

/-! ### One cell of the chain -/

private theorem declared_chain_cell (h : History.Data) (hv : h.Valid) (initial : ℚ) (N n : ℕ)
    (hn : n < N) (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    (solution : DriftSolutionOn h hv initial cf τ u U n) (ε κ g : Fin 3 → ℝ) (ρ : ℝ)
    (ports : ∀ m, CellPort (History.point h hv) (frequency m) (cf m) (semanticStart h initial n)
      (semanticStart h initial (n + 1)) (ε m) (κ m) (g m))
    (dominated : ∀ m, κ m ≤ ρ)
    {lam : ℕ → (m : Fin 3) → ℝ → H (History.point h hv) (frequency m)} {I T Z : ℕ → Fin 3 → ℝ}
    (declared : DeclaredCells h hv initial N cf lam I T Z)
    {E R0 R1 : ℝ} (unit : 1 ≤ E)
    (hX : poloidalErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U
      (semanticStart h initial n) ≤ E * R0)
    (outward : DeclaredStep R0 R1 (∑ m, I n m) ((h.duration n : ℝ) * ((h.cell n).K : ℝ)) (T n)
      (Z n))
    (t : ℝ) (ht : t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1))) :
    poloidalErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤
      Real.exp (ρ * (h.duration n : ℝ)) * E * R1 := by
  have succ := semanticStart_real_succ h initial n
  have duration : (semanticStart h initial (n + 1) : ℝ) - semanticStart h initial n =
      (h.duration n : ℝ) := by rw [succ]; ring
  obtain ⟨Cc, bounded⟩ := solution.bounded
  have cell (m : Fin 3) : CellPort (point (h.cell n) (h.cell_valid hv n)) (frequency m) (cf m)
      (semanticStart h initial n) ((semanticStart h initial n : ℝ) + ((h.cell n).duration : ℝ))
      (ε m) (κ m) (Real.exp (ρ * (h.duration n : ℝ))) := by
    have port := (ports m).joint duration (dominated m)
    rw [succ] at port
    exact port
  have E0 : 0 ≤ E := zero_le_one.trans unit
  have scaleUp {x : ℝ} (hx : 0 ≤ x) : x ≤ E * x := le_mul_of_one_le_left hx unit
  have hI := declared.charge_nonneg n hn
  have measurable' : ∀ m, AEStronglyMeasurable (cf m) (timeMeasure (semanticStart h initial n)
      ((semanticStart h initial n : ℝ) + ((h.cell n).duration : ℝ))) := by
    intro m; have e := solution.measurable m; rw [succ] at e; exact e
  have bounded' : ∀ m, ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      ((semanticStart h initial n : ℝ) + ((h.cell n).duration : ℝ)), ‖cf m t‖ ≤ Cc := by
    intro m; have e := bounded m; rw [succ] at e; exact e
  have remainder' : ∀ m, MemLp (τ m) 2 (timeMeasure (semanticStart h initial n)
      ((semanticStart h initial n : ℝ) + ((h.cell n).duration : ℝ))) := by
    intro m; have e := solution.remainder m; rw [succ] at e; exact e
  have transverse' : ∀ m, ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      ((semanticStart h initial n : ℝ) + ((h.cell n).duration : ℝ)),
        (τ m t).comp (poloidalV _ _) = 0 := by
    intro m; have e := solution.transverse m; rw [succ] at e; exact e
  have memLp' : ∀ m, MemLp (u m) 2 (timeMeasure (semanticStart h initial n)
      ((semanticStart h initial n : ℝ) + ((h.cell n).duration : ℝ))) := by
    intro m; have e := solution.memLp m; rw [succ] at e; exact e
  have weak' : ∀ m, HasWeakTimeDerivative _ _ (semanticStart h initial n)
      ((semanticStart h initial n : ℝ) + ((h.cell n).duration : ℝ)) (u m)
      (evolutionRhs _ _ (fun t => cellLoad h hv initial n m t + driftLoad _ _ (cf m t) (u m t) +
        τ m t) (u m)) := by
    intro m; have e := solution.weak m; rw [succ] at e; exact e
  have continuous' : ∀ m, ContinuousOn (U m) (Icc (semanticStart h initial n : ℝ)
      ((semanticStart h initial n : ℝ) + ((h.cell n).duration : ℝ))) := by
    intro m; have e := solution.continuous m; rw [succ] at e; exact e
  have representative' : ∀ m, U m =ᵐ[timeMeasure (semanticStart h initial n)
      ((semanticStart h initial n : ℝ) + ((h.cell n).duration : ℝ))]
        fun t => stateInclusion _ _ (u m t) := by
    intro m; have e := solution.representative m; rw [succ] at e; exact e
  have loads' : ∀ m, MemLp (lam n m) 2 (timeMeasure (semanticStart h initial n)
      ((semanticStart h initial n : ℝ) + ((h.cell n).duration : ℝ))) := by
    intro m; have e := declared.memLp n hn m; rw [succ] at e; exact e
  have charged' : ∀ m, ∫ x in (semanticStart h initial n : ℝ)..((semanticStart h initial n : ℝ) +
      ((h.cell n).duration : ℝ)), ‖actualResidual _ _
        (cellLoad h hv initial n m x + massDual _ _ (lam n m x))
        (form (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) x)
        (rate (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) x)‖ ^ 2 ≤ I n m := by
    intro m; have e := declared.charged n hn m; rw [succ] at e; exact e
  have ht' : t ∈ Icc (semanticStart h initial n : ℝ)
      ((semanticStart h initial n : ℝ) + ((h.cell n).duration : ℝ)) := by
    rw [succ] at ht; exact ht
  rcases outward with root | sum
  · have step : Real.exp (ρ * (h.duration n : ℝ)) *
        (E * Real.sqrt (R0 ^ 2 + (Real.sqrt ((∑ m, I n m) / 2) +
            Real.sqrt (∑ m, T n m ^ 2) / Real.sqrt 2) ^ 2) +
          E * Real.sqrt ((h.duration n : ℝ) * ((h.cell n).K : ℝ) / 2) +
          E * (Real.sqrt (∑ m, Z n m ^ 2) / Real.sqrt 2)) ≤
        Real.exp (ρ * (h.duration n : ℝ)) * E * R1 := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [← mul_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left root E0
    exact drift_declared_root_outward_cell_bound (h.cell n) (h.cell_valid hv n)
      (semanticStart h initial n) ε κ cf cell measurable' bounded' τ remainder' transverse' u U
      memLp' weak' continuous' representative' (lam n) loads' (I n) charged' (T n) (Z n)
      (declared.traction n hn) (declared.mismatch n hn) (E * R0) _ _ _ _ _ hX le_rfl
      (root_scale unit (sq_nonneg _)) (scaleUp (Real.sqrt_nonneg _))
      (scaleUp (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) step t ht'
  · have step : Real.exp (ρ * (h.duration n : ℝ)) *
        (E * Real.sqrt (R0 ^ 2 + (∑ m, I n m) / 2) +
          E * Real.sqrt ((h.duration n : ℝ) * ((h.cell n).K : ℝ) / 2) +
          E * (Real.sqrt (∑ m, (T n m + Z n m) ^ 2) / Real.sqrt 2)) ≤
        Real.exp (ρ * (h.duration n : ℝ)) * E * R1 := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [← mul_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left sum E0
    exact drift_declared_outward_cell_bound (h.cell n) (h.cell_valid hv n)
      (semanticStart h initial n) ε κ cf cell measurable' bounded' τ remainder' transverse' u U
      memLp' weak' continuous' representative' (lam n) loads' (I n) charged'
      (fun m => T n m + Z n m)
      (fun m => add_le_add (declared.traction n hn m) (declared.mismatch n hn m)) (E * R0) _ _ _ _
      hX (root_scale unit (by linarith)) (scaleUp (Real.sqrt_nonneg _))
      (scaleUp (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) step t ht'

/-! ### The history -/

/-- **The poloidal history against declared loads.** As `drift_poloidal_history`, with the
declared data of the cells and the declared step in place of the allowances and the
growth-free recursion. -/
theorem declared_poloidal_history (h : History.Data) (hv : h.Valid) (initial : ℚ) (N : ℕ)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (ε κ g : ℕ → Fin 3 → ℝ) (ρ : ℕ → ℝ)
    (ports : ∀ n, n < N → ∀ m, CellPort (History.point h hv) (frequency m) (cf m)
      (semanticStart h initial n) (semanticStart h initial (n + 1)) (ε n m) (κ n m) (g n m))
    (dominated : ∀ n, n < N → ∀ m, κ n m ≤ ρ n)
    (lam : ℕ → (m : Fin 3) → ℝ → H (History.point h hv) (frequency m)) (I T Z : ℕ → Fin 3 → ℝ)
    (declared : DeclaredCells h hv initial N cf lam I T Z)
    (R : ℕ → ℝ) (entry : errorRoot h hv initial U 0 (initial : ℝ) ≤ R 0)
    (outward : ∀ n, n < N → DeclaredStep (R n) (R (n + 1)) (∑ m, I n m)
      ((h.duration n : ℝ) * ((h.cell n).K : ℝ)) (T n) (Z n)) :
    (∀ n, n ≤ N → poloidalErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U
        (semanticStart h initial n) ≤
          Real.exp (∑ j ∈ range n, ρ j * (h.duration j : ℝ)) * R n) ∧
      ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
        poloidalErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤
          Real.exp (∑ j ∈ range (n + 1), ρ j * (h.duration j : ℝ)) * R (n + 1) := by
  have rateNonneg (n : ℕ) (hn : n < N) : 0 ≤ ρ n :=
    (ports n hn 0).rate.trans (dominated n hn 0)
  have unit (n : ℕ) (hn : n ≤ N) : 1 ≤ Real.exp (∑ j ∈ range n, ρ j * (h.duration j : ℝ)) := by
    rw [Real.one_le_exp_iff]
    refine sum_nonneg fun j hj => mul_nonneg (rateNonneg j ?_) (by exact_mod_cast (hv.2 j).le)
    have := mem_range.mp hj
    omega
  have exponent (n : ℕ) : Real.exp (∑ j ∈ range (n + 1), ρ j * (h.duration j : ℝ)) =
      Real.exp (ρ n * (h.duration n : ℝ)) *
        Real.exp (∑ j ∈ range n, ρ j * (h.duration j : ℝ)) := by
    rw [sum_range_succ, Real.exp_add, mul_comm]
  have cellBound (n : ℕ) (hn : n < N)
      (hX : poloidalErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U
        (semanticStart h initial n) ≤ Real.exp (∑ j ∈ range n, ρ j * (h.duration j : ℝ)) * R n)
      (t : ℝ) (ht : t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1))) :
      poloidalErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤
        Real.exp (∑ j ∈ range (n + 1), ρ j * (h.duration j : ℝ)) * R (n + 1) := by
    rw [exponent]
    exact declared_chain_cell h hv initial N n hn cf τ u U (solution n hn) (ε n) (κ n) (g n) (ρ n)
      (ports n hn) (dominated n hn) declared (unit n hn.le) hX (outward n hn) t ht
  have starts (n : ℕ) (hn : n ≤ N) : poloidalErrorRoot (h.cell n) (h.cell_valid hv n)
      (semanticStart h initial n) U (semanticStart h initial n) ≤
        Real.exp (∑ j ∈ range n, ρ j * (h.duration j : ℝ)) * R n := by
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Real.exp_zero, one_mul]
      refine (drift_entry (h.cell 0) (h.cell_valid hv 0) (semanticStart h initial 0) U
        (semanticStart h initial 0)).trans ?_
      simpa only [errorRoot, semanticStart_zero] using entry
    | succ n ih =>
      have hn' : n < N := by omega
      rw [← poloidalErrorRoot_join h hv initial n (joined n hn') U]
      exact cellBound n hn' (ih hn'.le) _
        ⟨by exact_mod_cast (semanticStart_strictMono h hv initial).monotone (Nat.le_succ n),
          le_rfl⟩
  exact ⟨starts, fun n hn t ht => cellBound n hn (starts n hn.le) t ht⟩

/-- **The height history against declared loads.** Under the hypotheses of
`declared_poloidal_history`, the joint exponent `∑_{n < N} ρ n D n ≤ X ≤ 1` and the growth word
`1 + X + X ^ 2 ≤ G`, on every cell `n < N` the joint height error root is at most `G R (n + 1)`. -/
theorem declared_height_history (h : History.Data) (hv : h.Valid) (initial : ℚ) (N : ℕ)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (ε κ g : ℕ → Fin 3 → ℝ) (ρ : ℕ → ℝ)
    (ports : ∀ n, n < N → ∀ m, CellPort (History.point h hv) (frequency m) (cf m)
      (semanticStart h initial n) (semanticStart h initial (n + 1)) (ε n m) (κ n m) (g n m))
    (dominated : ∀ n, n < N → ∀ m, κ n m ≤ ρ n)
    (lam : ℕ → (m : Fin 3) → ℝ → H (History.point h hv) (frequency m)) (I T Z : ℕ → Fin 3 → ℝ)
    (declared : DeclaredCells h hv initial N cf lam I T Z)
    (R : ℕ → ℝ) (entry : errorRoot h hv initial U 0 (initial : ℝ) ≤ R 0)
    (outward : ∀ n, n < N → DeclaredStep (R n) (R (n + 1)) (∑ m, I n m)
      ((h.duration n : ℝ) * ((h.cell n).K : ℝ)) (T n) (Z n))
    (X G : ℝ) (exponent : ∑ n ∈ range N, ρ n * (h.duration n : ℝ) ≤ X) (range : X ≤ 1)
    (growth : 1 + X + X ^ 2 ≤ G) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤
        G * R (n + 1) := by
  intro n hn t ht
  have chain := (declared_poloidal_history h hv initial N joined cf τ u U solution ε κ g ρ ports
    dominated lam I T Z declared R entry outward).2 n hn t ht
  have part (j : ℕ) (hj : j < N) : 0 ≤ ρ j * (h.duration j : ℝ) :=
    mul_nonneg ((ports j hj 0).rate.trans (dominated j hj 0)) (by exact_mod_cast (hv.2 j).le)
  have prefix_le : ∑ j ∈ Finset.range (n + 1), ρ j * (h.duration j : ℝ) ≤ X :=
    (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hn)
      fun j hj _ => part j (mem_range.mp hj)).trans exponent
  have nonnegative : 0 ≤ X :=
    ((sum_nonneg fun j hj => part j (by have := mem_range.mp hj; omega) :
      0 ≤ ∑ j ∈ Finset.range (n + 1), ρ j * (h.duration j : ℝ))).trans prefix_le
  have factor : Real.exp (∑ j ∈ Finset.range (n + 1), ρ j * (h.duration j : ℝ)) ≤ G :=
    ((Real.exp_le_exp.mpr prefix_le).trans (exp_le_quadratic nonnegative range)).trans growth
  exact (drift_readout (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t).trans
    (chain.trans (mul_le_mul_of_nonneg_right factor (outward n hn).nonneg))

/-- The radii of declared steps are monotone: `R j ≤ R n` for `j ≤ n ≤ N`. -/
theorem declared_radii_monotone (N : ℕ) (R : ℕ → ℝ) (I DK : ℕ → ℝ) (T Z : ℕ → Fin 3 → ℝ)
    (charge : ∀ n, n < N → 0 ≤ I n)
    (outward : ∀ n, n < N → DeclaredStep (R n) (R (n + 1)) (I n) (DK n) (T n) (Z n)) :
    ∀ n, n ≤ N → ∀ j, j ≤ n → R j ≤ R n := by
  intro n hn j hj
  induction n with
  | zero =>
    have : j = 0 := by omega
    rw [this]
  | succ n ih =>
    rcases Nat.lt_or_ge j (n + 1) with below | above
    · exact (ih (by omega) (by omega)).trans ((outward n (by omega)).le (charge n (by omega)))
    · rw [show j = n + 1 by omega]

/-! ### The refined history -/

/-- **The declared height history on finer radius cells.** As `refined_height_history`, with the
declared data of the radius cells and the declared step in place of the allowances and the
growth-free recursion. -/
theorem refined_declared_height_history (h : History.Data) (hv : h.Valid) (initial : ℚ) (N M : ℕ)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (cell : ℕ → ℕ) (t0 t1 : ℕ → ℝ)
    (inside : ∀ n, n < N → cell n < M ∧ t0 (cell n) ≤ semanticStart h initial n ∧
      (semanticStart h initial (n + 1) : ℝ) ≤ t1 (cell n))
    (ordered : ∀ c, c < M → t0 c ≤ t1 c)
    (ε κ g : ℕ → Fin 3 → ℝ) (ρ : ℕ → ℝ)
    (ports : ∀ c, c < M → ∀ m, CellPort (History.point h hv) (frequency m) (cf m) (t0 c) (t1 c)
      (ε c m) (κ c m) (g c m))
    (dominated : ∀ c, c < M → ∀ m, κ c m ≤ ρ c)
    (lam : ℕ → (m : Fin 3) → ℝ → H (History.point h hv) (frequency m)) (I T Z : ℕ → Fin 3 → ℝ)
    (declared : DeclaredCells h hv initial N cf lam I T Z)
    (R : ℕ → ℝ) (entry : errorRoot h hv initial U 0 (initial : ℝ) ≤ R 0)
    (outward : ∀ n, n < N → DeclaredStep (R n) (R (n + 1)) (∑ m, I n m)
      ((h.duration n : ℝ) * ((h.cell n).K : ℝ)) (T n) (Z n))
    (X G : ℝ) (exponent : ∑ c ∈ range M, ρ c * (t1 c - t0 c) ≤ X) (range : X ≤ 1)
    (growth : 1 + X + X ^ 2 ≤ G) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤
        G * R (n + 1) := by
  have rate (c : ℕ) (hc : c < M) : 0 ≤ ρ c := (ports c hc 0).rate.trans (dominated c hc 0)
  have restricted (n : ℕ) (hn : n < N) (m : Fin 3) :
      CellPort (History.point h hv) (frequency m) (cf m) (semanticStart h initial n)
        (semanticStart h initial (n + 1)) (ε (cell n) m) (κ (cell n) m)
        (Real.exp (κ (cell n) m *
          ((semanticStart h initial (n + 1) : ℝ) - semanticStart h initial n))) :=
    (ports (cell n) (inside n hn).1 m).restrict (inside n hn).2.1 (inside n hn).2.2
  exact declared_height_history h hv initial N joined cf τ u U solution (fun n => ε (cell n))
    (fun n => κ (cell n))
    (fun n m => Real.exp (κ (cell n) m *
      ((semanticStart h initial (n + 1) : ℝ) - semanticStart h initial n)))
    (fun n => ρ (cell n)) restricted (fun n hn => dominated (cell n) (inside n hn).1) lam I T Z
    declared R entry outward X G
    ((refined_exponent_le h hv initial N M cell t0 t1 ρ inside ordered rate).trans exponent)
    range growth

/-- **The refined declared history at the final radius.** As `refined_declared_height_history`,
with the monotone radii: on every radius cell `n < N` the joint height error root is at most
`G R N`. -/
theorem refined_declared_height_history_final (h : History.Data) (hv : h.Valid) (initial : ℚ)
    (N M : ℕ) (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (cell : ℕ → ℕ) (t0 t1 : ℕ → ℝ)
    (inside : ∀ n, n < N → cell n < M ∧ t0 (cell n) ≤ semanticStart h initial n ∧
      (semanticStart h initial (n + 1) : ℝ) ≤ t1 (cell n))
    (ordered : ∀ c, c < M → t0 c ≤ t1 c)
    (ε κ g : ℕ → Fin 3 → ℝ) (ρ : ℕ → ℝ)
    (ports : ∀ c, c < M → ∀ m, CellPort (History.point h hv) (frequency m) (cf m) (t0 c) (t1 c)
      (ε c m) (κ c m) (g c m))
    (dominated : ∀ c, c < M → ∀ m, κ c m ≤ ρ c)
    (lam : ℕ → (m : Fin 3) → ℝ → H (History.point h hv) (frequency m)) (I T Z : ℕ → Fin 3 → ℝ)
    (declared : DeclaredCells h hv initial N cf lam I T Z)
    (R : ℕ → ℝ) (entry : errorRoot h hv initial U 0 (initial : ℝ) ≤ R 0)
    (outward : ∀ n, n < N → DeclaredStep (R n) (R (n + 1)) (∑ m, I n m)
      ((h.duration n : ℝ) * ((h.cell n).K : ℝ)) (T n) (Z n))
    (X G : ℝ) (exponent : ∑ c ∈ range M, ρ c * (t1 c - t0 c) ≤ X) (range : X ≤ 1)
    (growth : 1 + X + X ^ 2 ≤ G) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤
        G * R N := by
  intro n hn t ht
  have bound := refined_declared_height_history h hv initial N M joined cf τ u U solution cell t0
    t1 inside ordered ε κ g ρ ports dominated lam I T Z declared R entry outward X G exponent range
    growth n hn t ht
  have unit : 0 ≤ G := by nlinarith [sq_nonneg X]
  exact bound.trans (mul_le_mul_of_nonneg_left (declared_radii_monotone N R _ _ T Z
    declared.charge_nonneg outward N le_rfl (n + 1) hn) unit)

/-! ### The rows -/

/-- The rows of a declared radius kernel on real words over the radius cells `n < N`, traction
inside the root: the entry `R_0 ≥ e`; per cell the charge root `S_n ^ 2 ≥ I_n / 2`, the traction
quadrature `2 Ta_n ^ 2 ≥ ∑_m T_nm ^ 2`, the combined root `A_n ^ 2 ≥ R_n ^ 2 + (S_n + Ta_n) ^ 2`,
the kinematic root `B_n ^ 2 ≥ D_n K_n / 2`, the mismatch quadrature `2 Za_n ^ 2 ≥ ∑_m Z_nm ^ 2`
and the next radius `R_{n+1} ≥ A_n + B_n + Za_n`; the readout `H ≥ G R_N`. Words are
nonnegative. -/
structure DeclaredRadiusRows (N : ℕ) (e : ℝ) (I K D R S Ta A B Za : ℕ → ℝ) (T Z : ℕ → Fin 3 → ℝ)
    (G H : ℝ) : Prop where
  entry : e ≤ R 0
  chargeWord : ∀ n, n < N → 0 ≤ S n
  charge : ∀ n, n < N → I n / 2 ≤ S n ^ 2
  tractionWord : ∀ n, n < N → 0 ≤ Ta n
  traction : ∀ n, n < N → ∑ m, T n m ^ 2 ≤ 2 * Ta n ^ 2
  combinedWord : ∀ n, n < N → 0 ≤ A n
  combined : ∀ n, n < N → R n ^ 2 + (S n + Ta n) ^ 2 ≤ A n ^ 2
  kinematicWord : ∀ n, n < N → 0 ≤ B n
  kinematic : ∀ n, n < N → D n * K n / 2 ≤ B n ^ 2
  mismatchWord : ∀ n, n < N → 0 ≤ Za n
  mismatch : ∀ n, n < N → ∑ m, Z n m ^ 2 ≤ 2 * Za n ^ 2
  next : ∀ n, n < N → A n + B n + Za n ≤ R (n + 1)
  readout : G * R N ≤ H

section Rows

variable {N : ℕ} {e G H : ℝ} {I K D R : ℕ → ℝ}

private theorem root_le {x r : ℝ} (word : 0 ≤ r) (row : x ≤ r ^ 2) : Real.sqrt x ≤ r :=
  (Real.sqrt_le_sqrt row).trans (Real.sqrt_sq word).le

/-- **The rows give the declared step, traction inside the root.** -/
theorem DeclaredRadiusRows.step {S Ta A B Za : ℕ → ℝ} {T Z : ℕ → Fin 3 → ℝ}
    (rows : DeclaredRadiusRows N e I K D R S Ta A B Za T Z G H) :
    ∀ n, n < N → DeclaredStep (R n) (R (n + 1)) (I n) (D n * K n) (T n) (Z n) := by
  intro n hn
  left
  have charge := root_le (rows.chargeWord n hn) (rows.charge n hn)
  have traction := quadrature_of_row (rows.tractionWord n hn) (rows.traction n hn)
  have mismatch := quadrature_of_row (rows.mismatchWord n hn) (rows.mismatch n hn)
  have kinematic := root_le (rows.kinematicWord n hn) (rows.kinematic n hn)
  have inner : 0 ≤ Real.sqrt (I n / 2) + Real.sqrt (∑ m, T n m ^ 2) / Real.sqrt 2 :=
    add_nonneg (Real.sqrt_nonneg _) (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have combined : Real.sqrt (R n ^ 2 +
      (Real.sqrt (I n / 2) + Real.sqrt (∑ m, T n m ^ 2) / Real.sqrt 2) ^ 2) ≤ A n := by
    refine root_le (rows.combinedWord n hn) ((add_le_add le_rfl ?_).trans (rows.combined n hn))
    exact pow_le_pow_left₀ inner (add_le_add charge traction) 2
  linarith [rows.next n hn]

/-- **The landed rows give the declared step, traction outside.** `DriftRadiusRows` with the
declared charge for `I` and allowance words above the quadrature of `T + Z`. -/
theorem _root_.Navier.FreeSurface.PiecewiseCharge.DriftRadiusMeaning.DriftRadiusRows.declaredStep
    {A B Ba : ℕ → ℝ} (rows : DriftRadiusRows N e I K D R A B Ba G H)
    (T Z : ℕ → Fin 3 → ℝ)
    (quadrature : ∀ n, n < N → Real.sqrt (∑ m, (T n m + Z n m) ^ 2) / Real.sqrt 2 ≤ Ba n) :
    ∀ n, n < N → DeclaredStep (R n) (R (n + 1)) (I n) (D n * K n) (T n) (Z n) := by
  intro n hn
  right
  have combined := root_le (rows.combinedWord n hn) (rows.combined n hn)
  have kinematic := root_le (rows.kinematicWord n hn) (rows.kinematic n hn)
  linarith [rows.next n hn, quadrature n hn]

end Rows

/-- **The readout of declared rows on finer radius cells.** The hypotheses of
`refined_declared_height_history_final` with the declared radius rows in place of `entry` and
`outward`: the rows, the charge words of the cells the sums of their declared charges, the
kinematic and duration words those of the history, and the entry premise. Then on every radius
cell `n < N` the joint height error root is at most `H`. -/
theorem declared_radius_height_bound (h : History.Data) (hv : h.Valid) (initial : ℚ) (N M : ℕ)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (cell : ℕ → ℕ) (t0 t1 : ℕ → ℝ)
    (inside : ∀ n, n < N → cell n < M ∧ t0 (cell n) ≤ semanticStart h initial n ∧
      (semanticStart h initial (n + 1) : ℝ) ≤ t1 (cell n))
    (ordered : ∀ c, c < M → t0 c ≤ t1 c)
    (ε κ g : ℕ → Fin 3 → ℝ) (ρ : ℕ → ℝ)
    (ports : ∀ c, c < M → ∀ m, CellPort (History.point h hv) (frequency m) (cf m) (t0 c) (t1 c)
      (ε c m) (κ c m) (g c m))
    (dominated : ∀ c, c < M → ∀ m, κ c m ≤ ρ c)
    (lam : ℕ → (m : Fin 3) → ℝ → H (History.point h hv) (frequency m)) (Im T Z : ℕ → Fin 3 → ℝ)
    (declared : DeclaredCells h hv initial N cf lam Im T Z)
    (X G : ℝ) (exponent : ∑ c ∈ range M, ρ c * (t1 c - t0 c) ≤ X) (range : X ≤ 1)
    (growth : 1 + X + X ^ 2 ≤ G)
    {e H : ℝ} {I K D R S Ta A B Za : ℕ → ℝ}
    (rows : DeclaredRadiusRows N e I K D R S Ta A B Za T Z G H)
    (charges : ∀ n, n < N → ∑ m, Im n m = I n ∧ ((h.cell n).K : ℝ) = K n ∧
      (h.duration n : ℝ) = D n)
    (premise : errorRoot h hv initial U 0 (initial : ℝ) ≤ e) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤ H := by
  have outward (n : ℕ) (hn : n < N) : DeclaredStep (R n) (R (n + 1)) (∑ m, Im n m)
      ((h.duration n : ℝ) * ((h.cell n).K : ℝ)) (T n) (Z n) := by
    obtain ⟨hI, hK, hD⟩ := charges n hn
    rw [hI, hK, hD]
    exact rows.step n hn
  intro n hn t ht
  exact (refined_declared_height_history_final h hv initial N M joined cf τ u U solution cell t0 t1
    inside ordered ε κ g ρ ports dominated lam Im T Z declared R (premise.trans rows.entry) outward
    X G exponent range growth n hn t ht).trans rows.readout

/-! ### The sharp kernel -/

/-- **The ports of the radius cells from the sharp kernel.** The kernel rows on the certificate
cells `w c`, `c < M`, the history rows, the alignment of the radius cells inside the certificate
cells, the pi words, `StepProfilePremise` and the slices give each radius cell `n < N` a checked
port per mode, read at the words of its certificate cell and the radius duration, under the
growth word `1 + x n + x n ^ 2` with `x n = max (rate 0) (rate 2) D n`; and the radius exponent is
at most `X`. These are the ports `sharp_refined_height_history` builds. -/
theorem sharp_radius_ports (h : History.Data) (hv : h.Valid) (initial : ℚ) (N M : ℕ)
    (b : SharpBasis) (w : ℕ → SharpCell) (cert : ℕ → Certificate) {γ : ℝ → ℝ}
    (cf : Fin 3 → ℝ → DriftCoefficients) (reserve X G : ℝ)
    (basis : SharpBasisRows b) (cells : ∀ c, c < M → SharpKernelRows b (w c) (cert c))
    (history : SharpHistoryRows w M reserve X G)
    (parameters : ∀ i, (h.parameters i : ℝ) = b.parameters i) (cell : ℕ → ℕ)
    (inside : ∀ n, n < N → cell n < M ∧ (w (cell n)).start ≤ semanticStart h initial n ∧
      (semanticStart h initial (n + 1) : ℝ) ≤ (w (cell n)).stop)
    (pi : b.piLower ≤ π ∧ π ≤ b.piUpper)
    (premise : StepProfilePremise h hv initial N b γ cf)
    (slices : ∀ n, n < N → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)),
        SharpSlice (History.point h hv) (shear (cf m t)) γ (layerScale b (w (cell n))) b.shear) :
    (∑ n ∈ Finset.range N, max ((w (cell n)).rate 0) ((w (cell n)).rate 2) *
        (h.duration n : ℝ) ≤ X) ∧
      ∀ n, n < N → ∀ m, CellPort (History.point h hv) (frequency m) (cf m)
        (semanticStart h initial n) (semanticStart h initial (n + 1))
        (![b.budget * (1 + b.young) + b.surface, 0, b.budget * (1 + b.young) + b.surface] m)
        (![(w (cell n)).rate 0, 0, (w (cell n)).rate 2] m)
        (1 + max ((w (cell n)).rate 0) ((w (cell n)).rate 2) * (h.duration n : ℝ) +
          (max ((w (cell n)).rate 0) ((w (cell n)).rate 2) * (h.duration n : ℝ)) ^ 2) := by
  have succ (n : ℕ) := semanticStart_real_succ h initial n
  have rateWord (c : ℕ) (hc : c < M) (m : Fin 3) (along : m ≠ 1) : 0 < (w c).rate m :=
    ((cells c hc).modes m along).rateWord
  set ρ : ℕ → ℝ := fun c => max ((w c).rate 0) ((w c).rate 2)
  set x : ℕ → ℝ := fun n => ρ (cell n) * (h.duration n : ℝ)
  have exponent : ∑ n ∈ Finset.range N, ρ (cell n) * (h.duration n : ℝ) ≤ X := by
    refine (refined_exponent_le h hv initial N M cell (fun c => (w c).start) (fun c => (w c).stop)
      ρ inside (fun c hc => (cells c hc).cell.interval.le)
      (fun c hc => (rateWord c hc 0 (by decide)).le.trans (le_max_left _ _))).trans ?_
    linarith [history.exponent, history.reserveWord]
  have part (n : ℕ) (hn : n < N) : 0 ≤ x n :=
    mul_nonneg ((rateWord (cell n) (inside n hn).1 0 (by decide)).le.trans (le_max_left _ _))
      (by exact_mod_cast (hv.2 n).le)
  have single (n : ℕ) (hn : n < N) : x n ≤ X :=
    (single_le_sum (fun j hj => part j (mem_range.mp hj)) (mem_range.mpr hn)).trans exponent
  have modeRange (n : ℕ) (m : Fin 3) (along : m ≠ 1) :
      (w (cell n)).rate m * (h.duration n : ℝ) ≤ x n := by
    refine mul_le_mul_of_nonneg_right ?_ (by exact_mod_cast (hv.2 n).le)
    fin_cases m
    · exact le_max_left _ _
    · exact absurd rfl along
    · exact le_max_right _ _
  have modeGrowth (n : ℕ) (hn : n < N) (m : Fin 3) (along : m ≠ 1) :
      1 + (w (cell n)).rate m * (h.duration n : ℝ) +
        ((w (cell n)).rate m * (h.duration n : ℝ)) ^ 2 ≤ 1 + x n + x n ^ 2 := by
    have lower : 0 ≤ (w (cell n)).rate m * (h.duration n : ℝ) :=
      mul_nonneg (rateWord (cell n) (inside n hn).1 m along).le (by exact_mod_cast (hv.2 n).le)
    have := modeRange n m along
    nlinarith
  have upto (n : ℕ) (hn : n < N) : ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)), t ≤ (w (cell n)).stop :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => ht.2.trans (inside n hn).2.2
  have rows (n : ℕ) (hn : n < N) (m : Fin 3) (along : m ≠ 1) :=
    sharpRows_of_kernel (h.cell 0) (h.cell_valid hv 0) parameters basis
      (cells (cell n) (inside n hn).1) along (D := (h.duration n : ℝ)) (g := 1 + x n + x n ^ 2)
      ((modeRange n m along).trans ((single n hn).trans history.range)) (modeGrowth n hn m along)
  refine ⟨exponent, fun n hn m => ?_⟩
  have port := sharp_cells (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) (γ := fun _ => γ) cf
    (fun _ => cert (cell n)) (rows n hn)
    (fun m along => sharpProfile_of_erfc basis pi premise.profile)
    (fun m along => sharpBox_of_kernel (cells (cell n) (inside n hn).1).cell premise.profile)
    (fun m along => (cells (cell n) (inside n hn).1).cell.definite)
    (by intro m along; have e := slices n hn m along; rw [succ] at e; exact e)
    (by
      intro m along
      have e := ((premise.step n hn m along).and (upto n hn)).mono
        fun t ⟨step, ht⟩ => jet_word_of_step basis (cells (cell n) (inside n hn).1).cell pi step ht
      rw [succ] at e
      exact e)
    (by
      intro m along
      have e := ((premise.step n hn m along).and (upto n hn)).mono
        fun t ⟨step, ht⟩ => lift_word_of_step basis (cells (cell n) (inside n hn).1).cell pi
          (windWave_along along) step ht
      rw [succ] at e
      exact e)
    (by
      intro m along
      have e := ((premise.step n hn m along).and (upto n hn)).mono
        fun t ⟨step, ht⟩ => surface_word_of_step basis pi step ht
      rw [succ] at e
      exact e) m
  rw [succ]
  exact port

/-- **The sharp kernel history against declared loads on finer radius cells.** The kernel rows,
alignment, analytic and modelling premises of `sharp_refined_height_history`, with the declared
data of the radius cells and the declared step in place of the allowances and the growth-free
recursion. Then on every radius cell `n < N` the joint height error root is at most
`G R (n + 1)`. -/
theorem sharp_refined_declared_height_history (h : History.Data) (hv : h.Valid) (initial : ℚ)
    (N M : ℕ) (b : SharpBasis) (w : ℕ → SharpCell) (cert : ℕ → Certificate) {γ : ℝ → ℝ}
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m)) (reserve X G : ℝ)
    -- kernel rows
    (basis : SharpBasisRows b) (cells : ∀ c, c < M → SharpKernelRows b (w c) (cert c))
    (history : SharpHistoryRows w M reserve X G)
    -- alignment
    (parameters : ∀ i, (h.parameters i : ℝ) = b.parameters i) (cell : ℕ → ℕ)
    (inside : ∀ n, n < N → cell n < M ∧ (w (cell n)).start ≤ semanticStart h initial n ∧
      (semanticStart h initial (n + 1) : ℝ) ≤ (w (cell n)).stop)
    (pi : b.piLower ≤ π ∧ π ≤ b.piUpper)
    -- analytic premises
    (premise : StepProfilePremise h hv initial N b γ cf)
    -- modelling premises
    (slices : ∀ n, n < N → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)),
        SharpSlice (History.point h hv) (shear (cf m t)) γ (layerScale b (w (cell n))) b.shear)
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    -- the declared data and words not checked here
    (lam : ℕ → (m : Fin 3) → ℝ → H (History.point h hv) (frequency m)) (I T Z : ℕ → Fin 3 → ℝ)
    (declared : DeclaredCells h hv initial N cf lam I T Z)
    (R : ℕ → ℝ) (entry : errorRoot h hv initial U 0 (initial : ℝ) ≤ R 0)
    (outward : ∀ n, n < N → DeclaredStep (R n) (R (n + 1)) (∑ m, I n m)
      ((h.duration n : ℝ) * ((h.cell n).K : ℝ)) (T n) (Z n)) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤
        G * R (n + 1) := by
  obtain ⟨exponent, ports⟩ := sharp_radius_ports h hv initial N M b w cert cf reserve X G basis
    cells history parameters cell inside pi premise slices
  have dominated (n : ℕ) (hn : n < N) (m : Fin 3) :
      ![(w (cell n)).rate 0, 0, (w (cell n)).rate 2] m ≤
        max ((w (cell n)).rate 0) ((w (cell n)).rate 2) := by
    fin_cases m
    · exact le_max_left _ _
    · exact (ports n hn 0).rate.trans (le_max_left _ _)
    · exact le_max_right _ _
  exact declared_height_history h hv initial N joined cf τ u U solution
    (fun _ => ![b.budget * (1 + b.young) + b.surface, 0, b.budget * (1 + b.young) + b.surface])
    (fun n => ![(w (cell n)).rate 0, 0, (w (cell n)).rate 2])
    (fun n _ => 1 + max ((w (cell n)).rate 0) ((w (cell n)).rate 2) * (h.duration n : ℝ) +
      (max ((w (cell n)).rate 0) ((w (cell n)).rate 2) * (h.duration n : ℝ)) ^ 2)
    (fun n => max ((w (cell n)).rate 0) ((w (cell n)).rate 2)) ports dominated lam I T Z declared
    R entry outward X G exponent history.range history.growth

end

end Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory

/-! Axiom pins. -/

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory.DeclaredStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory.DeclaredStep

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory.DeclaredStep.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory.DeclaredStep.nonneg

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory.DeclaredStep.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory.DeclaredStep.le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory.DeclaredCells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory.DeclaredCells

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory.cellTraction_le_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory.cellTraction_le_of_rows

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory.DeclaredCells.charge_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory.DeclaredCells.charge_nonneg

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory.declared_poloidal_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory.declared_poloidal_history

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory.declared_height_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory.declared_height_history

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory.declared_radii_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory.declared_radii_monotone

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory.refined_declared_height_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory.refined_declared_height_history

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory.refined_declared_height_history_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory.refined_declared_height_history_final

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory.DeclaredRadiusRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory.DeclaredRadiusRows

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory.DeclaredRadiusRows.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory.DeclaredRadiusRows.step

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory.sharp_radius_ports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory.sharp_radius_ports

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory.sharp_refined_declared_height_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory.sharp_refined_declared_height_history

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory.declared_radius_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory.declared_radius_height_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftRadiusMeaning.DriftRadiusRows.declaredStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftRadiusMeaning.DriftRadiusRows.declaredStep
