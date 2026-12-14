import Navier.FreeSurface.PiecewiseCharge.DriftSlabHeight
import Navier.FreeSurface.PiecewiseCharge.DriftStepMajorants

/-! The drift height bound with the analytic premises of the step discharged.

`sharp_checked_height_bound_step` is `sharp_checked_height_bound_slab` with its analytic premise
`StepAt`, its physical layer premise `PhysicalLayerAt` and its modelling premise `laminar`
replaced by one modelling equation: at almost every time `t` of each radius cell the model
coefficients of each along-wind mode are `modelCoefficients k0` of the step profile
`profileCoefficients p k0 k S t` of the no-slip slab at the physical point `p` of the history,
`k0` its scale and `S` the shear word. `StepAt` is `stepAt_step`, `PhysicalLayerAt` is
`physicalLayerAt_step_full` at the closed-form rows of the physical layer words
(`LayerClosedRows`, kernel rows) under separated pi words (`PiSeparated`, a kernel row on the
basis words that implies the pi alignment), and the slab slice is `shear_slab` with the model
scaling `slabShear_scaled`. The times of a radius cell are positive almost everywhere (the
history starts at `0`), below the right end of their certificate cell, whose window and root rows
give `A = h / (2 δ) ≥ 8` and `δ ≤ σ²`. -/

namespace Navier.FreeSurface.PiecewiseCharge.DriftStepHeight

open Set Filter MeasureTheory Finset Real
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfacePrimitive
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceModeWeakEnergy
open Navier.Semantics.FreeSurfaceCellCertificate
open Navier.Semantics.FreeSurfaceModeCrosswind
open Navier.Semantics.DriftKernel Navier.Semantics.DriftLoad Navier.Semantics.DriftPort
open Navier.Semantics.DriftRows Navier.Semantics.DriftGalerkin
open Navier.Semantics.DriftSharp Navier.Semantics.DriftSharpPort
open Navier.Semantics.DriftSharpMeaning Navier.Semantics.DriftAllowanceBound
open Navier.Semantics.DefiniteCertificate
open Navier.Semantics.ErfcShape Navier.Semantics.DriftSlab Navier.Semantics.DriftStepProfile
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open TensorCell PhysicalModeAdapter ModalCandidate EnergyHistory
open DriftEnvelope DriftSharpEnvelope DriftHistory DriftSharpKernel DriftRefinedHistory
open DriftAllowanceRows DriftRadiusMeaning DriftReaders DriftCheckedHeight DriftSlabHeight
open DriftStepLayer DriftStepMajorants
open History (semanticStart semanticStart_zero semanticStart_real_succ semanticStart_strictMono
  errorRoot)

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-- `StepAt` of the step profile at any scale `k0 = base`. -/
theorem stepAt_step_at {b : SharpBasis} {w : SharpCell} {p : Point} {t k0 : ℝ} {k : Frequency}
    (basis : SharpBasisRows b) (hk : k0 = b.base) (hk0 : 0 < k0) (time : StepTime b w p t)
    (wind : 0 ≤ windWave k) :
    StepAt (scaledPoint p k0 hk0) k b (modelCoefficients k0 (profileCoefficients p k0 k b.shear t))
      t := by
  subst hk
  exact stepAt_step basis hk0 time wind

/-- `PhysicalLayerAt` of the step profile at any scale `k0 = base`. -/
theorem physicalLayerAt_step_at {b : SharpBasis} {w : SharpCell} {p : Point} {t k0 : ℝ}
    {k : Frequency} {cert : Certificate} {r : LayerRoots} {pw : LayerWords}
    (basis : SharpBasisRows b) (sep : PiSeparated b) (hk : k0 = b.base)
    (cell : SharpCellRows b w cert) (time : StepTime b w p t) (rows : LayerClosedRows b w k r pw)
    (wind : windWave k = 1) : PhysicalLayerAt p k0 k (profileCoefficients p k0 k b.shear t) pw := by
  subst hk
  exact physicalLayerAt_step_full basis sep cell time rows wind

/-- The physical point of a history at a time of a certificate cell is a `StepTime`. -/
theorem stepTime_of_cell {h : History.Data} (hv : h.Valid) {b : SharpBasis} {w : SharpCell}
    {cert : Certificate} {t : ℝ} (parameters : ∀ i, (h.parameters i : ℝ) = b.parameters i)
    (cell : SharpCellRows b w cert) (positive : 0 < t) (before : t ≤ w.stop) :
    StepTime b w (originalPoint (h.cell 0) (h.cell_valid hv 0)) t where
  depth := parameters 0
  kinematic := by
    change ((h.parameters 2 : ℚ) : ℝ) / (h.parameters 1 : ℝ) = b.parameters 2 * (b.parameters 1)⁻¹
    rw [parameters 2, parameters 1, div_eq_mul_inv]
  positive := positive
  before := before
  window := cell.window
  root := cell.root
  rootWord := cell.rootWord

/-- **The height bound of a sharp drift history on the step profile.**
`sharp_checked_height_bound_slab` with `StepAt`, `PhysicalLayerAt` and the slab slices proved.
Hypotheses by group.

Kernel rows: the basis rows, the rows of every certificate cell `c < M`, the history rows, the
moment containment rows (`MomentTableRows b.lower b.upper`), the separated pi words
(`PiSeparated b`), per certificate cell `c < M` and along-wind mode the closed-form rows of its
physical layer words `pw c m` with the roots `roots c m` (`LayerClosedRows`), the radius rows and
their time rows, per radius cell and along-wind mode the allowance kernel rows at the physical
layer words of its certificate cell, the per-cell joint row.

Alignment of the contact: the lane parameters, `initial = 0`, the charge and duration words of
each radius cell, exact joins.

Modelling premises: at almost every time `t` of each radius cell the model coefficients of each
along-wind mode are `modelCoefficients k0` of the step profile `profileCoefficients p k0 k S t` at
the physical point `p` of the history, `k0` its scale and `S` the shear word; the actual
solution on each radius cell; the entry `errorRoot ≤ e`.

Then on every radius cell `n < N` the joint height error root is at most `H`. -/
theorem sharp_checked_height_bound_step (h : History.Data) (hv : h.Valid) (initial : ℚ)
    (N M : ℕ)
    (b : SharpBasis) (w : ℕ → SharpCell) (cert : ℕ → Certificate)
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m)) (reserve X G : ℝ)
    {e H : ℝ} {I K D R A B Ba s : ℕ → ℝ} {cell : ℕ → ℕ} (pw : ℕ → Fin 3 → LayerWords)
    (roots : ℕ → Fin 3 → LayerRoots)
    (node : ℕ → Fin 3 → Fin 10) (r : ℕ → Fin 3 → AllowanceRoots) (a : ℕ → Fin 3 → ℝ)
    -- kernel rows
    (basis : SharpBasisRows b) (cells : ∀ c, c < M → SharpKernelRows b (w c) (cert c))
    (history : SharpHistoryRows w M reserve X G) (moments : MomentTableRows b.lower b.upper)
    (separated : PiSeparated b)
    (closed : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 →
      LayerClosedRows b (w c) (frequency m) (roots c m) (pw c m))
    (radius : DriftRadiusRows N e I K D R A B Ba G H)
    (tiling : RadiusTiling N M (fun c => (w c).start) (fun c => (w c).stop) D s cell)
    (allowances : ∀ n, n < N → ∀ m, m ≠ 1 → AllowanceKernelRows (h.cell n) m (pw (cell n) m)
      (node (cell n) m) (r n m) (a n m))
    (joint : ∀ n, n < N → 0 ≤ Ba n ∧ a n 0 ^ 2 + a n 2 ^ 2 ≤ 2 * Ba n ^ 2)
    -- alignment
    (parameters : ∀ i, (h.parameters i : ℝ) = b.parameters i) (origin : (initial : ℝ) = 0)
    (charges : ∀ n, n < N → ((h.cell n).I : ℝ) = I n ∧ ((h.cell n).K : ℝ) = K n ∧
      (h.duration n : ℝ) = D n)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    -- modelling premises
    (profile : ∀ n, n < N → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)), cf m t = modelCoefficients (h.parameters 5)
        (profileCoefficients (originalPoint (h.cell 0) (h.cell_valid hv 0)) (h.parameters 5)
          (frequency m) b.shear t))
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (start : errorRoot h hv initial U 0 (initial : ℝ) ≤ e) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤ H := by
  have hk : ((h.parameters 5 : ℚ) : ℝ) = b.base := parameters 5
  have hk0 : (0 : ℝ) < h.parameters 5 := by exact_mod_cast hv.1 5
  set p0 := originalPoint (h.cell 0) (h.cell_valid hv 0)
  have inside := tiling.history_inside h hv initial history.first history.contact origin
    fun n hn => (charges n hn).2.2
  -- the times of a radius cell are positive and before the end of its certificate cell
  have times (n : ℕ) (hn : n < N) : ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)), 0 < t ∧ t ≤ (w (cell n)).stop := by
    have start0 : (0 : ℝ) ≤ semanticStart h initial n := by
      have mono := (semanticStart_strictMono h hv initial).monotone (Nat.zero_le n)
      have cast : ((semanticStart h initial 0 : ℚ) : ℝ) ≤ semanticStart h initial n := by
        exact_mod_cast mono
      rw [semanticStart_zero, origin] at cast
      exact cast
    have nonzero : ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
        (semanticStart h initial (n + 1)), t ≠ 0 :=
      ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [ae_restrict_mem measurableSet_Icc, nonzero] with t ht t0
    exact ⟨lt_of_le_of_ne (start0.trans ht.1) (Ne.symm t0), ht.2.trans (inside n hn).2.2⟩
  refine sharp_checked_height_bound_slab h hv initial N M b w cert cf
    (fun m t => profileCoefficients p0 (h.parameters 5) (frequency m) b.shear t) τ u U reserve X G
    pw node r a basis cells history moments radius tiling allowances joint parameters origin charges
    joined separated.pi ?_ ?_ ?_ solution start
  · -- `StepAt`
    intro n hn m along
    filter_upwards [profile n hn m along, times n hn] with t eq ht
    rw [eq]
    exact stepAt_step_at basis hk hk0
      (stepTime_of_cell hv parameters (cells (cell n) (inside n hn).1).cell ht.1 ht.2)
      (by rw [DriftSharpKernel.windWave_along along]; norm_num)
  · -- `PhysicalLayerAt`
    intro n hn m along
    filter_upwards [profile n hn m along, times n hn] with t eq ht
    exact ⟨eq, physicalLayerAt_step_at basis separated hk (cells (cell n) (inside n hn).1).cell
      (stepTime_of_cell hv parameters (cells (cell n) (inside n hn).1).cell ht.1 ht.2)
      (closed (cell n) (inside n hn).1 m along) (DriftSharpKernel.windWave_along along)⟩
  · -- the slab slices
    intro n hn m along
    filter_upwards [profile n hn m along, times n hn] with t eq ht
    rw [eq]
    have time := stepTime_of_cell hv parameters (cells (cell n) (inside n hn).1).cell ht.1 ht.2
    have slab := shear_slab p0 (h.parameters 5) (frequency m) b.shear t
    change (shear (profileCoefficients p0 (h.parameters 5) (frequency m) b.shear t) : ℝ → ℝ)
      =ᵐ[unitMeasure] _
    filter_upwards [slab] with s hs
    rw [hs]
    have scale : b.base * Real.sqrt (b.kinematic * t) = (h.parameters 5 : ℝ) * stepScale p0 t := by
      rw [hk]
      unfold stepScale
      rw [time.kinematic]
    change _ = slabShear ((h.parameters 5 : ℝ) * p0.1.depth) (b.base * Real.sqrt (b.kinematic * t))
      b.shear s
    rw [scale, slabShear_scaled hk0.ne']

end

end Navier.FreeSurface.PiecewiseCharge.DriftStepHeight

/-! Axiom pins. -/

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepHeight.stepAt_step_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepHeight.stepAt_step_at

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepHeight.physicalLayerAt_step_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepHeight.physicalLayerAt_step_at

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepHeight.stepTime_of_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepHeight.stepTime_of_cell

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftStepHeight.sharp_checked_height_bound_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftStepHeight.sharp_checked_height_bound_step
