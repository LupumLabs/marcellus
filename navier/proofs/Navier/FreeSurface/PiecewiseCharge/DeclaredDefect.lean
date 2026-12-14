import Navier.FreeSurface.PiecewiseCharge.DeclaredCharge
import Navier.FreeSurface.PiecewiseCharge.DriftCheckedHeight

/-! A reference that declares its own time defect.

The reference is a two-stage collocation in time: on its own space its residual is quadratic in
time and vanishes at the collocation nodes, and on the benchmark it is almost all the restoring
surface load, a load of kinetic type. Its stepper may declare the defect as a kinetic load `λ` of
`Primal` words (`declaredLoad`), on every mode: the residual is then charged against the load
plus `massDual λ` (`declared_full_charge`) and `λ` is paid in the mismatch.

* The price is a polynomial in the words: over the cell `∫ ‖λ‖ ^ 2` is `declaredKinetic` exactly
  (`declaredLoad_kinetic`), so `∫ ‖λ‖ ≤ √(D ∫ ‖λ‖ ^ 2) ≤ ρ` once `D · declaredKinetic ≤ ρ ^ 2`,
  `ρ ≥ 0` (`declaredLoad_integral_le`).
* With no drift surrogate the projection remainder is `∫ ‖λ‖` itself: the mismatch is at most the
  drift allowance of the true coefficients plus `∫ ‖λ‖` (`cellMismatch_le_without_surrogate`),
  and at the rows of the true layer words at most `a + ρ`
  (`cellMismatch_le_of_rows_without_surrogate`).
* The crosswind mode has no kinetic channel and no traction: its mismatch is at most `∫ ‖λ‖ ≤ ρ`
  (`cellMismatch_crosswind_le`) and its traction root is zero (`cellTraction_crosswind`).

`sharp_defect_height_bound` is the declared history with every word of every radius cell checked
by rows, no projection remainder assumed. -/

namespace Navier.FreeSurface.PiecewiseCharge.DeclaredDefect

open Set Filter MeasureTheory Finset Real
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfacePrimitive
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceModeWeakEnergy
open Navier.Semantics.FreeSurfaceCellCertificate
open Navier.Semantics.FreeSurfaceModeTraction
open Navier.Semantics.FreeSurfaceModeCrosswind
open Navier.Semantics.DriftLoad Navier.Semantics.DriftPort Navier.Semantics.DriftTube
open Navier.Semantics.DriftAllowanceBound
open Navier.Semantics.DriftDeclared (poloidalH_norm_le driftChannel_sub_coefficients)
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open Navier.Semantics.DriftSharp Navier.Semantics.DriftSharpPort
open Navier.Semantics.DriftSharpMeaning
open Navier.Semantics.DefiniteCertificate
open TensorCell PhysicalModeAdapter ModalCandidate ModalMoments EnergyHistory
open DriftEnvelope DriftHistory DriftSharpKernel DriftRefinedHistory DriftAllowanceRows
open DriftRadiusMeaning DriftReaders DriftCheckedHeight DriftDeclared DriftDeclaredHistory
open DeclaredCharge
open History (semanticStart semanticStart_real_succ errorRoot)

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-! ### The price -/

/-- The kinetic size `∫ ‖λ‖ ^ 2` over the cell of the declared load of mode `m` with `Primal`
words `Λ`: per phase `ρ h` times the time moments of `W_Λ = forward Λ` and of `Λ / Q`. -/
def declaredKinetic (c : CellData) (m : Fin 3) (lam : Fin 2 → Fin 3 → Primal) : ℚ :=
  c.duration * ∑ p, c.parameters 1 * c.parameters 0 *
    (timeProductMoment (fun i => forwardPieces (primalPowers (lam p) i))
        (fun i => forwardPieces (primalPowers (lam p) i)) +
      timeProductMoment (primalPowers (lam p)) (primalPowers (lam p)) /
        (parameterScales c.parameters m).Q)

/-- The squared kinetic norm of the declared load at a time: per phase `ρ h (‖W_Λ‖ ^ 2 +
‖Λ‖ ^ 2 / Q)` at the cell time `θ = (t - start) / D`. -/
theorem declaredLoad_norm_sq (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    (lam : Fin 2 → Fin 3 → Primal) (t : ℝ) :
    ‖declaredLoad c hc m start lam t‖ ^ 2 = ∑ p, (c.parameters 1 : ℝ) * c.parameters 0 *
      (‖fieldCurve (fun i => forwardPieces (primalPowers (lam p) i))
          ((t - start) / (c.duration : ℝ))‖ ^ 2 +
        ‖fieldCurve (primalPowers (lam p)) ((t - start) / (c.duration : ℝ))‖ ^ 2 /
          ((parameterScales c.parameters m).Q : ℝ)) := by
  rw [← real_inner_self_eq_norm_sq, declaredLoad, test_mass_pair]
  refine sum_congr rfl fun p _ => ?_
  set θ := (t - start) / (c.duration : ℝ)
  have slope : K (powerValue (declaredCurvature (lam p)) θ) =
      fieldCurve (primalPowers (lam p)) θ := by
    rw [← powerValue_map]
    simp only [← declared_canonical]
    rfl
  have value : K (fieldCurve (primalPowers (lam p)) θ) =
      fieldCurve (fun i => forwardPieces (primalPowers (lam p) i)) θ := by
    rw [fieldCurve, ← powerValue_map]
    simp only [K_denote]
    rfl
  rw [slope, value]
  simp only [map_zero, inner_zero_left, mul_zero, add_zero, real_inner_self_eq_norm_sq]

/-- **The price is a polynomial in the words.** Over the cell, `∫ ‖λ‖ ^ 2` of the declared load
is `declaredKinetic`. -/
theorem declaredLoad_kinetic (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    (lam : Fin 2 → Fin 3 → Primal) :
    (∫ t in start..start + (c.duration : ℝ), ‖declaredLoad c hc m start lam t‖ ^ 2) =
      (declaredKinetic c m lam : ℝ) := by
  have hD : (c.duration : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hc.2)
  set F : ℝ → ℝ := fun θ => ∑ p : Fin 2, (c.parameters 1 : ℝ) * c.parameters 0 *
    (‖fieldCurve (fun i => forwardPieces (primalPowers (lam p) i)) θ‖ ^ 2 +
      ‖fieldCurve (primalPowers (lam p)) θ‖ ^ 2 / ((parameterScales c.parameters m).Q : ℝ))
    with hF
  have pointwise (t : ℝ) :
      ‖declaredLoad c hc m start lam t‖ ^ 2 = F ((t - start) / (c.duration : ℝ)) :=
    declaredLoad_norm_sq c hc m start lam t
  simp_rw [pointwise]
  rw [physical_time_integral F _ start hD]
  have int (q : Fin 3 → Pieces) : IntervalIntegrable (fun θ => ‖fieldCurve q θ‖ ^ 2) volume 0 1 :=
    ((fieldCurve_continuous q).norm.pow 2).intervalIntegrable _ _
  rw [hF, intervalIntegral.integral_finsetSum
    (fun p _ => ((int _).add ((int _).div_const _)).const_mul _)]
  simp only [intervalIntegral.integral_const_mul]
  have each (p : Fin 2) : (∫ θ in (0 : ℝ)..1,
      ‖fieldCurve (fun i => forwardPieces (primalPowers (lam p) i)) θ‖ ^ 2 +
        ‖fieldCurve (primalPowers (lam p)) θ‖ ^ 2 / ((parameterScales c.parameters m).Q : ℝ)) =
      (timeProductMoment (fun i => forwardPieces (primalPowers (lam p) i))
          (fun i => forwardPieces (primalPowers (lam p) i)) : ℝ) +
        (timeProductMoment (primalPowers (lam p)) (primalPowers (lam p)) : ℝ) /
          ((parameterScales c.parameters m).Q : ℝ) := by
    rw [intervalIntegral.integral_add (int _) ((int _).div_const _),
      intervalIntegral.integral_div, time_square_denotes, time_square_denotes]
  simp only [each, declaredKinetic, Rat.cast_mul, Rat.cast_sum, Rat.cast_add, Rat.cast_div]

/-- **The price row.** With `D · declaredKinetic ≤ ρ ^ 2` and `ρ ≥ 0`, Cauchy-Schwarz in time
bounds the integral of the declared load over the cell: `∫ ‖λ‖ ≤ √(D ∫ ‖λ‖ ^ 2) ≤ ρ`. -/
theorem declaredLoad_integral_le (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    (lam : Fin 2 → Fin 3 → Primal) {ρ : ℝ} (word : 0 ≤ ρ)
    (row : (c.duration : ℝ) * declaredKinetic c m lam ≤ ρ ^ 2) :
    ∫ t in start..start + (c.duration : ℝ), ‖declaredLoad c hc m start lam t‖ ≤ ρ := by
  have duration : (0 : ℝ) ≤ c.duration := by exact_mod_cast hc.2.le
  have order : start ≤ start + (c.duration : ℝ) := le_add_of_nonneg_right duration
  have cs := integral_le_sqrt_duration order (declaredLoad_continuous c hc m start lam).norm
  rw [declaredLoad_kinetic, add_sub_cancel_left, ← Real.sqrt_mul duration] at cs
  exact cs.trans ((Real.sqrt_le_sqrt row).trans (Real.sqrt_sq word).le)

/-! ### The mismatch without a surrogate -/

/-- The zero coefficients have no kinetic channel. -/
theorem driftChannel_zero (p : Point) (k : Frequency) (C : W p k) : driftChannel p k 0 C = 0 := by
  simpa using driftChannel_sub_coefficients p k 0 0 C

/-- **The mismatch without a surrogate.** For coefficients bounded on the cell and a continuous
declared load, the mismatch is at most the drift allowance of the true coefficients plus
`∫ ‖λ‖`: the projection remainder of the zero surrogate is the declared load. -/
theorem cellMismatch_le_without_surrogate (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ)
    {Cc : ℝ} (cf : ℝ → DriftCoefficients)
    (measurable : AEStronglyMeasurable cf (timeMeasure start (start + (c.duration : ℝ))))
    (bounded : ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)), ‖cf t‖ ≤ Cc)
    (lam : ℝ → H (point c hc) (frequency m)) (continuous : Continuous lam) :
    cellMismatch c hc m start cf lam ≤ driftAllowance c hc m start cf +
      ∫ x in start..start + (c.duration : ℝ), ‖lam x‖ := by
  have order : start ≤ start + (c.duration : ℝ) :=
    le_add_of_nonneg_right (by exact_mod_cast hc.2.le)
  have split := declaredMismatch_le_surrogate _ _ order measurable bounded
    (aestronglyMeasurable_const (b := (0 : DriftCoefficients)))
    (ae_of_all _ fun _ => (norm_zero (E := DriftCoefficients)).le)
    (form c hc m start) (form_continuous c hc m start) lam (continuous_time_memLp continuous)
  simp only [sub_zero, driftChannel_zero, zero_sub, norm_neg] at split
  exact split

/-- **The mismatch rows without a surrogate.** The allowance rows at the layer words `w` of the
true coefficients and their reader moments, and the price row `D · declaredKinetic ≤ ρ ^ 2`,
`ρ ≥ 0`: the mismatch of the declared load of words `Λ` is at most `a + ρ`. -/
theorem cellMismatch_le_of_rows_without_surrogate (c : CellData) (hc : c.Valid) (m : Fin 3)
    (start : ℝ) {Cc : ℝ} (cf : ℝ → DriftCoefficients)
    (measurable : AEStronglyMeasurable cf (timeMeasure start (start + (c.duration : ℝ))))
    (bounded : ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)), ‖cf t‖ ≤ Cc)
    (lam : Fin 2 → Fin 3 → Primal) (w : LayerWords) (M : ReaderMoments) (r : AllowanceRoots)
    {allowance ρ : ℝ}
    (layer : ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)),
      LayerAt (point c hc) (frequency m) (cf t) w)
    (below : ReadersBelow (point c hc) (frequency m) start (start + (c.duration : ℝ)) w.level
      (form c hc m start) M)
    (rows : AllowanceRows (point c hc) (frequency m) (c.duration : ℝ) w M r allowance)
    (word : 0 ≤ ρ) (price : (c.duration : ℝ) * declaredKinetic c m lam ≤ ρ ^ 2) :
    cellMismatch c hc m start cf (declaredLoad c hc m start lam) ≤ allowance + ρ := by
  have split := cellMismatch_le_without_surrogate c hc m start cf measurable bounded
    (declaredLoad c hc m start lam) (declaredLoad_continuous c hc m start lam)
  have allowed : driftAllowance c hc m start cf ≤ allowance :=
    driftAllowance_le_of_rows c hc m start cf w M r layer below rows
  linarith [declaredLoad_integral_le c hc m start lam word price]

/-! ### The crosswind mode -/

/-- Crosswind: the traction root vanishes. -/
theorem cellTraction_crosswind (c : CellData) (hc : c.Valid) (start : ℝ)
    (cf : ℝ → DriftCoefficients) : cellTraction c hc 1 start cf = 0 := by
  unfold cellTraction tractionRoot
  simp [crosswind_traction _ _ frequency_one_crosswind]

/-- **The crosswind mismatch.** The crosswind mode has no kinetic channel: with the price row
`D · declaredKinetic ≤ ρ ^ 2`, `ρ ≥ 0`, the mismatch of its declared load is at most `ρ`. -/
theorem cellMismatch_crosswind_le (c : CellData) (hc : c.Valid) (start : ℝ)
    (cf : ℝ → DriftCoefficients) (lam : Fin 2 → Fin 3 → Primal) {ρ : ℝ} (word : 0 ≤ ρ)
    (price : (c.duration : ℝ) * declaredKinetic c 1 lam ≤ ρ ^ 2) :
    cellMismatch c hc 1 start cf (declaredLoad c hc 1 start lam) ≤ ρ := by
  have order : start ≤ start + (c.duration : ℝ) :=
    le_add_of_nonneg_right (by exact_mod_cast hc.2.le)
  have continuous := declaredLoad_continuous c hc 1 start lam
  refine le_trans ?_ (declaredLoad_integral_le c hc 1 start lam word price)
  unfold cellMismatch declaredMismatch
  simp only [crosswind_channel _ _ frequency_one_crosswind, zero_sub, norm_neg]
  exact intervalIntegral.integral_mono_on order
    (((poloidalH _ _).continuous.comp continuous).norm.intervalIntegrable _ _)
    (continuous.norm.intervalIntegrable _ _) fun x _ => poloidalH_norm_le _ _ _

/-! ### The history -/

/-- **The height bound of a sharp drift history whose reference declares its time defect.** The
declared words `Λ n m` of every radius cell and mode, the rows of their charge, price,
traction and mismatch, the declared radius rows and the sharp kernel's ports: every word is
checked, no surrogate is used and no projection remainder is assumed. Hypotheses by group.

Kernel rows: the basis rows, the rows of every certificate cell `c < M`, the history rows, the
declared radius rows (`DeclaredRadiusRows`) and their time rows (`RadiusTiling`); per radius cell
`n < N` the charge words `Im n m ≥ modeDeclaredI` of every mode and the price rows
`ρ n m ≥ 0`, `D n · declaredKinetic ≤ ρ n m ^ 2` of every mode; per along-wind mode the
allowance kernel rows at the physical layer words `pw n m` of the TRUE coefficients, the node
`node n m` of their level, the roots `r n m` and the allowance word `a n m`, the traction row
`r_T s r_η ≤ T n m` at the model surface word `s = speed n m ≥ 0`, and the mismatch row
`a n m + ρ n m ≤ Z n m`; on the crosswind mode `0 ≤ T n 1` and `ρ n 1 ≤ Z n 1`.

Alignment of the contact: the lane parameters, the history starting at `initial = 0`, the
charge, kinematic and duration words of each radius cell those of the history, exact joins, and
the pi words.

Analytic premises: `StepProfilePremise` on the radius cells.

Layer premises: per radius cell and along-wind mode, almost everywhere on the cell, the model
coefficients are `modelCoefficients k0` of physical coefficients obeying `PhysicalLayerAt` at
`pw n m`, and the model surface speed is at most `speed n m`.

Modelling premises: the slices, the actual solution on each radius cell and the entry premise
`errorRoot ≤ e`.

Then on every radius cell `n < N` the joint height error root is at most `H`. -/
theorem sharp_defect_height_bound (h : History.Data) (hv : h.Valid) (initial : ℚ) (N M : ℕ)
    (b : SharpBasis) (w : ℕ → SharpCell) (cert : ℕ → Certificate) {γ : ℝ → ℝ}
    (cf physical : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m)) (reserve X G : ℝ)
    {e H : ℝ} {I K D R S Ta A B Za s : ℕ → ℝ} {T Z : ℕ → Fin 3 → ℝ} {cell : ℕ → ℕ}
    (words : ℕ → Fin 3 → Fin 2 → Fin 3 → Primal) (Im ρ speed : ℕ → Fin 3 → ℝ)
    (pw : ℕ → Fin 3 → LayerWords) (node : ℕ → Fin 3 → Fin 10) (r : ℕ → Fin 3 → AllowanceRoots)
    (a : ℕ → Fin 3 → ℝ)
    -- kernel rows
    (basis : SharpBasisRows b) (cells : ∀ c, c < M → SharpKernelRows b (w c) (cert c))
    (history : SharpHistoryRows w M reserve X G)
    (radius : DeclaredRadiusRows N e I K D R S Ta A B Za T Z G H)
    (tiling : RadiusTiling N M (fun c => (w c).start) (fun c => (w c).stop) D s cell)
    (charge : ∀ n, n < N → ∀ m, (modeDeclaredI (h.cell n) m (words n m) : ℝ) ≤ Im n m)
    (price : ∀ n, n < N → ∀ m, 0 ≤ ρ n m ∧
      (h.duration n : ℝ) * declaredKinetic (h.cell n) m (words n m) ≤ ρ n m ^ 2)
    (allowances : ∀ n, n < N → ∀ m, m ≠ 1 →
      AllowanceKernelRows (h.cell n) m (pw n m) (node n m) (r n m) (a n m))
    (traction : ∀ n, n < N → ∀ m, m ≠ 1 →
      0 ≤ speed n m ∧ (r n m).traction * speed n m * (r n m).height ≤ T n m)
    (mismatch : ∀ n, n < N → ∀ m, m ≠ 1 → a n m + ρ n m ≤ Z n m)
    (crosswind : ∀ n, n < N → 0 ≤ T n 1 ∧ ρ n 1 ≤ Z n 1)
    -- alignment
    (parameters : ∀ i, (h.parameters i : ℝ) = b.parameters i) (origin : (initial : ℝ) = 0)
    (sums : ∀ n, n < N → ∑ m, Im n m = I n ∧ ((h.cell n).K : ℝ) = K n ∧
      (h.duration n : ℝ) = D n)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    (pi : b.piLower ≤ π ∧ π ≤ b.piUpper)
    -- analytic premises
    (premise : StepProfilePremise h hv initial N b γ cf)
    -- layer premises
    (layer : ∀ n, n < N → ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)),
        cf m t = modelCoefficients (h.parameters 5) (physical m t) ∧
          PhysicalLayerAt (originalPoint (h.cell n) (h.cell_valid hv n)) (h.parameters 5)
            (frequency m) (physical m t) (pw n m))
    (surfaceWord : ∀ n, n < N → ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)), |surface (cf m t)| ≤ speed n m)
    -- modelling premises
    (slices : ∀ n, n < N → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)),
        SharpSlice (History.point h hv) (shear (cf m t)) γ (layerScale b (w (cell n))) b.shear)
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (start : errorRoot h hv initial U 0 (initial : ℝ) ≤ e) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤ H := by
  have hk0 : (0 : ℝ) < h.parameters 5 := by exact_mod_cast hv.1 5
  have succ (n : ℕ) := semanticStart_real_succ h initial n
  have inside := tiling.history_inside h hv initial history.first history.contact origin
    fun n hn => (sums n hn).2.2
  have tractions (n : ℕ) (hn : n < N) (m : Fin 3) :
      cellTraction (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) (cf m) ≤
        T n m := by
    by_cases along : m = 1
    · subst along
      rw [cellTraction_crosswind]
      exact (crosswind n hn).1
    · have rows := allowances n hn m along
      have below := readersBelow_of_moments (h.cell n) (h.cell_valid hv n) m
        (semanticStart h initial n) (node n m) rows.levelRow
      refine cellTraction_le_of_rows (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n)
        (cf m) (traction n hn m along).1 ?_ below.height rows.tractionRow rows.heightRow ?_
      · have e := surfaceWord n hn m along
        rw [succ] at e
        exact e
      · rw [DriftCheckedHeight.windWave_along along, one_mul]
        exact (traction n hn m along).2
  have mismatches (n : ℕ) (hn : n < N) (m : Fin 3) :
      cellMismatch (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) (cf m)
        (declaredLoad (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) (words n m)) ≤
        Z n m := by
    by_cases along : m = 1
    · subst along
      exact (cellMismatch_crosswind_le (h.cell n) (h.cell_valid hv n) (semanticStart h initial n)
        (cf 1) (words n 1) (price n hn 1).1 (price n hn 1).2).trans (crosswind n hn).2
    · obtain ⟨Cc, bounded⟩ := (solution n hn).bounded
      have measurable := (solution n hn).measurable m
      have bounded := bounded m
      rw [succ] at measurable bounded
      have rows := allowances n hn m along
      have below := readersBelow_of_moments (h.cell n) (h.cell_valid hv n) m
        (semanticStart h initial n) (node n m) rows.levelRow
      have layered : ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
          ((semanticStart h initial n : ℝ) + ((h.cell n).duration : ℝ)),
          LayerAt (point (h.cell n) (h.cell_valid hv n)) (frequency m) (cf m t)
            (modelWords (h.parameters 5) (pw n m)) := by
        have e := layer n hn m along
        rw [succ] at e
        filter_upwards [e] with t premise
        rw [premise.1]
        exact premise.2.model hk0
      exact (cellMismatch_le_of_rows_without_surrogate (h.cell n) (h.cell_valid hv n) m
        (semanticStart h initial n) (cf m) measurable bounded (words n m) _ _ (r n m) layered
        below (rows.allowanceRows (h.cell_valid hv n) along) (price n hn m).1
        (price n hn m).2).trans (mismatch n hn m along)
  have declared := declaredCells_of_words h hv initial N cf words Im T Z charge tractions
    mismatches
  have outward (n : ℕ) (hn : n < N) : DeclaredStep (R n) (R (n + 1)) (∑ m, Im n m)
      ((h.duration n : ℝ) * ((h.cell n).K : ℝ)) (T n) (Z n) := by
    obtain ⟨hI, hK, hD⟩ := sums n hn
    rw [hI, hK, hD]
    exact radius.step n hn
  have unit : 0 ≤ G := by nlinarith [history.growth, sq_nonneg (X + 1 / 2)]
  intro n hn t ht
  have bound := sharp_refined_declared_height_history h hv initial N M b w cert cf τ u U reserve
    X G basis cells history parameters cell inside pi premise slices solution joined _ Im T Z
    declared R (start.trans radius.entry) outward n hn t ht
  exact (bound.trans (mul_le_mul_of_nonneg_left (declared_radii_monotone N R _ _ T Z
    declared.charge_nonneg outward N le_rfl (n + 1) hn) unit)).trans radius.readout

end

end Navier.FreeSurface.PiecewiseCharge.DeclaredDefect

/-! Axiom pins. -/

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredDefect.declaredKinetic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredDefect.declaredKinetic

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredDefect.declaredLoad_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredDefect.declaredLoad_norm_sq

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredDefect.declaredLoad_kinetic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredDefect.declaredLoad_kinetic

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredDefect.declaredLoad_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredDefect.declaredLoad_integral_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredDefect.driftChannel_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredDefect.driftChannel_zero

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredDefect.cellMismatch_le_without_surrogate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredDefect.cellMismatch_le_without_surrogate

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredDefect.cellMismatch_le_of_rows_without_surrogate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredDefect.cellMismatch_le_of_rows_without_surrogate

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredDefect.cellTraction_crosswind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredDefect.cellTraction_crosswind

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredDefect.cellMismatch_crosswind_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredDefect.cellMismatch_crosswind_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredDefect.sharp_defect_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredDefect.sharp_defect_height_bound
