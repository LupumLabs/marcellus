import Navier.FreeSurface.PiecewiseCharge.DriftPortStep
import Navier.FreeSurface.PiecewiseCharge.DriftFamilyHeight

/-! The drift height bound for every route of a sharp history, on the step profile.

A sharp history assessment (`history.rs`) carries its cells on one route (`SharpHistoryRoute`):
matrix cells all in the curvature form, matrix cells in either rate form, or atlas cells of one
checked atlas. `RouteRows` is that choice on real words; each gives per cell the layer rows, the
kinetic mode rows and a relaxation of the shape (`RouteRows.layer`, `RouteRows.modes`,
`RouteRows.relax`), so one port family serves all three (`portFamily_of_route`,
`portFamily_of_route_slab`, `portFamily_of_route_step`). The radius theorems of
`DriftFamilyHeight` then read every route with the same radius rows: `route_height_bound`
(premises assumed, allowance words assumed), `route_step_checked_height_bound` and
`route_step_defect_height_bound` (step profile, allowance or declared words checked). The
combinations a kernel can discharge today are their instances:
`atlas_step_checked_height_bound`, `atlas_step_defect_height_bound`,
`kinetic_step_defect_height_bound`. The premise `profile` is read on the certificate cells; the
landed form on the radius cells gives it (`cellProfile_of_radius`).

The Rust rows of each hypothesis group, on `worktree-sea-wind-atlas`:

| Lean | Rust |
| `SharpBasisRows` | the basis rows of `setting.rs`, `ports.rs` (every cell call) |
| `RouteRows.curvature`, `.kinetic` | `evaluate_sharp_cell`, form `Curvature` or `Kinetic` |
| `RouteRows.atlas`: `AtlasRows` | `evaluate_atlas` (atlas.rs), once |
| `RouteRows.atlas`: `AtlasKernelRows` | `evaluate_atlas_cell` (atlas/cell.rs) |
| `SharpHistoryRows` | `evaluate_sharp_history`, `evaluate_atlas_history` |
| `MomentTableRows` | the moment words against the table (`erfc.rs`, `erfc/table.rs`) |
| `PiSeparated`, `LayerClosedRows`, speed row | none yet |
| `DriftRadiusRows`, `RadiusTiling` | `evaluate_drift_entry`, `_step`, `_readout` |
| `AllowanceKernelRows`, joint row | `evaluate_drift_allowance` (allowance.rs, rows.rs) |
| `DeclaredRadiusRows` | `evaluate_declared_entry`, `_step`, `_readout` |
| charge, price | `evaluate_declared_charge`, `evaluate_declared_price` |
| traction, mismatch, crosswind | `evaluate_declared_allowance`, route `WithoutSurrogate` |
| alignment: parameters, joins, origin | the step's `Foreign`, `Join` rows and `s (0) = 0` |
| alignment: charges, durations | `evaluate_cell` on the step's packet |
| modelling: `profile`, solution, entry | the caller's premises |

The radius entry's `Route` refusal rests on the landed radius theorems reading `SharpKernelRows`
only. Here the radius rows and their premises are those of the curvature route for every
route; what the route changes is the cell rows the assessment already checked
(`RouteRows`). The slab main bound of the kinetic and atlas routes reads the tail word at
`4096 exp (-128)` (`tailConstant_slab_kinetic`), a consequence of the basis rows and the pi
words: no new row. -/

namespace Navier.FreeSurface.PiecewiseCharge.DriftFamilyRoutes

open Set Filter MeasureTheory Finset Real
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfacePrimitive
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceModeWeakEnergy
open Navier.Semantics.FreeSurfaceCellCertificate
open Navier.Semantics.DriftLoad Navier.Semantics.DriftPort Navier.Semantics.DriftRows
open Navier.Semantics.DriftSharp Navier.Semantics.DriftSharpPort
open Navier.Semantics.DriftSharpMeaning Navier.Semantics.DriftAllowanceBound
open Navier.Semantics.DriftRelaxationAtlas
open Navier.Semantics.DefiniteCertificate
open Navier.Semantics.ErfcShape Navier.Semantics.DriftSlab Navier.Semantics.DriftStepProfile
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open TensorCell PhysicalModeAdapter ModalCandidate EnergyHistory
open DriftEnvelope DriftHistory DriftSharpKernel DriftRefinedHistory DriftAllowanceRows
open DriftRadiusMeaning DriftCheckedHeight DriftDeclared DriftDeclaredHistory
open DeclaredCharge DeclaredDefect DriftStepLayer DriftSharpKineticKernel DriftAtlasHistory
open DriftPortFamily DriftPortStep DriftFamilyHeight
open History (semanticStart semanticStart_real_succ errorRoot)

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-! ### The routes -/

/-- The cell rows of a sharp history on one route (`SharpHistoryRoute`), for the certificate
cells `c < M` of words `w c`: every cell in the curvature form (`SharpKernelRows`, route
`Curvature`), every cell in the kinetic form (`SharpKernelRowsKinetic`, route `Kinetic`), or
every cell an atlas cell (`AtlasKernelRows` at its candidate) of one atlas whose rows hold
(`AtlasRows`, route `Atlas`). -/
inductive RouteRows (b : SharpBasis) (w : ℕ → SharpCell) (M : ℕ) : Prop
  | curvature (cert : ℕ → Certificate) (cells : ∀ c, c < M → SharpKernelRows b (w c) (cert c))
  | kinetic (cert : ℕ → Certificate)
      (cells : ∀ c, c < M → SharpKernelRowsKinetic b (w c) (cert c))
  | atlas (J : ℕ) (atlas : ℕ → AtlasNode) (nodeCert : ℕ → Certificate) (index : ℕ → ℕ)
      (table : AtlasRows b atlas nodeCert J)
      (cells : ∀ c, c < M → AtlasKernelRows b atlas J (w c) (index c))

section Routes

variable {b : SharpBasis} {w : ℕ → SharpCell} {M : ℕ}

/-- **Matrix cells in either form.** The route `Kinetic` of `history.rs`: every matrix cell in
the curvature or the kinetic form; the curvature rows pass the kinetic rows. -/
theorem RouteRows.of_forms (basis : SharpBasisRows b) (cert : ℕ → Certificate)
    (cells : ∀ c, c < M →
      SharpKernelRows b (w c) (cert c) ∨ SharpKernelRowsKinetic b (w c) (cert c)) :
    RouteRows b w M :=
  RouteRows.kinetic cert fun c hc => (cells c hc).elim (fun rows => rows.kinetic basis) id

/-- The layer rows of every cell. -/
theorem RouteRows.layer (route : RouteRows b w M) : ∀ c, c < M → LayerCellRows b (w c) := by
  cases route with
  | curvature cert cells => exact fun c hc => (cells c hc).cell.layer
  | kinetic cert cells => exact fun c hc => (cells c hc).cell.layer
  | atlas J atlas nodeCert index table cells => exact fun c hc => (cells c hc).cell.layer

/-- The kinetic rows of both along-wind modes of every cell. -/
theorem RouteRows.modes (basis : SharpBasisRows b) (route : RouteRows b w M) :
    ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → SharpModeRowsKinetic b (w c) (frequency m)
      ((w c).jet m) ((w c).coupling m) ((w c).surface m) ((w c).rate m) := by
  cases route with
  | curvature cert cells => exact fun c hc => ((cells c hc).kinetic basis).modes
  | kinetic cert cells => exact fun c hc => (cells c hc).modes
  | atlas J atlas nodeCert index table cells => exact fun c hc => (cells c hc).modes

/-- **The relaxation of every cell.** With the basis rows, the pi words and the erfc premise of
the shape: from the matrix certificate of the cell on the matrix routes, from the atlas on the
atlas route. -/
theorem RouteRows.relax {γ : ℝ → ℝ} (basis : SharpBasisRows b)
    (pi : b.piLower ≤ π ∧ π ≤ b.piUpper) (profile : ErfcProfile γ b.lower b.upper)
    (route : RouteRows b w M) :
    ∀ c, c < M → RelaxationBound γ 16 (w c).scale (b.budget / (w c).stop) (w c).relaxed := by
  cases route with
  | curvature cert cells =>
    exact fun c hc => relaxation_of_matrix_cell basis pi profile (cells c hc).cell
  | kinetic cert cells =>
    exact fun c hc => relaxation_of_matrix_cell basis pi profile (cells c hc).cell
  | atlas J atlas nodeCert index table cells =>
    exact fun c hc => relaxation_of_atlas_cell basis pi profile table (cells c hc).cell

end Routes

/-! ### The family of a route -/

/-- **The family of any route, premises assumed.** Kernel rows: the basis rows, the route's cell
rows, the history rows. Alignment: the lane parameters, the pi words. Analytic premises:
`CellProfilePremise`. Modelling premises: the slices. -/
theorem portFamily_of_route (h : History.Data) (hv : h.Valid) (M : ℕ) (b : SharpBasis)
    (w : ℕ → SharpCell) {γ : ℝ → ℝ} (cf : Fin 3 → ℝ → DriftCoefficients) (reserve X G : ℝ)
    -- kernel rows
    (basis : SharpBasisRows b) (route : RouteRows b w M)
    (history : SharpHistoryRows w M reserve X G)
    -- alignment
    (parameters : ∀ i, (h.parameters i : ℝ) = b.parameters i)
    (pi : b.piLower ≤ π ∧ π ≤ b.piUpper)
    -- analytic premises
    (premise : CellProfilePremise (History.point h hv) M b w γ cf)
    -- modelling premises
    (slices : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (w c).start (w c).stop,
      SharpSlice (History.point h hv) (shear (cf m t)) γ (layerScale b (w c)) b.shear) :
    PortFamily (History.point h hv) cf M (fun c => (w c).start) (fun c => (w c).stop)
      (fun _ _ => b.budget * (1 + b.young) + b.surface) (fun c m => (w c).rate m) X G :=
  portFamily_of_relaxation h hv M b w cf reserve X G basis route.layer (route.modes basis)
    history (route.relax basis pi premise.profile) parameters pi premise slices

/-- **The family of any route on the slab.** Kernel rows: the basis rows, the route's cell rows,
the history rows, the moment containment rows. Alignment: the lane parameters, the pi words.
Analytic premises: `StepAt`. Modelling premises: the slab slices. -/
theorem portFamily_of_route_slab (h : History.Data) (hv : h.Valid) (M : ℕ) (b : SharpBasis)
    (w : ℕ → SharpCell) (cf : Fin 3 → ℝ → DriftCoefficients) (reserve X G : ℝ)
    -- kernel rows
    (basis : SharpBasisRows b) (route : RouteRows b w M)
    (history : SharpHistoryRows w M reserve X G) (moments : MomentTableRows b.lower b.upper)
    -- alignment
    (parameters : ∀ i, (h.parameters i : ℝ) = b.parameters i)
    (pi : b.piLower ≤ π ∧ π ≤ b.piUpper)
    -- analytic premises
    (step : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (w c).start (w c).stop,
      StepAt (History.point h hv) (frequency m) b (cf m t) t)
    -- modelling premises
    (slices : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (w c).start (w c).stop,
      SharpSliceSlab (History.point h hv) (shear (cf m t)) (layerScale b (w c)) b.shear) :
    PortFamily (History.point h hv) cf M (fun c => (w c).start) (fun c => (w c).stop)
      (fun _ _ => b.budget * (1 + b.young) + b.surface) (fun c m => (w c).rate m) X G :=
  portFamily_of_relaxation_slab h hv M b w cf reserve X G basis route.layer (route.modes basis)
    history (route.relax basis pi (erfcProfile_of_rows moments)) parameters pi step slices

/-- **The family of any route on the step profile.** Kernel rows: the basis rows, the route's
cell rows, the history rows, the moment containment rows. Alignment: the lane parameters, the pi
words. Modelling premises: `profile` on the certificate cells. -/
theorem portFamily_of_route_step (h : History.Data) (hv : h.Valid) (M : ℕ) (b : SharpBasis)
    (w : ℕ → SharpCell) (cf : Fin 3 → ℝ → DriftCoefficients) (reserve X G : ℝ)
    -- kernel rows
    (basis : SharpBasisRows b) (route : RouteRows b w M)
    (history : SharpHistoryRows w M reserve X G) (moments : MomentTableRows b.lower b.upper)
    -- alignment
    (parameters : ∀ i, (h.parameters i : ℝ) = b.parameters i)
    (pi : b.piLower ≤ π ∧ π ≤ b.piUpper)
    -- modelling premises
    (profile : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (w c).start (w c).stop,
      cf m t = modelCoefficients (h.parameters 5)
        (profileCoefficients (originalPoint (h.cell 0) (h.cell_valid hv 0)) (h.parameters 5)
          (frequency m) b.shear t)) :
    PortFamily (History.point h hv) cf M (fun c => (w c).start) (fun c => (w c).stop)
      (fun _ _ => b.budget * (1 + b.young) + b.surface) (fun c m => (w c).rate m) X G :=
  portFamily_of_route_slab h hv M b w cf reserve X G basis route history moments parameters pi
    (stepAt_of_profile h hv basis parameters route.layer profile)
    (slabSlices_of_laminar h hv basis route.layer
      (laminar_of_profile h hv parameters route.layer profile))

/-- **The landed form of `profile`.** The modelling premise of `sharp_checked_height_bound_step`,
read on the radius cells `n < N`, is the premise `profile` here, read on the certificate cells:
the radius cells of the tiling fill the certificate cells (`RadiusTiling.history_ae_cells`). -/
theorem cellProfile_of_radius (h : History.Data) (hv : h.Valid) (initial : ℚ) {N M : ℕ}
    {b : SharpBasis} {w : ℕ → SharpCell} {cf : Fin 3 → ℝ → DriftCoefficients} {reserve X G : ℝ}
    {D s : ℕ → ℝ} {cell : ℕ → ℕ} (route : RouteRows b w M)
    (history : SharpHistoryRows w M reserve X G)
    (tiling : RadiusTiling N M (fun c => (w c).start) (fun c => (w c).stop) D s cell)
    (origin : (initial : ℝ) = 0) (durations : ∀ n, n < N → (h.duration n : ℝ) = D n)
    (profile : ∀ n, n < N → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)), cf m t = modelCoefficients (h.parameters 5)
        (profileCoefficients (originalPoint (h.cell 0) (h.cell_valid hv 0)) (h.parameters 5)
          (frequency m) b.shear t)) :
    ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (w c).start (w c).stop,
      cf m t = modelCoefficients (h.parameters 5)
        (profileCoefficients (originalPoint (h.cell 0) (h.cell_valid hv 0)) (h.parameters 5)
          (frequency m) b.shear t) :=
  fun c hc m along => tiling.history_ae_cells h hv initial history.first history.contact
    (fun c hc => (route.layer c hc).interval.le) origin durations
    (fun n hn => profile n hn m along) c hc

/-! ### The height bound of any route -/

/-- **The height bound of any route, premises assumed.** The theorem the radius entry reads on
every route. Hypotheses by group. Kernel rows: the basis rows, the route's cell rows, the
history rows, the radius rows and their time rows. Alignment: the lane parameters, the pi words,
`initial = 0`, the charge and duration words, exact joins. Analytic premises:
`CellProfilePremise`. Modelling premises: the slices, the actual solution, the entry premise.
Words not checked here: allowance words above the drift allowances and their quadrature. Then
on every radius cell the joint height error root is at most `H`. -/
theorem route_height_bound (h : History.Data) (hv : h.Valid) (initial : ℚ) (N M : ℕ)
    (b : SharpBasis) (w : ℕ → SharpCell) {γ : ℝ → ℝ} (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m)) (reserve X G : ℝ)
    {e H : ℝ} {I K D R A B Ba s : ℕ → ℝ} {cell : ℕ → ℕ} (allowance : ℕ → Fin 3 → ℝ)
    -- kernel rows
    (basis : SharpBasisRows b) (route : RouteRows b w M)
    (history : SharpHistoryRows w M reserve X G)
    (radius : DriftRadiusRows N e I K D R A B Ba G H)
    (tiling : RadiusTiling N M (fun c => (w c).start) (fun c => (w c).stop) D s cell)
    -- alignment
    (parameters : ∀ i, (h.parameters i : ℝ) = b.parameters i)
    (pi : b.piLower ≤ π ∧ π ≤ b.piUpper) (origin : (initial : ℝ) = 0)
    (charges : ∀ n, n < N → ((h.cell n).I : ℝ) = I n ∧ ((h.cell n).K : ℝ) = K n ∧
      (h.duration n : ℝ) = D n)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    -- analytic premises
    (premise : CellProfilePremise (History.point h hv) M b w γ cf)
    -- modelling premises
    (slices : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (w c).start (w c).stop,
      SharpSlice (History.point h hv) (shear (cf m t)) γ (layerScale b (w c)) b.shear)
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (start : errorRoot h hv initial U 0 (initial : ℝ) ≤ e)
    -- words not checked here
    (allowed : ∀ n, n < N → ∀ m, driftAllowance (h.cell n) (h.cell_valid hv n) m
      (semanticStart h initial n) (cf m) ≤ allowance n m)
    (quadrature : ∀ n, n < N → Real.sqrt (∑ m, allowance n m ^ 2) / Real.sqrt 2 ≤ Ba n) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤ H :=
  family_radius_height_bound h hv initial N M cf τ u U allowance
    (portFamily_of_route h hv M b w cf reserve X G basis route history parameters pi premise
      slices)
    radius tiling origin charges joined allowed quadrature solution start

/-- **The height bound of any route on the step profile, allowances checked.** Hypotheses by
group.

Kernel rows: the basis rows, the route's cell rows (`RouteRows`), the history rows, the moment
containment rows, the separated pi words, per certificate cell and along-wind mode the
closed-form rows of its physical layer words `pw c m` with the roots `roots c m`, the radius rows
and their time rows, per radius cell and along-wind mode the allowance kernel rows at the words
of its certificate cell, the per-cell joint row.

Alignment: the lane parameters, `initial = 0`, the charge and duration words, exact joins.

Modelling premises: `profile` at almost every time of each certificate cell, the actual solution,
the entry premise.

Then on every radius cell the joint height error root is at most `H`. -/
theorem route_step_checked_height_bound (h : History.Data) (hv : h.Valid) (initial : ℚ)
    (N M : ℕ) (b : SharpBasis) (w : ℕ → SharpCell) (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m)) (reserve X G : ℝ)
    {e H : ℝ} {I K D R A B Ba s : ℕ → ℝ} {cell : ℕ → ℕ} (pw : ℕ → Fin 3 → LayerWords)
    (roots : ℕ → Fin 3 → LayerRoots) (node : ℕ → Fin 3 → Fin 10)
    (r : ℕ → Fin 3 → AllowanceRoots) (a : ℕ → Fin 3 → ℝ)
    -- kernel rows
    (basis : SharpBasisRows b) (route : RouteRows b w M)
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
    (profile : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (w c).start (w c).stop,
      cf m t = modelCoefficients (h.parameters 5)
        (profileCoefficients (originalPoint (h.cell 0) (h.cell_valid hv 0)) (h.parameters 5)
          (frequency m) b.shear t))
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (start : errorRoot h hv initial U 0 (initial : ℝ) ≤ e) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤ H := by
  have family := portFamily_of_route_step h hv M b w cf reserve X G basis route history moments
    parameters separated.pi profile
  have inside := family.inside tiling h hv initial origin fun n hn => (charges n hn).2.2
  exact family_checked_height_bound h hv initial N M cf
    (fun m t => profileCoefficients (originalPoint (h.cell 0) (h.cell_valid hv 0))
      (h.parameters 5) (frequency m) b.shear t) τ u U (fun n m => pw (cell n) m)
    (fun n m => node (cell n) m) r a family radius tiling allowances joint origin charges joined
    (physicalLayer_of_profile h hv initial basis separated parameters route.layer closed inside
      profile) solution start

/-- **The declared time defect of any route on the step profile.** Hypotheses by group.

Kernel rows: the basis rows, the route's cell rows, the history rows, the moment containment
rows, the separated pi words, the closed-form rows of the physical layer words `pw c m` of every
certificate cell, the declared radius rows and their time rows; per radius cell the charge and
price rows of every mode, per along-wind mode the allowance kernel rows at the words of its
certificate cell, the traction, mismatch and speed rows (`k0² s² ≤ speed n m ²` at the words of
the certificate cell), the crosswind words.

Alignment: the lane parameters, `initial = 0`, the charge, kinematic and duration words, exact
joins.

Modelling premises: `profile` at almost every time of each certificate cell, the actual solution,
the entry premise.

Then on every radius cell the joint height error root is at most `H`. -/
theorem route_step_defect_height_bound (h : History.Data) (hv : h.Valid) (initial : ℚ)
    (N M : ℕ) (b : SharpBasis) (w : ℕ → SharpCell) (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m)) (reserve X G : ℝ)
    {e H : ℝ} {I K D R S Ta A B Za s : ℕ → ℝ} {T Z : ℕ → Fin 3 → ℝ} {cell : ℕ → ℕ}
    (words : ℕ → Fin 3 → Fin 2 → Fin 3 → Primal) (Im ρ speed : ℕ → Fin 3 → ℝ)
    (pw : ℕ → Fin 3 → LayerWords) (roots : ℕ → Fin 3 → LayerRoots)
    (node : ℕ → Fin 3 → Fin 10) (r : ℕ → Fin 3 → AllowanceRoots) (a : ℕ → Fin 3 → ℝ)
    -- kernel rows
    (basis : SharpBasisRows b) (route : RouteRows b w M)
    (history : SharpHistoryRows w M reserve X G) (moments : MomentTableRows b.lower b.upper)
    (separated : PiSeparated b)
    (closed : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 →
      LayerClosedRows b (w c) (frequency m) (roots c m) (pw c m))
    (radius : DeclaredRadiusRows N e I K D R S Ta A B Za T Z G H)
    (tiling : RadiusTiling N M (fun c => (w c).start) (fun c => (w c).stop) D s cell)
    (charge : ∀ n, n < N → ∀ m, (modeDeclaredI (h.cell n) m (words n m) : ℝ) ≤ Im n m)
    (price : ∀ n, n < N → ∀ m, 0 ≤ ρ n m ∧
      (h.duration n : ℝ) * declaredKinetic (h.cell n) m (words n m) ≤ ρ n m ^ 2)
    (allowances : ∀ n, n < N → ∀ m, m ≠ 1 →
      AllowanceKernelRows (h.cell n) m (pw (cell n) m) (node (cell n) m) (r n m) (a n m))
    (traction : ∀ n, n < N → ∀ m, m ≠ 1 →
      0 ≤ speed n m ∧ (r n m).traction * speed n m * (r n m).height ≤ T n m)
    (mismatch : ∀ n, n < N → ∀ m, m ≠ 1 → a n m + ρ n m ≤ Z n m)
    (crosswind : ∀ n, n < N → 0 ≤ T n 1 ∧ ρ n 1 ≤ Z n 1)
    (speedRow : ∀ n, n < N → ∀ m, m ≠ 1 →
      b.base ^ 2 * speedSquare b (w (cell n)) ≤ speed n m ^ 2)
    -- alignment
    (parameters : ∀ i, (h.parameters i : ℝ) = b.parameters i) (origin : (initial : ℝ) = 0)
    (sums : ∀ n, n < N → ∑ m, Im n m = I n ∧ ((h.cell n).K : ℝ) = K n ∧
      (h.duration n : ℝ) = D n)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    -- modelling premises
    (profile : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (w c).start (w c).stop,
      cf m t = modelCoefficients (h.parameters 5)
        (profileCoefficients (originalPoint (h.cell 0) (h.cell_valid hv 0)) (h.parameters 5)
          (frequency m) b.shear t))
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (start : errorRoot h hv initial U 0 (initial : ℝ) ≤ e) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤ H := by
  have family := portFamily_of_route_step h hv M b w cf reserve X G basis route history moments
    parameters separated.pi profile
  have inside := family.inside tiling h hv initial origin fun n hn => (sums n hn).2.2
  have step := stepAt_of_profile h hv basis parameters route.layer profile
  exact family_defect_height_bound h hv initial N M cf
    (fun m t => profileCoefficients (originalPoint (h.cell 0) (h.cell_valid hv 0))
      (h.parameters 5) (frequency m) b.shear t) τ u U words Im ρ speed
    (fun n m => pw (cell n) m) (fun n m => node (cell n) m) r a family radius tiling charge price
    allowances traction mismatch crosswind origin sums joined
    (physicalLayer_of_profile h hv initial basis separated parameters route.layer closed inside
      profile)
    (surfaceWord_of_step h hv initial basis separated.pi route.layer inside step
      fun n hn m along => ⟨(traction n hn m along).1, speedRow n hn m along⟩)
    solution start

/-! ### The combinations a kernel discharges today -/

/-- **Atlas, kinetic rows, step profile, checked allowances.** `route_step_checked_height_bound`
on the atlas route. Hypotheses by group. Kernel rows: the basis rows; `AtlasRows` once; per
certificate cell `AtlasKernelRows` at its candidate (the layer rows, the bracket and
interpolation rows or the norm fallback, the kinetic rows of both along-wind modes); the history
rows; the moment containment rows; the separated pi words; the closed-form rows of the physical
layer words; the radius rows and their time rows; the allowance kernel rows and the joint row.
Alignment: the lane parameters, `initial = 0`, the charge and duration words, exact joins.
Modelling premises: `profile`, the actual solution, the entry premise. Nothing else is
unchecked. -/
theorem atlas_step_checked_height_bound (h : History.Data) (hv : h.Valid) (initial : ℚ)
    (N M J : ℕ) (b : SharpBasis) (atlas : ℕ → AtlasNode) (nodeCert : ℕ → Certificate)
    (w : ℕ → SharpCell) (index : ℕ → ℕ) (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m)) (reserve X G : ℝ)
    {e H : ℝ} {I K D R A B Ba s : ℕ → ℝ} {cell : ℕ → ℕ} (pw : ℕ → Fin 3 → LayerWords)
    (roots : ℕ → Fin 3 → LayerRoots) (node : ℕ → Fin 3 → Fin 10)
    (r : ℕ → Fin 3 → AllowanceRoots) (a : ℕ → Fin 3 → ℝ)
    -- kernel rows
    (basis : SharpBasisRows b) (table : AtlasRows b atlas nodeCert J)
    (cells : ∀ c, c < M → AtlasKernelRows b atlas J (w c) (index c))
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
    (profile : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (w c).start (w c).stop,
      cf m t = modelCoefficients (h.parameters 5)
        (profileCoefficients (originalPoint (h.cell 0) (h.cell_valid hv 0)) (h.parameters 5)
          (frequency m) b.shear t))
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (start : errorRoot h hv initial U 0 (initial : ℝ) ≤ e) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤ H :=
  route_step_checked_height_bound h hv initial N M b w cf τ u U reserve X G pw roots node r a
    basis (RouteRows.atlas J atlas nodeCert index table cells) history moments separated closed
    radius tiling allowances joint parameters origin charges joined profile solution start

/-- **Atlas, kinetic rows, step profile, declared time defect.**
`route_step_defect_height_bound` on the atlas route. Hypotheses by group. Kernel rows: the basis
rows; `AtlasRows` once; `AtlasKernelRows` per certificate cell; the history rows; the moment
containment rows; the separated pi words; the closed-form rows of the physical layer words; the
declared radius rows and their time rows; the charge, price, allowance, traction, mismatch,
speed and crosswind rows. Alignment: the lane parameters, `initial = 0`, the charge, kinematic
and duration words, exact joins. Modelling premises: `profile`, the actual solution, the entry
premise. Nothing else is unchecked. -/
theorem atlas_step_defect_height_bound (h : History.Data) (hv : h.Valid) (initial : ℚ)
    (N M J : ℕ) (b : SharpBasis) (atlas : ℕ → AtlasNode) (nodeCert : ℕ → Certificate)
    (w : ℕ → SharpCell) (index : ℕ → ℕ) (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m)) (reserve X G : ℝ)
    {e H : ℝ} {I K D R S Ta A B Za s : ℕ → ℝ} {T Z : ℕ → Fin 3 → ℝ} {cell : ℕ → ℕ}
    (words : ℕ → Fin 3 → Fin 2 → Fin 3 → Primal) (Im ρ speed : ℕ → Fin 3 → ℝ)
    (pw : ℕ → Fin 3 → LayerWords) (roots : ℕ → Fin 3 → LayerRoots)
    (node : ℕ → Fin 3 → Fin 10) (r : ℕ → Fin 3 → AllowanceRoots) (a : ℕ → Fin 3 → ℝ)
    -- kernel rows
    (basis : SharpBasisRows b) (table : AtlasRows b atlas nodeCert J)
    (cells : ∀ c, c < M → AtlasKernelRows b atlas J (w c) (index c))
    (history : SharpHistoryRows w M reserve X G) (moments : MomentTableRows b.lower b.upper)
    (separated : PiSeparated b)
    (closed : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 →
      LayerClosedRows b (w c) (frequency m) (roots c m) (pw c m))
    (radius : DeclaredRadiusRows N e I K D R S Ta A B Za T Z G H)
    (tiling : RadiusTiling N M (fun c => (w c).start) (fun c => (w c).stop) D s cell)
    (charge : ∀ n, n < N → ∀ m, (modeDeclaredI (h.cell n) m (words n m) : ℝ) ≤ Im n m)
    (price : ∀ n, n < N → ∀ m, 0 ≤ ρ n m ∧
      (h.duration n : ℝ) * declaredKinetic (h.cell n) m (words n m) ≤ ρ n m ^ 2)
    (allowances : ∀ n, n < N → ∀ m, m ≠ 1 →
      AllowanceKernelRows (h.cell n) m (pw (cell n) m) (node (cell n) m) (r n m) (a n m))
    (traction : ∀ n, n < N → ∀ m, m ≠ 1 →
      0 ≤ speed n m ∧ (r n m).traction * speed n m * (r n m).height ≤ T n m)
    (mismatch : ∀ n, n < N → ∀ m, m ≠ 1 → a n m + ρ n m ≤ Z n m)
    (crosswind : ∀ n, n < N → 0 ≤ T n 1 ∧ ρ n 1 ≤ Z n 1)
    (speedRow : ∀ n, n < N → ∀ m, m ≠ 1 →
      b.base ^ 2 * speedSquare b (w (cell n)) ≤ speed n m ^ 2)
    -- alignment
    (parameters : ∀ i, (h.parameters i : ℝ) = b.parameters i) (origin : (initial : ℝ) = 0)
    (sums : ∀ n, n < N → ∑ m, Im n m = I n ∧ ((h.cell n).K : ℝ) = K n ∧
      (h.duration n : ℝ) = D n)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    -- modelling premises
    (profile : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (w c).start (w c).stop,
      cf m t = modelCoefficients (h.parameters 5)
        (profileCoefficients (originalPoint (h.cell 0) (h.cell_valid hv 0)) (h.parameters 5)
          (frequency m) b.shear t))
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (start : errorRoot h hv initial U 0 (initial : ℝ) ≤ e) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤ H :=
  route_step_defect_height_bound h hv initial N M b w cf τ u U reserve X G words Im ρ speed pw
    roots node r a basis (RouteRows.atlas J atlas nodeCert index table cells) history moments
    separated closed radius tiling charge price allowances traction mismatch crosswind speedRow
    parameters origin sums joined profile solution start

/-- **Matrix, kinetic rows, step profile, declared time defect.**
`route_step_defect_height_bound` on the kinetic matrix route: every certificate cell in
`SharpKernelRowsKinetic` (curvature cells enter through `RouteRows.of_forms`). Hypotheses by
group as `atlas_step_defect_height_bound`, with the kinetic cell rows in place of the atlas and
atlas cell rows. -/
theorem kinetic_step_defect_height_bound (h : History.Data) (hv : h.Valid) (initial : ℚ)
    (N M : ℕ) (b : SharpBasis) (w : ℕ → SharpCell) (cert : ℕ → Certificate)
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m)) (reserve X G : ℝ)
    {e H : ℝ} {I K D R S Ta A B Za s : ℕ → ℝ} {T Z : ℕ → Fin 3 → ℝ} {cell : ℕ → ℕ}
    (words : ℕ → Fin 3 → Fin 2 → Fin 3 → Primal) (Im ρ speed : ℕ → Fin 3 → ℝ)
    (pw : ℕ → Fin 3 → LayerWords) (roots : ℕ → Fin 3 → LayerRoots)
    (node : ℕ → Fin 3 → Fin 10) (r : ℕ → Fin 3 → AllowanceRoots) (a : ℕ → Fin 3 → ℝ)
    -- kernel rows
    (basis : SharpBasisRows b) (cells : ∀ c, c < M → SharpKernelRowsKinetic b (w c) (cert c))
    (history : SharpHistoryRows w M reserve X G) (moments : MomentTableRows b.lower b.upper)
    (separated : PiSeparated b)
    (closed : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 →
      LayerClosedRows b (w c) (frequency m) (roots c m) (pw c m))
    (radius : DeclaredRadiusRows N e I K D R S Ta A B Za T Z G H)
    (tiling : RadiusTiling N M (fun c => (w c).start) (fun c => (w c).stop) D s cell)
    (charge : ∀ n, n < N → ∀ m, (modeDeclaredI (h.cell n) m (words n m) : ℝ) ≤ Im n m)
    (price : ∀ n, n < N → ∀ m, 0 ≤ ρ n m ∧
      (h.duration n : ℝ) * declaredKinetic (h.cell n) m (words n m) ≤ ρ n m ^ 2)
    (allowances : ∀ n, n < N → ∀ m, m ≠ 1 →
      AllowanceKernelRows (h.cell n) m (pw (cell n) m) (node (cell n) m) (r n m) (a n m))
    (traction : ∀ n, n < N → ∀ m, m ≠ 1 →
      0 ≤ speed n m ∧ (r n m).traction * speed n m * (r n m).height ≤ T n m)
    (mismatch : ∀ n, n < N → ∀ m, m ≠ 1 → a n m + ρ n m ≤ Z n m)
    (crosswind : ∀ n, n < N → 0 ≤ T n 1 ∧ ρ n 1 ≤ Z n 1)
    (speedRow : ∀ n, n < N → ∀ m, m ≠ 1 →
      b.base ^ 2 * speedSquare b (w (cell n)) ≤ speed n m ^ 2)
    -- alignment
    (parameters : ∀ i, (h.parameters i : ℝ) = b.parameters i) (origin : (initial : ℝ) = 0)
    (sums : ∀ n, n < N → ∑ m, Im n m = I n ∧ ((h.cell n).K : ℝ) = K n ∧
      (h.duration n : ℝ) = D n)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    -- modelling premises
    (profile : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (w c).start (w c).stop,
      cf m t = modelCoefficients (h.parameters 5)
        (profileCoefficients (originalPoint (h.cell 0) (h.cell_valid hv 0)) (h.parameters 5)
          (frequency m) b.shear t))
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (start : errorRoot h hv initial U 0 (initial : ℝ) ≤ e) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤ H :=
  route_step_defect_height_bound h hv initial N M b w cf τ u U reserve X G words Im ρ speed pw
    roots node r a basis (RouteRows.kinetic cert cells) history moments separated closed radius
    tiling charge price allowances traction mismatch crosswind speedRow parameters origin sums
    joined profile solution start

end

end Navier.FreeSurface.PiecewiseCharge.DriftFamilyRoutes

/-! Axiom pins. -/

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftFamilyRoutes.RouteRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftFamilyRoutes.RouteRows

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftFamilyRoutes.RouteRows.of_forms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftFamilyRoutes.RouteRows.of_forms

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftFamilyRoutes.RouteRows.layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftFamilyRoutes.RouteRows.layer

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftFamilyRoutes.RouteRows.modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftFamilyRoutes.RouteRows.modes

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftFamilyRoutes.RouteRows.relax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftFamilyRoutes.RouteRows.relax

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftFamilyRoutes.portFamily_of_route' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftFamilyRoutes.portFamily_of_route

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftFamilyRoutes.portFamily_of_route_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftFamilyRoutes.portFamily_of_route_slab

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftFamilyRoutes.portFamily_of_route_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftFamilyRoutes.portFamily_of_route_step

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftFamilyRoutes.cellProfile_of_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftFamilyRoutes.cellProfile_of_radius

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftFamilyRoutes.route_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftFamilyRoutes.route_height_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftFamilyRoutes.route_step_checked_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftFamilyRoutes.route_step_checked_height_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftFamilyRoutes.route_step_defect_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftFamilyRoutes.route_step_defect_height_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftFamilyRoutes.atlas_step_checked_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftFamilyRoutes.atlas_step_checked_height_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftFamilyRoutes.atlas_step_defect_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftFamilyRoutes.atlas_step_defect_height_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftFamilyRoutes.kinetic_step_defect_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftFamilyRoutes.kinetic_step_defect_height_bound
