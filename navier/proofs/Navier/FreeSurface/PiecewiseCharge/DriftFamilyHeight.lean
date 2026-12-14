import Navier.FreeSurface.PiecewiseCharge.DriftPortFamily
import Navier.FreeSurface.PiecewiseCharge.DeclaredDefect

/-! The drift radius over any port family.

The radius reads of a growth certificate only a `PortFamily`. Here each radius route is stated
once over a family, on the radius cells of a `RadiusTiling` of its certificate cells, with the
conclusion `heightErrorRoot ≤ H` on every radius cell:

* plain: the growth-free recursion checked by `DriftRadiusRows`, with allowance words above the
  drift allowances (`family_radius_height_bound`) or with the allowance kernel rows
  `AllowanceKernelRows` and the joint row under the physical layer premise
  (`family_checked_height_bound`);
* declared, root form: `DeclaredRadiusRows` with the declared data `DeclaredCells`
  (`family_declared_height_bound`);
* declared time defect, no surrogate: the declared data from rows on the `Primal` words of the
  reference's stepper (`defectCells_of_rows`: charge, price, allowance, traction and mismatch rows,
  the crosswind words) and `DeclaredRadiusRows` (`family_defect_height_bound`).

The landed final theorems are these at the family of the matrix route. `radius_height_bound`
and `declared_radius_height_bound` are generic in the ports and are read as they stand.
`sharp_radius_height_bound`, `sharp_checked_height_bound` and `sharp_defect_height_bound` read
the matrix ports inside their proofs (through `sharp_refined_height_history_final` and
`sharp_refined_declared_height_history`); their allowance and declared parts are re-derived here
from the landed lemmas (`allowed_of_rows`, `readersBelow_of_moments`,
`AllowanceKernelRows.allowanceRows`, `cellTraction_le_of_rows`, `cellTraction_crosswind`,
`cellMismatch_le_of_rows_without_surrogate`, `cellMismatch_crosswind_le`,
`declaredCells_of_words`). The allowance and layer words here are indexed by the radius cell;
the landed ones at the words of the certificate cell are the instance `pw n m = pw' (cell n) m`. -/

namespace Navier.FreeSurface.PiecewiseCharge.DriftFamilyHeight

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
open Navier.Semantics.DriftRows Navier.Semantics.DriftAllowanceBound
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open TensorCell PhysicalModeAdapter ModalCandidate ModalMoments EnergyHistory
open DriftEnvelope DriftHistory DriftRefinedHistory DriftAllowanceRows
open DriftRadiusMeaning DriftReaders DriftCheckedHeight DriftDeclared DriftDeclaredHistory
open DeclaredCharge DeclaredDefect DriftPortFamily
open History (semanticStart semanticStart_real_succ errorRoot)

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-! ### The plain radius -/

/-- **The radius rows over a port family.** Hypotheses by group. Ports: a `PortFamily` at the
point of the history. Kernel rows: the radius rows over the radius cells `n < N` at the family's
growth word `G` and their time rows on the family's certificate cells (`RadiusTiling`).
Alignment: the history starting at `initial = 0`, the charge and duration words of each radius
cell those of the history, exact joins. Words not checked here: allowance words above the drift
allowances and their quadrature below `Ba n`. Modelling premises: the actual solution on each
radius cell and the entry premise `errorRoot ≤ e`. Then on every radius cell the joint height
error root is at most `H`. -/
theorem family_radius_height_bound (h : History.Data) (hv : h.Valid) (initial : ℚ) (N M : ℕ)
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    {t0 t1 : ℕ → ℝ} {ε κ : ℕ → Fin 3 → ℝ} {X G : ℝ}
    {e H : ℝ} {I K D R A B Ba s : ℕ → ℝ} {cell : ℕ → ℕ} (allowance : ℕ → Fin 3 → ℝ)
    -- ports
    (family : PortFamily (History.point h hv) cf M t0 t1 ε κ X G)
    -- kernel rows
    (radius : DriftRadiusRows N e I K D R A B Ba G H)
    (tiling : RadiusTiling N M t0 t1 D s cell)
    -- alignment
    (origin : (initial : ℝ) = 0)
    (charges : ∀ n, n < N → ((h.cell n).I : ℝ) = I n ∧ ((h.cell n).K : ℝ) = K n ∧
      (h.duration n : ℝ) = D n)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    -- words not checked here
    (allowed : ∀ n, n < N → ∀ m, driftAllowance (h.cell n) (h.cell_valid hv n) m
      (semanticStart h initial n) (cf m) ≤ allowance n m)
    (quadrature : ∀ n, n < N → Real.sqrt (∑ m, allowance n m ^ 2) / Real.sqrt 2 ≤ Ba n)
    -- modelling premises
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (start : errorRoot h hv initial U 0 (initial : ℝ) ≤ e) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤ H := by
  intro n hn t ht
  exact (PortFamily.height_history h hv initial N M cf τ u U family cell
    (family.inside tiling h hv initial origin fun n hn => (charges n hn).2.2) solution joined
    allowance allowed R (radius.entry_of h hv initial U start)
    (radius.outward h allowance charges quadrature) n hn t ht).trans radius.readout

/-- **The checked radius over a port family.** `family_radius_height_bound` with the allowance
words checked by the allowance kernel. Hypotheses by group. Ports: a `PortFamily`. Kernel rows:
the radius rows and their time rows; per radius cell `n < N` and along-wind mode the allowance
kernel rows at the physical layer words `pw n m`, the node `node n m` of their level, the roots
`r n m` and the allowance word `a n m`; per radius cell the joint row `0 ≤ Ba n`,
`a n 0 ^ 2 + a n 2 ^ 2 ≤ 2 Ba n ^ 2`. Alignment: `initial = 0`, the charge and duration words,
exact joins. Physical layer premise: per radius cell and along-wind mode, almost everywhere, the
model coefficients are `modelCoefficients k0` of physical coefficients obeying
`PhysicalLayerAt` at `pw n m`. Modelling premises: the actual solution and the entry premise. -/
theorem family_checked_height_bound (h : History.Data) (hv : h.Valid) (initial : ℚ) (N M : ℕ)
    (cf physical : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    {t0 t1 : ℕ → ℝ} {ε κ : ℕ → Fin 3 → ℝ} {X G : ℝ}
    {e H : ℝ} {I K D R A B Ba s : ℕ → ℝ} {cell : ℕ → ℕ} (pw : ℕ → Fin 3 → LayerWords)
    (node : ℕ → Fin 3 → Fin 10) (r : ℕ → Fin 3 → AllowanceRoots) (a : ℕ → Fin 3 → ℝ)
    -- ports
    (family : PortFamily (History.point h hv) cf M t0 t1 ε κ X G)
    -- kernel rows
    (radius : DriftRadiusRows N e I K D R A B Ba G H)
    (tiling : RadiusTiling N M t0 t1 D s cell)
    (allowances : ∀ n, n < N → ∀ m, m ≠ 1 → AllowanceKernelRows (h.cell n) m (pw n m)
      (node n m) (r n m) (a n m))
    (joint : ∀ n, n < N → 0 ≤ Ba n ∧ a n 0 ^ 2 + a n 2 ^ 2 ≤ 2 * Ba n ^ 2)
    -- alignment
    (origin : (initial : ℝ) = 0)
    (charges : ∀ n, n < N → ((h.cell n).I : ℝ) = I n ∧ ((h.cell n).K : ℝ) = K n ∧
      (h.duration n : ℝ) = D n)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    -- physical layer premise
    (layer : ∀ n, n < N → ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)),
        cf m t = modelCoefficients (h.parameters 5) (physical m t) ∧
          PhysicalLayerAt (originalPoint (h.cell n) (h.cell_valid hv n)) (h.parameters 5)
            (frequency m) (physical m t) (pw n m))
    -- modelling premises
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (start : errorRoot h hv initial U 0 (initial : ℝ) ≤ e) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤ H := by
  have hk0 : (0 : ℝ) < h.parameters 5 := by exact_mod_cast hv.1 5
  have succ (n : ℕ) := semanticStart_real_succ h initial n
  set a' : ℕ → Fin 3 → ℝ := fun n m => if m = 1 then 0 else a n m with ha'
  have allowed (n : ℕ) (hn : n < N) (m : Fin 3) :
      driftAllowance (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) (cf m) ≤
        a' n m :=
    allowed_of_rows (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) cf
      (fun m => modelWords (h.parameters 5) (pw n m))
      (fun m => readerMoments (h.cell n) m (node n m)) (r n) (a' n)
      (by
        intro m along
        have e := layer n hn m along
        rw [succ] at e
        filter_upwards [e] with t premise
        rw [premise.1]
        exact premise.2.model hk0)
      (fun m along => readersBelow_of_moments (h.cell n) (h.cell_valid hv n) m
        (semanticStart h initial n) (node n m) (allowances n hn m along).levelRow)
      (by
        intro m along
        have rows := (allowances n hn m along).allowanceRows (h.cell_valid hv n) along
        simp only [ha', if_neg along]
        exact rows)
      (by simp [ha']) m
  have quadrature (n : ℕ) (hn : n < N) :
      Real.sqrt (∑ m, a' n m ^ 2) / Real.sqrt 2 ≤ Ba n := by
    refine quadrature_of_row (joint n hn).1 ?_
    simp only [ha', Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, if_false, if_true]
    have := (joint n hn).2
    norm_num
    linarith
  exact family_radius_height_bound h hv initial N M cf τ u U a' family radius tiling origin
    charges joined allowed quadrature solution start

/-! ### The declared radius -/

/-- **The declared radius over a port family, traction inside the root.** Hypotheses by group.
Ports: a `PortFamily`. Kernel rows: the declared radius rows (`DeclaredRadiusRows`) at the
family's growth word and their time rows. Alignment: `initial = 0`, the charge words of the
cells the sums of their declared charges, the kinematic and duration words those of the history,
exact joins. Declared data: `DeclaredCells` on the radius cells. Modelling premises: the actual
solution and the entry premise. Then on every radius cell the joint height error root is at
most `H`. -/
theorem family_declared_height_bound (h : History.Data) (hv : h.Valid) (initial : ℚ) (N M : ℕ)
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    (lam : ℕ → (m : Fin 3) → ℝ → H (History.point h hv) (frequency m)) (Im : ℕ → Fin 3 → ℝ)
    {t0 t1 : ℕ → ℝ} {ε κ : ℕ → Fin 3 → ℝ} {X G : ℝ}
    {e H : ℝ} {I K D R S Ta A B Za s : ℕ → ℝ} {T Z : ℕ → Fin 3 → ℝ} {cell : ℕ → ℕ}
    -- ports
    (family : PortFamily (History.point h hv) cf M t0 t1 ε κ X G)
    -- kernel rows
    (radius : DeclaredRadiusRows N e I K D R S Ta A B Za T Z G H)
    (tiling : RadiusTiling N M t0 t1 D s cell)
    -- alignment
    (origin : (initial : ℝ) = 0)
    (sums : ∀ n, n < N → ∑ m, Im n m = I n ∧ ((h.cell n).K : ℝ) = K n ∧
      (h.duration n : ℝ) = D n)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    -- declared data
    (declared : DeclaredCells h hv initial N cf lam Im T Z)
    -- modelling premises
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (start : errorRoot h hv initial U 0 (initial : ℝ) ≤ e) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤ H :=
  declared_radius_height_bound h hv initial N M joined cf τ u U solution cell t0 t1
    (family.inside tiling h hv initial origin fun n hn => (sums n hn).2.2) family.ordered
    (fun c => ![ε c 0, 0, ε c 2]) (fun c => ![κ c 0, 0, κ c 2])
    (fun c m => Real.exp (![κ c 0, 0, κ c 2] m * (t1 c - t0 c))) (fun c => max (κ c 0) (κ c 2))
    family.cellPort family.dominated lam Im T Z declared X G family.exponent family.range
    family.growth radius sums start

/-! ### The declared time defect -/

/-- **The declared data of a time defect from rows.** The declared words `Λ n m` of every radius
cell and mode, with no surrogate. Kernel rows: per radius cell `n < N` the charge words
`Im n m ≥ modeDeclaredI` and the price rows `ρ n m ≥ 0`, `D n · declaredKinetic ≤ ρ n m ^ 2` of
every mode; per along-wind mode the allowance kernel rows at the physical layer words `pw n m`
of the true coefficients, the traction row `r_T s r_η ≤ T n m` at the model surface word
`s = speed n m ≥ 0` and the mismatch row `a n m + ρ n m ≤ Z n m`; on the crosswind mode
`0 ≤ T n 1` and `ρ n 1 ≤ Z n 1`. Layer premises: `PhysicalLayerAt` at `pw n m` and the model
surface speed below `speed n m`, almost everywhere on each radius cell. Modelling premise: the
actual solution (its coefficients are measurable and bounded). Then the declared loads of the
words are the declared data `DeclaredCells` with charges `Im`, tractions `T` and mismatches
`Z`. -/
theorem defectCells_of_rows (h : History.Data) (hv : h.Valid) (initial : ℚ) (N : ℕ)
    (cf physical : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    {T Z : ℕ → Fin 3 → ℝ} (words : ℕ → Fin 3 → Fin 2 → Fin 3 → Primal)
    (Im ρ speed : ℕ → Fin 3 → ℝ) (pw : ℕ → Fin 3 → LayerWords) (node : ℕ → Fin 3 → Fin 10)
    (r : ℕ → Fin 3 → AllowanceRoots) (a : ℕ → Fin 3 → ℝ)
    -- kernel rows
    (charge : ∀ n, n < N → ∀ m, (modeDeclaredI (h.cell n) m (words n m) : ℝ) ≤ Im n m)
    (price : ∀ n, n < N → ∀ m, 0 ≤ ρ n m ∧
      (h.duration n : ℝ) * declaredKinetic (h.cell n) m (words n m) ≤ ρ n m ^ 2)
    (allowances : ∀ n, n < N → ∀ m, m ≠ 1 →
      AllowanceKernelRows (h.cell n) m (pw n m) (node n m) (r n m) (a n m))
    (traction : ∀ n, n < N → ∀ m, m ≠ 1 →
      0 ≤ speed n m ∧ (r n m).traction * speed n m * (r n m).height ≤ T n m)
    (mismatch : ∀ n, n < N → ∀ m, m ≠ 1 → a n m + ρ n m ≤ Z n m)
    (crosswind : ∀ n, n < N → 0 ≤ T n 1 ∧ ρ n 1 ≤ Z n 1)
    -- layer premises
    (layer : ∀ n, n < N → ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)),
        cf m t = modelCoefficients (h.parameters 5) (physical m t) ∧
          PhysicalLayerAt (originalPoint (h.cell n) (h.cell_valid hv n)) (h.parameters 5)
            (frequency m) (physical m t) (pw n m))
    (surfaceWord : ∀ n, n < N → ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)), |surface (cf m t)| ≤ speed n m)
    -- modelling premises
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n) :
    DeclaredCells h hv initial N cf
      (fun n m => declaredLoad (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n)
        (words n m)) Im T Z := by
  have hk0 : (0 : ℝ) < h.parameters 5 := by exact_mod_cast hv.1 5
  have succ (n : ℕ) := semanticStart_real_succ h initial n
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
  exact declaredCells_of_words h hv initial N cf words Im T Z charge tractions mismatches

/-- **The declared time defect over a port family.** `family_declared_height_bound` at the
declared data of `defectCells_of_rows`: every word of every radius cell checked by rows, no
surrogate, no projection remainder assumed. Hypotheses by group. Ports: a `PortFamily`. Kernel
rows: the declared radius rows and their time rows; the charge, price, allowance, traction,
mismatch and crosswind rows of `defectCells_of_rows`. Alignment: `initial = 0`, the charge,
kinematic and duration words, exact joins. Layer premises: as `defectCells_of_rows`. Modelling
premises: the actual solution and the entry premise. Then on every radius cell the joint height
error root is at most `H`. -/
theorem family_defect_height_bound (h : History.Data) (hv : h.Valid) (initial : ℚ) (N M : ℕ)
    (cf physical : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    {t0 t1 : ℕ → ℝ} {ε κ : ℕ → Fin 3 → ℝ} {X G : ℝ}
    {e H : ℝ} {I K D R S Ta A B Za s : ℕ → ℝ} {T Z : ℕ → Fin 3 → ℝ} {cell : ℕ → ℕ}
    (words : ℕ → Fin 3 → Fin 2 → Fin 3 → Primal) (Im ρ speed : ℕ → Fin 3 → ℝ)
    (pw : ℕ → Fin 3 → LayerWords) (node : ℕ → Fin 3 → Fin 10) (r : ℕ → Fin 3 → AllowanceRoots)
    (a : ℕ → Fin 3 → ℝ)
    -- ports
    (family : PortFamily (History.point h hv) cf M t0 t1 ε κ X G)
    -- kernel rows
    (radius : DeclaredRadiusRows N e I K D R S Ta A B Za T Z G H)
    (tiling : RadiusTiling N M t0 t1 D s cell)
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
    (origin : (initial : ℝ) = 0)
    (sums : ∀ n, n < N → ∑ m, Im n m = I n ∧ ((h.cell n).K : ℝ) = K n ∧
      (h.duration n : ℝ) = D n)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    -- layer premises
    (layer : ∀ n, n < N → ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)),
        cf m t = modelCoefficients (h.parameters 5) (physical m t) ∧
          PhysicalLayerAt (originalPoint (h.cell n) (h.cell_valid hv n)) (h.parameters 5)
            (frequency m) (physical m t) (pw n m))
    (surfaceWord : ∀ n, n < N → ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)), |surface (cf m t)| ≤ speed n m)
    -- modelling premises
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (start : errorRoot h hv initial U 0 (initial : ℝ) ≤ e) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤ H :=
  family_declared_height_bound h hv initial N M cf τ u U _ Im family radius tiling origin sums
    joined (defectCells_of_rows h hv initial N cf physical τ u U words Im ρ speed pw node r a
      charge price allowances traction mismatch crosswind layer surfaceWord solution)
    solution start

end

end Navier.FreeSurface.PiecewiseCharge.DriftFamilyHeight

/-! Axiom pins. -/

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftFamilyHeight.family_radius_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftFamilyHeight.family_radius_height_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftFamilyHeight.family_checked_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftFamilyHeight.family_checked_height_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftFamilyHeight.family_declared_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftFamilyHeight.family_declared_height_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftFamilyHeight.defectCells_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftFamilyHeight.defectCells_of_rows

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftFamilyHeight.family_defect_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftFamilyHeight.family_defect_height_bound
