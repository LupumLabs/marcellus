import Navier.FreeSurface.PiecewiseCharge.DriftAtlasHistory
import Navier.FreeSurface.PiecewiseCharge.DriftDeclaredHistory
import Navier.Semantics.DriftSlabKinetic

/-! The ports of a growth certificate: one interface between the certification of the cells and
the drift radius.

A growth certificate gives per certificate cell `[t0 c, t1 c]`, `c < M`, and along-wind mode
`m ∈ {0, 2}` a checked port of the drift load (`CellPort`) at share `ε c m` and rate `κ c m`,
and the history rows: the cells start at `0` and meet end to end, the joint exponent over the
per-cell maximum `∑_c max (κ c 0) (κ c 2) (t1 c - t0 c) ≤ X ≤ 1` and `1 + X + X ^ 2 ≤ G`
(`PortFamily`). The crosswind mode carries the port at share and rate zero
(`PortFamily.cellPort`). These are the port hypotheses of `refined_height_history` and of
`refined_declared_height_history`, which become statements about a family
(`PortFamily.height_history`, `PortFamily.declared_height_history`); the radius reads nothing
else of the certificate (`DriftFamilyHeight`).

Per cell the main bound comes from a relaxation `|a β (f)| ≤ b ‖f'‖² + k ‖f‖²` of the shape on
`[0, 16]` and the kinetic rate rows (`kinetic_cellPort`; on slab slices
`kinetic_cellPort_slab`, by `DriftSlabKinetic`). The relaxation comes from the matrix
certificate of the cell (`relaxation_of_matrix_cell`, the pencil and TAIL rows of
`SharpCellRows`) or from the similarity atlas (`relaxation_of_atlas_cell`). The curvature rate
rows pass the kinetic rows (`SharpKernelRows.kinetic`), so the landed matrix route is an
instance of the kinetic one (`portFamily_of_matrix`). Two premise strengths here, the third in
`DriftPortStep`:

* assumed: `ErfcProfile γ`, `StepAt` and `SharpSlice` at `γ` (`CellProfilePremise`, `slices`);
* slab: the shape `γ = erfc (· / 2)` from `MomentTableRows` (a kernel row), `StepAt` and
  `SharpSliceSlab`.

Premises are read at almost every time of each certificate cell; they restrict to every radius
cell inside (`ae_restrict_cell`). -/

namespace Navier.FreeSurface.PiecewiseCharge.DriftPortFamily

open Set Filter MeasureTheory Finset Real
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceModeWeakEnergy
open Navier.Semantics.FreeSurfaceCellCertificate
open Navier.Semantics.DriftLoad Navier.Semantics.DriftPort Navier.Semantics.DriftRows
open Navier.Semantics.DriftGalerkin Navier.Semantics.DefiniteCertificate
open Navier.Semantics.DriftSharp Navier.Semantics.DriftSharpPort Navier.Semantics.DriftAssembly
open Navier.Semantics.DriftRelaxation (width)
open Navier.Semantics.DriftSharpMeaning Navier.Semantics.DriftSharpKinetic
open Navier.Semantics.DriftRelaxationAtlas Navier.Semantics.DriftSlabKinetic
open Navier.Semantics.ErfcShape Navier.Semantics.DriftSlab
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open TensorCell PhysicalModeAdapter ModalCandidate EnergyHistory
open DriftEnvelope DriftSharpEnvelope DriftHistory DriftSharpKernel DriftRefinedHistory
open DriftSharpKineticKernel DriftAtlasHistory DriftDeclaredHistory
open History (semanticStart semanticStart_real_succ errorRoot)

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-! ### The family -/

/-- **The ports of a growth certificate.** Certificate cells `[t0 c, t1 c]`, `c < M`, from `0`
and end to end; per cell and along-wind mode a checked port of the drift load of `cf m` at the
point `p`, share `ε c m`, rate `κ c m` and growth word `exp (κ c m (t1 c - t0 c))`; the joint
exponent over the per-cell maximum of the two along-wind rates at most `X ≤ 1`, and
`1 + X + X ^ 2 ≤ G`. -/
structure PortFamily (p : Point) (cf : Fin 3 → ℝ → DriftCoefficients) (M : ℕ) (t0 t1 : ℕ → ℝ)
    (ε κ : ℕ → Fin 3 → ℝ) (X G : ℝ) : Prop where
  first : t0 0 = 0
  contact : ∀ c, c + 1 < M → t0 (c + 1) = t1 c
  ordered : ∀ c, c < M → t0 c ≤ t1 c
  ports : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 →
    CellPort p (frequency m) (cf m) (t0 c) (t1 c) (ε c m) (κ c m)
      (Real.exp (κ c m * (t1 c - t0 c)))
  exponent : ∑ c ∈ Finset.range M, max (κ c 0) (κ c 2) * (t1 c - t0 c) ≤ X
  range : X ≤ 1
  growth : 1 + X + X ^ 2 ≤ G

section Family

variable {p : Point} {cf : Fin 3 → ℝ → DriftCoefficients} {M : ℕ} {t0 t1 : ℕ → ℝ}
variable {ε κ : ℕ → Fin 3 → ℝ} {X G : ℝ}

/-- **All three modes.** The along-wind modes carry the family's ports, the crosswind mode
`(0, 2)` the port at share and rate zero (`crosswind_port`). -/
theorem PortFamily.cellPort (family : PortFamily p cf M t0 t1 ε κ X G) :
    ∀ c, c < M → ∀ m, CellPort p (frequency m) (cf m) (t0 c) (t1 c) (![ε c 0, 0, ε c 2] m)
      (![κ c 0, 0, κ c 2] m) (Real.exp (![κ c 0, 0, κ c 2] m * (t1 c - t0 c))) := by
  intro c hc m
  fin_cases m
  · exact family.ports c hc 0 (by decide)
  · exact
      { port := fun e => crosswind_port p (frequency 1) frequency_one_crosswind (cf 1) e
        half := by norm_num
        rate := le_rfl
        growth := fun s _ t _ _ => by simp }
  · exact family.ports c hc 2 (by decide)

/-- The rates of all three modes are below the per-cell maximum of the along-wind rates. -/
theorem PortFamily.dominated (family : PortFamily p cf M t0 t1 ε κ X G) :
    ∀ c, c < M → ∀ m, ![κ c 0, 0, κ c 2] m ≤ max (κ c 0) (κ c 2) := by
  intro c hc m
  fin_cases m
  · exact le_max_left _ _
  · exact (family.ports c hc 0 (by decide)).rate.trans (le_max_left _ _)
  · exact le_max_right _ _

/-- **The family on the radius cells.** The time rows of the radius (`RadiusTiling`), the
history starting at `initial = 0` and the duration words of the history put radius cell `n`
inside certificate cell `cell n < M`. -/
theorem PortFamily.inside (family : PortFamily p cf M t0 t1 ε κ X G) {N : ℕ} {D s : ℕ → ℝ}
    {cell : ℕ → ℕ} (tiling : RadiusTiling N M t0 t1 D s cell) (h : History.Data) (hv : h.Valid)
    (initial : ℚ) (origin : (initial : ℝ) = 0)
    (durations : ∀ n, n < N → (h.duration n : ℝ) = D n) :
    ∀ n, n < N → cell n < M ∧ t0 (cell n) ≤ semanticStart h initial n ∧
      (semanticStart h initial (n + 1) : ℝ) ≤ t1 (cell n) :=
  tiling.history_inside h hv initial family.first family.contact origin durations

end Family

/-! ### The refined histories as statements about a family -/

/-- **The drift height history over a port family.** `refined_height_history_final` with the
ports, rates, exponent and growth word of the family: per radius cell `n < N` inside certificate
cell `cell n`, the actual solution, the drift allowances and the growth-free recursion; exact
joins and the entry once. Then on every radius cell the joint height error root is at most
`G R N`. -/
theorem PortFamily.height_history (h : History.Data) (hv : h.Valid) (initial : ℚ) (N M : ℕ)
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    {t0 t1 : ℕ → ℝ} {ε κ : ℕ → Fin 3 → ℝ} {X G : ℝ}
    (family : PortFamily (History.point h hv) cf M t0 t1 ε κ X G) (cell : ℕ → ℕ)
    (inside : ∀ n, n < N → cell n < M ∧ t0 (cell n) ≤ semanticStart h initial n ∧
      (semanticStart h initial (n + 1) : ℝ) ≤ t1 (cell n))
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    (allowance : ℕ → Fin 3 → ℝ)
    (allowed : ∀ n, n < N → ∀ m, driftAllowance (h.cell n) (h.cell_valid hv n) m
      (semanticStart h initial n) (cf m) ≤ allowance n m)
    (R : ℕ → ℝ) (entry : errorRoot h hv initial U 0 (initial : ℝ) ≤ R 0)
    (outward : ∀ n, n < N → Real.sqrt (R n ^ 2 + ((h.cell n).I : ℝ) / 2) +
      Real.sqrt ((h.duration n : ℝ) * ((h.cell n).K : ℝ) / 2) +
      Real.sqrt (∑ m, allowance n m ^ 2) / Real.sqrt 2 ≤ R (n + 1)) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤
        G * R N :=
  refined_height_history_final h hv initial N M joined cf τ u U solution cell t0 t1 inside
    family.ordered (fun c => ![ε c 0, 0, ε c 2]) (fun c => ![κ c 0, 0, κ c 2])
    (fun c m => Real.exp (![κ c 0, 0, κ c 2] m * (t1 c - t0 c))) (fun c => max (κ c 0) (κ c 2))
    family.cellPort family.dominated allowance allowed R entry outward X G family.exponent
    family.range family.growth

/-- **The declared height history over a port family.** `refined_declared_height_history_final`
with the ports, rates, exponent and growth word of the family: the declared data of the radius
cells and the declared step in place of the allowances and the growth-free recursion. -/
theorem PortFamily.declared_height_history (h : History.Data) (hv : h.Valid) (initial : ℚ)
    (N M : ℕ) (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    {t0 t1 : ℕ → ℝ} {ε κ : ℕ → Fin 3 → ℝ} {X G : ℝ}
    (family : PortFamily (History.point h hv) cf M t0 t1 ε κ X G) (cell : ℕ → ℕ)
    (inside : ∀ n, n < N → cell n < M ∧ t0 (cell n) ≤ semanticStart h initial n ∧
      (semanticStart h initial (n + 1) : ℝ) ≤ t1 (cell n))
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    (lam : ℕ → (m : Fin 3) → ℝ → H (History.point h hv) (frequency m)) (I T Z : ℕ → Fin 3 → ℝ)
    (declared : DeclaredCells h hv initial N cf lam I T Z)
    (R : ℕ → ℝ) (entry : errorRoot h hv initial U 0 (initial : ℝ) ≤ R 0)
    (outward : ∀ n, n < N → DeclaredStep (R n) (R (n + 1)) (∑ m, I n m)
      ((h.duration n : ℝ) * ((h.cell n).K : ℝ)) (T n) (Z n)) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤
        G * R N :=
  refined_declared_height_history_final h hv initial N M joined cf τ u U solution cell t0 t1
    inside family.ordered (fun c => ![ε c 0, 0, ε c 2]) (fun c => ![κ c 0, 0, κ c 2])
    (fun c m => Real.exp (![κ c 0, 0, κ c 2] m * (t1 c - t0 c))) (fun c => max (κ c 0) (κ c 2))
    family.cellPort family.dominated lam I T Z declared R entry outward X G family.exponent
    family.range family.growth

/-! ### A family from the history rows -/

/-- **The range of a cell from the history rows.** With nonnegative along-wind rates and
ordered cells, each `κ D` is one term of the history's exponent: `κ D ≤ X ≤ 1`. -/
theorem _root_.Navier.FreeSurface.PiecewiseCharge.DriftSharpKernel.SharpHistoryRows.cell_range
    {w : ℕ → SharpCell} {M : ℕ} {reserve X G : ℝ} (history : SharpHistoryRows w M reserve X G)
    (rate : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → 0 ≤ (w c).rate m)
    (ordered : ∀ c, c < M → (w c).start ≤ (w c).stop) :
    ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → (w c).rate m * ((w c).stop - (w c).start) ≤ 1 := by
  intro c hc m along
  have part (j : ℕ) (hj : j ∈ Finset.range M) :
      0 ≤ max ((w j).rate 0) ((w j).rate 2) * ((w j).stop - (w j).start) :=
    mul_nonneg ((rate j (mem_range.mp hj) 0 (by decide)).trans (le_max_left _ _))
      (sub_nonneg.mpr (ordered j (mem_range.mp hj)))
  have single := single_le_sum part (mem_range.mpr hc)
  have mode : (w c).rate m * ((w c).stop - (w c).start) ≤
      max ((w c).rate 0) ((w c).rate 2) * ((w c).stop - (w c).start) := by
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (ordered c hc))
    fin_cases m
    · exact le_max_left _ _
    · exact absurd rfl along
    · exact le_max_right _ _
  linarith [history.exponent, history.reserveWord, history.range]

/-- **A family from per-cell ports.** The history rows on the cell words `w c` and the ports of
every certificate cell and along-wind mode, at the cell's rate words, give the family. -/
theorem PortFamily.of_history {p : Point} {cf : Fin 3 → ℝ → DriftCoefficients} {M : ℕ}
    {w : ℕ → SharpCell} {reserve X G : ℝ} {ε : ℕ → Fin 3 → ℝ}
    (history : SharpHistoryRows w M reserve X G)
    (ordered : ∀ c, c < M → (w c).start ≤ (w c).stop)
    (ports : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → CellPort p (frequency m) (cf m) (w c).start
      (w c).stop (ε c m) ((w c).rate m) (Real.exp ((w c).rate m * ((w c).stop - (w c).start)))) :
    PortFamily p cf M (fun c => (w c).start) (fun c => (w c).stop) ε (fun c m => (w c).rate m)
      X G where
  first := history.first
  contact := history.contact
  ordered := ordered
  ports := ports
  exponent := by linarith [history.exponent, history.reserveWord]
  range := history.range
  growth := history.growth

/-! ### The relaxation of a cell -/

/-- **The relaxation of a matrix cell.** The basis rows, the pi words, the erfc premise of the
shape and the cell rows of `SharpCellRows` (enclosure, definiteness, norm, margin and TAIL rows)
give the relaxation of the cell at `(a1, d / t1, k)` on `[0, 16]`. -/
theorem relaxation_of_matrix_cell {b : SharpBasis} {w : SharpCell} {cert : Certificate}
    {γ : ℝ → ℝ} (basis : SharpBasisRows b) (pi : b.piLower ≤ π ∧ π ≤ b.piUpper)
    (profile : ErfcProfile γ b.lower b.upper) (rows : SharpCellRows b w cert) :
    RelaxationBound γ 16 w.scale (b.budget / w.stop) w.relaxed := by
  have t1 := rows.stopWord
  have sharp := sharpProfile_of_erfc basis pi profile
  have norm : w.scale ^ 2 * b.normConstant ≤ 4 * w.norm ^ 2 := by
    have hπ := basis.piUpperWord
    have key : w.scale ^ 2 * b.normConstant * b.piUpper =
        b.piUpper * w.scale ^ 2 - 2 * w.scale ^ 2 := by
      unfold SharpBasis.normConstant
      field_simp
    refine le_of_mul_le_mul_right ?_ hπ
    rw [key]
    linarith [rows.norm]
  have tail : TailRow w.lam w.relaxed w.norm (b.budget / w.stop) (1 / 150) := by
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ t1]
      linarith [rows.margin]
    · have e : (w.relaxed - w.lam) * (b.budget / w.stop - w.norm * (1 / 150)) =
          (w.relaxed - w.lam) * (150 * b.budget - w.norm * w.stop) / (150 * w.stop) := by
        field_simp
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith [rows.tail]
  intro f
  exact scalar_relaxation_of_certificate (N := 80) (L := 16) (by norm_num) (by norm_num)
    sharp.continuous sharp.near rows.normWord norm (by rw [width_kernel]; norm_num) cert
    (sharpBox_of_kernel rows profile) rows.definite tail f

/-! ### The port of one cell -/

/-- **The kinetic port of a cell.** At the model point of the history, the basis rows, the
layer rows of a certificate cell and the kinetic rows of an along-wind mode, its range row
`κ (t1 - t0) ≤ 1`, the erfc premise and any relaxation of the shape at the cell's words, with
`StepAt` and the slice at almost every time of the cell, give the checked port at share
`d (1 + θ) + e2`, rate `κ` and growth word `exp (κ (t1 - t0))`. -/
theorem kinetic_cellPort (h : History.Data) (hv : h.Valid) {b : SharpBasis} {w : SharpCell}
    {γ : ℝ → ℝ} (cf : Fin 3 → ℝ → DriftCoefficients) {m : Fin 3} (along : m ≠ 1)
    (basis : SharpBasisRows b) (layer : LayerCellRows b w)
    (mode : SharpModeRowsKinetic b w (frequency m) (w.jet m) (w.coupling m) (w.surface m)
      (w.rate m))
    (parameters : ∀ i, (h.parameters i : ℝ) = b.parameters i)
    (pi : b.piLower ≤ π ∧ π ≤ b.piUpper) (range : w.rate m * (w.stop - w.start) ≤ 1)
    (profile : ErfcProfile γ b.lower b.upper)
    (relax : RelaxationBound γ 16 w.scale (b.budget / w.stop) w.relaxed)
    (step : ∀ᵐ t ∂timeMeasure w.start w.stop,
      StepAt (History.point h hv) (frequency m) b (cf m t) t)
    (slices : ∀ᵐ t ∂timeMeasure w.start w.stop,
      SharpSlice (History.point h hv) (shear (cf m t)) γ (layerScale b w) b.shear) :
    CellPort (History.point h hv) (frequency m) (cf m) w.start w.stop
      (b.budget * (1 + b.young) + b.surface) (w.rate m)
      (Real.exp (w.rate m * (w.stop - w.start))) := by
  have upto : ∀ᵐ t ∂timeMeasure w.start w.stop, t ≤ w.stop :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => ht.2
  exact (kinetic_cellPort_of_relaxation (History.point h hv) (frequency m) rfl
    (kineticLayerRows_of_kernel (h.cell 0) (h.cell_valid hv 0) parameters basis layer along mode
      range le_rfl)
    (sharpProfile_of_erfc basis pi profile).far relax slices
    ((step.and upto).mono fun t ⟨s, ht⟩ => jet_word_of_layer basis layer pi s ht)
    ((step.and upto).mono fun t ⟨s, ht⟩ =>
      lift_word_of_layer basis layer pi (DriftSharpKernel.windWave_along along) s ht)
    ((step.and upto).mono fun t ⟨s, ht⟩ => surface_word_of_step basis pi s ht)).withExp rfl

/-- **The kinetic port of a cell on the slab.** As `kinetic_cellPort` with slab slices and a
relaxation of `γ = erfc (· / 2)`; the shape's moments are not read (`DriftSlabKinetic`). -/
theorem kinetic_cellPort_slab (h : History.Data) (hv : h.Valid) {b : SharpBasis} {w : SharpCell}
    (cf : Fin 3 → ℝ → DriftCoefficients) {m : Fin 3} (along : m ≠ 1)
    (basis : SharpBasisRows b) (layer : LayerCellRows b w)
    (mode : SharpModeRowsKinetic b w (frequency m) (w.jet m) (w.coupling m) (w.surface m)
      (w.rate m))
    (parameters : ∀ i, (h.parameters i : ℝ) = b.parameters i)
    (pi : b.piLower ≤ π ∧ π ≤ b.piUpper) (range : w.rate m * (w.stop - w.start) ≤ 1)
    (relax : RelaxationBound shape 16 w.scale (b.budget / w.stop) w.relaxed)
    (step : ∀ᵐ t ∂timeMeasure w.start w.stop,
      StepAt (History.point h hv) (frequency m) b (cf m t) t)
    (slices : ∀ᵐ t ∂timeMeasure w.start w.stop,
      SharpSliceSlab (History.point h hv) (shear (cf m t)) (layerScale b w) b.shear) :
    CellPort (History.point h hv) (frequency m) (cf m) w.start w.stop
      (b.budget * (1 + b.young) + b.surface) (w.rate m)
      (Real.exp (w.rate m * (w.stop - w.start))) := by
  have upto : ∀ᵐ t ∂timeMeasure w.start w.stop, t ≤ w.stop :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => ht.2
  exact (kinetic_cellPort_of_relaxation_slab (History.point h hv) (frequency m) rfl
    (kineticLayerRows_of_kernel (h.cell 0) (h.cell_valid hv 0) parameters basis layer along mode
      range le_rfl)
    (tailConstant_slab_kinetic basis pi) relax slices
    ((step.and upto).mono fun t ⟨s, ht⟩ => jet_word_of_layer basis layer pi s ht)
    ((step.and upto).mono fun t ⟨s, ht⟩ =>
      lift_word_of_layer basis layer pi (DriftSharpKernel.windWave_along along) s ht)
    ((step.and upto).mono fun t ⟨s, ht⟩ => surface_word_of_step basis pi s ht)).withExp rfl

/-! ### The premises on the certificate cells -/

/-- The analytic premises on the certificate cells `c < M` of words `w c`: the shape `γ` is the
erfc profile of `ErfcProfile` on the basis moment words, and at almost every time of each
certificate cell the coefficients of each along-wind mode obey `StepAt`. The certificate-cell
form of `StepProfilePremise`. -/
structure CellProfilePremise (p : Point) (M : ℕ) (b : SharpBasis) (w : ℕ → SharpCell)
    (γ : ℝ → ℝ) (cf : Fin 3 → ℝ → DriftCoefficients) : Prop where
  profile : ErfcProfile γ b.lower b.upper
  step : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (w c).start (w c).stop,
    StepAt p (frequency m) b (cf m t) t

/-! ### The families, premises assumed -/

/-- **A family from relaxations.** Hypotheses by group. Kernel rows: the basis rows, per
certificate cell `c < M` the layer rows and the kinetic rows of both along-wind modes, the
history rows. Relaxation: per cell a relaxation of the shape at the cell's words. Alignment:
the lane parameters, the pi words. Analytic premises: `CellProfilePremise`. Modelling premises:
the slices at the layer scale of each cell. -/
theorem portFamily_of_relaxation (h : History.Data) (hv : h.Valid) (M : ℕ) (b : SharpBasis)
    (w : ℕ → SharpCell) {γ : ℝ → ℝ} (cf : Fin 3 → ℝ → DriftCoefficients) (reserve X G : ℝ)
    -- kernel rows
    (basis : SharpBasisRows b) (layer : ∀ c, c < M → LayerCellRows b (w c))
    (modes : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → SharpModeRowsKinetic b (w c) (frequency m)
      ((w c).jet m) ((w c).coupling m) ((w c).surface m) ((w c).rate m))
    (history : SharpHistoryRows w M reserve X G)
    -- relaxation
    (relax : ∀ c, c < M → RelaxationBound γ 16 (w c).scale (b.budget / (w c).stop) (w c).relaxed)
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
  PortFamily.of_history history (fun c hc => (layer c hc).interval.le) fun c hc m along =>
    kinetic_cellPort h hv cf along basis (layer c hc) (modes c hc m along) parameters pi
      (history.cell_range (fun c hc m along => (modes c hc m along).rateWord.le)
        (fun c hc => (layer c hc).interval.le) c hc m along)
      premise.profile (relax c hc) (premise.step c hc m along) (slices c hc m along)

/-- **The family of the kinetic matrix route.** Hypotheses by group. Kernel rows: the basis
rows, the kinetic rows of every certificate cell (`SharpKernelRowsKinetic`), the history rows.
Alignment: the lane parameters, the pi words. Analytic premises: `CellProfilePremise`.
Modelling premises: the slices. -/
theorem portFamily_of_kinetic (h : History.Data) (hv : h.Valid) (M : ℕ) (b : SharpBasis)
    (w : ℕ → SharpCell) (cert : ℕ → Certificate) {γ : ℝ → ℝ}
    (cf : Fin 3 → ℝ → DriftCoefficients) (reserve X G : ℝ)
    -- kernel rows
    (basis : SharpBasisRows b) (cells : ∀ c, c < M → SharpKernelRowsKinetic b (w c) (cert c))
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
  portFamily_of_relaxation h hv M b w cf reserve X G basis (fun c hc => (cells c hc).cell.layer)
    (fun c hc => (cells c hc).modes) history
    (fun c hc => relaxation_of_matrix_cell basis pi premise.profile (cells c hc).cell) parameters
    pi premise slices

/-- **The family of the landed matrix route.** `portFamily_of_kinetic` on the curvature rows
(`SharpKernelRows`), which pass the kinetic rows. -/
theorem portFamily_of_matrix (h : History.Data) (hv : h.Valid) (M : ℕ) (b : SharpBasis)
    (w : ℕ → SharpCell) (cert : ℕ → Certificate) {γ : ℝ → ℝ}
    (cf : Fin 3 → ℝ → DriftCoefficients) (reserve X G : ℝ)
    -- kernel rows
    (basis : SharpBasisRows b) (cells : ∀ c, c < M → SharpKernelRows b (w c) (cert c))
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
  portFamily_of_kinetic h hv M b w cert cf reserve X G basis
    (fun c hc => (cells c hc).kinetic basis) history parameters pi premise slices

/-- **The family of the atlas route.** Hypotheses by group. Atlas rows, checked once: the basis
rows and `AtlasRows`. Kernel rows: per certificate cell the rows `AtlasKernelRows` at its
candidate `index c`, the history rows. Alignment: the lane parameters, the pi words. Analytic
premises: `CellProfilePremise`. Modelling premises: the slices. -/
theorem portFamily_of_atlas (h : History.Data) (hv : h.Valid) (M J : ℕ) (b : SharpBasis)
    (atlas : ℕ → AtlasNode) (nodeCert : ℕ → Certificate) (w : ℕ → SharpCell) (index : ℕ → ℕ)
    {γ : ℝ → ℝ} (cf : Fin 3 → ℝ → DriftCoefficients) (reserve X G : ℝ)
    -- atlas rows, checked once
    (basis : SharpBasisRows b) (table : AtlasRows b atlas nodeCert J)
    -- kernel rows
    (cells : ∀ c, c < M → AtlasKernelRows b atlas J (w c) (index c))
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
  portFamily_of_relaxation h hv M b w cf reserve X G basis (fun c hc => (cells c hc).cell.layer)
    (fun c hc => (cells c hc).modes) history
    (fun c hc => relaxation_of_atlas_cell basis pi premise.profile table (cells c hc).cell)
    parameters pi premise slices

/-! ### The families on the slab -/

/-- **A family from relaxations, on the slab.** As `portFamily_of_relaxation` with relaxations
of `γ = erfc (· / 2)`, `StepAt` as the only analytic premise and slab slices among the
modelling premises. -/
theorem portFamily_of_relaxation_slab (h : History.Data) (hv : h.Valid) (M : ℕ) (b : SharpBasis)
    (w : ℕ → SharpCell) (cf : Fin 3 → ℝ → DriftCoefficients) (reserve X G : ℝ)
    -- kernel rows
    (basis : SharpBasisRows b) (layer : ∀ c, c < M → LayerCellRows b (w c))
    (modes : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → SharpModeRowsKinetic b (w c) (frequency m)
      ((w c).jet m) ((w c).coupling m) ((w c).surface m) ((w c).rate m))
    (history : SharpHistoryRows w M reserve X G)
    -- relaxation
    (relax : ∀ c, c < M →
      RelaxationBound shape 16 (w c).scale (b.budget / (w c).stop) (w c).relaxed)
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
  PortFamily.of_history history (fun c hc => (layer c hc).interval.le) fun c hc m along =>
    kinetic_cellPort_slab h hv cf along basis (layer c hc) (modes c hc m along) parameters pi
      (history.cell_range (fun c hc m along => (modes c hc m along).rateWord.le)
        (fun c hc => (layer c hc).interval.le) c hc m along)
      (relax c hc) (step c hc m along) (slices c hc m along)

/-- **The family of the kinetic matrix route on the slab.** Kernel rows: the basis rows, the
kinetic rows of every certificate cell, the history rows and the moment containment rows
(`MomentTableRows`). Alignment: the lane parameters, the pi words. Analytic premises: `StepAt`.
Modelling premises: the slab slices. -/
theorem portFamily_of_kinetic_slab (h : History.Data) (hv : h.Valid) (M : ℕ) (b : SharpBasis)
    (w : ℕ → SharpCell) (cert : ℕ → Certificate) (cf : Fin 3 → ℝ → DriftCoefficients)
    (reserve X G : ℝ)
    -- kernel rows
    (basis : SharpBasisRows b) (cells : ∀ c, c < M → SharpKernelRowsKinetic b (w c) (cert c))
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
  portFamily_of_relaxation_slab h hv M b w cf reserve X G basis
    (fun c hc => (cells c hc).cell.layer) (fun c hc => (cells c hc).modes) history
    (fun c hc => relaxation_of_matrix_cell basis pi (erfcProfile_of_rows moments)
      (cells c hc).cell) parameters pi step slices

/-- **The family of the landed matrix route on the slab.** `portFamily_of_kinetic_slab` on the
curvature rows. -/
theorem portFamily_of_matrix_slab (h : History.Data) (hv : h.Valid) (M : ℕ) (b : SharpBasis)
    (w : ℕ → SharpCell) (cert : ℕ → Certificate) (cf : Fin 3 → ℝ → DriftCoefficients)
    (reserve X G : ℝ)
    -- kernel rows
    (basis : SharpBasisRows b) (cells : ∀ c, c < M → SharpKernelRows b (w c) (cert c))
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
  portFamily_of_kinetic_slab h hv M b w cert cf reserve X G basis
    (fun c hc => (cells c hc).kinetic basis) history moments parameters pi step slices

/-- **The family of the atlas route on the slab.** Atlas rows: the basis rows and `AtlasRows`.
Kernel rows: `AtlasKernelRows` per certificate cell, the history rows and the moment
containment rows. Alignment: the lane parameters, the pi words. Analytic premises: `StepAt`.
Modelling premises: the slab slices. -/
theorem portFamily_of_atlas_slab (h : History.Data) (hv : h.Valid) (M J : ℕ) (b : SharpBasis)
    (atlas : ℕ → AtlasNode) (nodeCert : ℕ → Certificate) (w : ℕ → SharpCell) (index : ℕ → ℕ)
    (cf : Fin 3 → ℝ → DriftCoefficients) (reserve X G : ℝ)
    -- atlas rows, checked once
    (basis : SharpBasisRows b) (table : AtlasRows b atlas nodeCert J)
    -- kernel rows
    (cells : ∀ c, c < M → AtlasKernelRows b atlas J (w c) (index c))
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
  portFamily_of_relaxation_slab h hv M b w cf reserve X G basis
    (fun c hc => (cells c hc).cell.layer) (fun c hc => (cells c hc).modes) history
    (fun c hc => relaxation_of_atlas_cell basis pi (erfcProfile_of_rows moments) table
      (cells c hc).cell) parameters pi step slices

end

end Navier.FreeSurface.PiecewiseCharge.DriftPortFamily

/-! Axiom pins. -/

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.PortFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.PortFamily

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.PortFamily.cellPort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.PortFamily.cellPort

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.PortFamily.dominated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.PortFamily.dominated

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.PortFamily.inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.PortFamily.inside

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.PortFamily.height_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.PortFamily.height_history

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.PortFamily.declared_height_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.PortFamily.declared_height_history

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftSharpKernel.SharpHistoryRows.cell_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftSharpKernel.SharpHistoryRows.cell_range

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.PortFamily.of_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.PortFamily.of_history

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.relaxation_of_matrix_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.relaxation_of_matrix_cell

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.kinetic_cellPort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.kinetic_cellPort

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.kinetic_cellPort_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.kinetic_cellPort_slab

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.CellProfilePremise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.CellProfilePremise

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.portFamily_of_relaxation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.portFamily_of_relaxation

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.portFamily_of_kinetic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.portFamily_of_kinetic

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.portFamily_of_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.portFamily_of_matrix

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.portFamily_of_atlas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.portFamily_of_atlas

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.portFamily_of_relaxation_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.portFamily_of_relaxation_slab

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.portFamily_of_kinetic_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.portFamily_of_kinetic_slab

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.portFamily_of_matrix_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.portFamily_of_matrix_slab

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.portFamily_of_atlas_slab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftPortFamily.portFamily_of_atlas_slab
