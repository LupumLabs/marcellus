import Navier.FreeSurface.PiecewiseCharge.DriftReaders
import Navier.FreeSurface.PiecewiseCharge.DriftRadiusMeaning

/-! The rows of the drift allowance kernel (`kernel/drift/sharp/allowance.rs`,
`allowance/rows.rs`) on real words, and the height bound with every allowance word checked.

Per along-wind mode `m` of a cell the kernel finds the node `j` of the split level, computes the
exact reader moments `readerMoments c m j` (`readers.rs`), scales the physical layer words to the
model point as `modelWords k0` (`k0 ^ 2` on weight, carry, cross, speed and far speed, `k0` on
mass and surface), and checks the root rows of `mode_rows` at the model point `h_m = k0 h`,
`ρ_m = ρ / k0`, `μ_m = k0 μ`, `|windWave| = 1` (`AllowanceKernelRows`); they are `AllowanceRows`
(`AllowanceKernelRows.allowanceRows`). The joint row `a_0 ^ 2 + a_2 ^ 2 ≤ 2 B ^ 2`, `B ≥ 0`, with
the crosswind allowance zero, is the quadrature. The physical layer premise of the kernel's
words (`PhysicalLayerAt`) gives the model `LayerAt` (`layerAt_model`). `sharp_checked_height_bound`
is `sharp_radius_height_bound` with the allowance rows, the crosswind word, the quadrature and
`ReadersBelow` (`readersBelow_of_moments`) discharged by the kernel's rows. -/

namespace Navier.FreeSurface.PiecewiseCharge.DriftCheckedHeight

open Set Filter MeasureTheory Finset Real
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfacePrimitive
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceModeWeakEnergy
open Navier.Semantics.FreeSurfaceCellCertificate
open Navier.Semantics.DriftKernel Navier.Semantics.DriftLoad Navier.Semantics.DriftPort
open Navier.Semantics.DriftSharp Navier.Semantics.DriftSharpPort
open Navier.Semantics.DriftSharpMeaning Navier.Semantics.DriftAllowanceBound
open Navier.Semantics.DefiniteCertificate
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open TensorCell PhysicalModeAdapter ModalCandidate EnergyHistory
open DriftEnvelope DriftHistory DriftSharpKernel DriftRefinedHistory DriftAllowanceRows
open DriftRadiusMeaning DriftReaders
open History (semanticStart semanticStart_real_succ errorRoot)

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-! ### The physical layer premise -/

/-- The physical layer premise of one mode at one time (`DriftLayerWordsV1`): the profile
functionals of physical coefficients `c` at the physical point `p`, with the carry and the lift
kernel at the wavenumber `k0 q`, below the physical words `w`. These are the hypotheses of
`layerAt_model`. -/
structure PhysicalLayerAt (p : Point) (k0 : ℝ) (k : Frequency) (c : DriftCoefficients)
    (w : LayerWords) : Prop where
  weightBound : ‖layerWeight p c‖ ^ 2 ≤ w.weight
  carryBound : ‖physicalCarry p k0 k c‖ ^ 2 ≤ w.carry
  crossBound : |inner ℝ (layerWeight p c) (physicalCarry p k0 k c)| ≤ w.cross
  speedBound : ∫ s, (1 - s) * speed c s ^ 2 ∂unitMeasure ≤ w.speed
  speedFarBound : ∫ s in Icc 0 w.level, (1 - s) * speed c s ^ 2 ∂unitMeasure ≤ w.speedFar
  shearBound : ∫ s, (1 - s) ^ 3 * shear c s ^ 2 ∂unitMeasure ≤ w.shear
  shearFarBound : ∫ s in Icc 0 w.level, (1 - s) ^ 3 * shear c s ^ 2 ∂unitMeasure ≤ w.shearFar
  massBound : ∫ s, |speed c s| * Real.sqrt (1 - s) ∂unitMeasure ≤ w.mass
  liftBound : Real.sqrt
    (‖(lift c).1.1 - ((k0 * waveNumber k) ^ 2 * p.1.depth) • Kstar (lift c).2.2‖ ^ 2 +
      ‖(lift c).1.2 + ((k0 * waveNumber k) ^ 2 * p.1.depth) • Kstar (lift c).2.1‖ ^ 2) ≤ w.lift
  surfaceBound : |surface c| ≤ w.surface

/-- The physical premise gives the layer of the model coefficients at the model words. -/
theorem PhysicalLayerAt.model {p : Point} {k0 : ℝ} (hk0 : 0 < k0) {k : Frequency}
    {c : DriftCoefficients} {w : LayerWords} (layer : PhysicalLayerAt p k0 k c w) :
    LayerAt (scaledPoint p k0 hk0) k (modelCoefficients k0 c) (modelWords k0 w) :=
  layerAt_model p k0 hk0 k c w layer.weightBound layer.carryBound layer.crossBound
    layer.speedBound layer.speedFarBound layer.shearBound layer.shearFarBound layer.massBound
    layer.liftBound layer.surfaceBound

/-! ### The kernel rows -/

/-- The model depth `h_m = k0 h` of a cell. -/
def modelDepth (c : CellData) : ℝ := (c.parameters 5 : ℝ) * c.parameters 0

/-- The model density `ρ_m = ρ / k0` of a cell. -/
def modelDensity (c : CellData) : ℝ := (c.parameters 1 : ℝ) / c.parameters 5

/-- The model viscosity `μ_m = k0 μ` of a cell. -/
def modelViscosity (c : CellData) : ℝ := (c.parameters 5 : ℝ) * c.parameters 2

private theorem point_depth (c : CellData) (hc : c.Valid) :
    (point c hc).1.depth = modelDepth c := rfl

private theorem point_density (c : CellData) (hc : c.Valid) :
    (point c hc).1.density = modelDensity c := rfl

private theorem point_viscosity (c : CellData) (hc : c.Valid) :
    (point c hc).1.viscosity = modelViscosity c := rfl

/-- The along-wind modes have `|windWave| = 1`. -/
theorem windWave_along {m : Fin 3} (along : m ≠ 1) : |windWave (frequency m)| = 1 := by
  fin_cases m
  · simp [windWave, frequency, waveX]
  · exact absurd rfl along
  · simp [windWave, frequency, waveX]

/-- The rows of the allowance kernel (`allowance/rows.rs`) for along-wind mode `m` of cell `c`
on real words, in refusal order: the split level of the physical layer words `w` is the mesh
node `j` (`level_node`), then the rows of `mode_rows` at the model point with the model words
`k0 ^ 2 W`, `k0 ^ 2 V`, `k0 ^ 2 X`, `k0 ^ 2 γ_1`, `k0 ^ 2 γ_1f`, `k0 m`, `k0 s` and the exact
moments `M = readerMoments c m j`, each root word nonnegative, and the allowance word `a` above
the total. -/
structure AllowanceKernelRows (c : CellData) (m : Fin 3) (w : LayerWords) (j : Fin 10)
    (r : AllowanceRoots) (a : ℝ) : Prop where
  levelRow : w.level * 2 ^ 32 = nodesQ32 j
  durationRow : 0 ≤ r.duration ∧ (c.duration : ℝ) ≤ r.duration ^ 2
  scaleRow : 0 ≤ r.scale ∧
    waveSquare (frequency m) * modelDepth c / modelDensity c ≤ r.scale ^ 2
  tractionRow : 0 ≤ r.traction ∧
    modelViscosity c ^ 2 * waveSquare (frequency m) ≤ 4 * r.traction ^ 4
  slopeRow : 0 ≤ r.slope ∧ (readerMoments c m j).slope ≤ r.slope ^ 2
  valueRow : 0 ≤ r.value ∧ (readerMoments c m j).value ≤ r.value ^ 2
  slopesRow : 0 ≤ r.slopes ∧ (readerMoments c m j).slopes ≤ r.slopes ^ 2
  heightRow : 0 ≤ r.height ∧ (readerMoments c m j).height ≤ r.height ^ 2
  leadRow : 0 ≤ r.lead ∧
    (modelDensity c / (waveSquare (frequency m) * modelDepth c)) ^ 2 *
        ((c.parameters 5 : ℝ) ^ 2 * w.weight) * (readerMoments c m j).slope +
      2 * (modelDensity c / (waveSquare (frequency m) * modelDepth c) *
        (modelDensity c * modelDepth c)) * ((c.parameters 5 : ℝ) ^ 2 * w.cross) *
        (r.slope * r.value) +
      (modelDensity c * modelDepth c) ^ 2 * ((c.parameters 5 : ℝ) ^ 2 * w.carry) *
        (readerMoments c m j).value ≤ r.lead ^ 2
  speedRow : 0 ≤ r.speed ∧
    (c.parameters 5 : ℝ) ^ 2 * w.speed * (readerMoments c m j).upper +
      (c.parameters 5 : ℝ) ^ 2 * w.speedFar * (readerMoments c m j).curvature ≤ r.speed ^ 2
  shearRow : 0 ≤ r.shear ∧
    (w.shear * (readerMoments c m j).upper + w.shearFar * (readerMoments c m j).curvature) / 2 ≤
      r.shear ^ 2
  total : r.traction * ((c.parameters 5 : ℝ) * w.surface) * r.height +
      r.scale * r.duration *
        (r.lead + modelDensity c / (waveSquare (frequency m) * modelDepth c) *
            (r.speed + modelDepth c * r.shear) +
          modelDensity c * modelDepth c * ((c.parameters 5 : ℝ) * w.mass * r.slopes) +
          modelDensity c / waveSquare (frequency m) * (w.lift * r.height)) ≤ a

/-- **The kernel rows are the allowance rows** of the model point, at the model words and the
exact moments. -/
theorem AllowanceKernelRows.allowanceRows {c : CellData} (hc : c.Valid) {m : Fin 3}
    (along : m ≠ 1) {w : LayerWords} {j : Fin 10} {r : AllowanceRoots} {a : ℝ}
    (rows : AllowanceKernelRows c m w j r a) :
    AllowanceRows (point c hc) (frequency m) (c.duration : ℝ) (modelWords (c.parameters 5) w)
      (readerMoments c m j) r a where
  durationRow := rows.durationRow
  scaleRow := by
    refine ⟨rows.scaleRow.1, ?_⟩
    have density : 0 < modelDensity c := div_pos (by exact_mod_cast hc.1 1)
      (by exact_mod_cast hc.1 5)
    have row := rows.scaleRow.2
    rw [div_le_iff₀ density] at row
    rw [point_depth, point_density]
    linarith
  tractionRow := by
    rw [point_viscosity]
    exact rows.tractionRow
  slopeRow := rows.slopeRow
  valueRow := rows.valueRow
  slopesRow := rows.slopesRow
  heightRow := rows.heightRow
  leadRow := by
    rw [point_depth, point_density]
    exact rows.leadRow
  speedRow := rows.speedRow
  shearRow := ⟨rows.shearRow.1, by
    have := rows.shearRow.2
    simp only [modelWords]
    linarith⟩
  total := by
    rw [windWave_along along, one_mul, one_mul, point_depth, point_density]
    simp only [modelWords]
    linarith [rows.total]

/-! ### The height bound with checked allowances -/

/-- **The height bound of a sharp drift history with checked allowances.** The hypotheses of
`sharp_radius_height_bound`, with the allowance rows, the crosswind word, the quadrature and
`ReadersBelow` given by the allowance kernel. Hypotheses by group.

Kernel rows: the basis rows, the rows of every certificate cell `c < M`, the history rows, the
radius rows and their time rows (`RadiusTiling`); per radius cell `n < N` and along-wind mode the
allowance kernel rows at the physical layer words `pw (cell n) m` of its certificate cell, the
node `node (cell n) m` of their level, the roots `r n m` and the allowance word `a n m`; per
radius cell the joint row `0 ≤ Ba n`, `a n 0 ^ 2 + a n 2 ^ 2 ≤ 2 Ba n ^ 2`. The crosswind mode
takes no word: its allowance is zero.

Alignment of the contact: the lane parameters, the history starting at `initial = 0`, the
charge and duration words of each radius cell those of the history, exact joins, and the pi
words.

Analytic premises: `StepProfilePremise` on the radius cells.

Physical layer premise: per radius cell and along-wind mode, almost everywhere on the cell, the
model coefficients are `modelCoefficients k0` of physical coefficients `physical m t` which obey
`PhysicalLayerAt` at the words of the certificate cell (words at its right end serve when the
functionals grow with time, `layer_ae_of_monotone`).

Modelling premises: the slices, the actual solution on each radius cell and the entry premise
`errorRoot ≤ e`.

Then on every radius cell `n < N` the joint height error root is at most `H`. -/
theorem sharp_checked_height_bound (h : History.Data) (hv : h.Valid) (initial : ℚ) (N M : ℕ)
    (b : SharpBasis) (w : ℕ → SharpCell) (cert : ℕ → Certificate) {γ : ℝ → ℝ}
    (cf physical : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m)) (reserve X G : ℝ)
    {e H : ℝ} {I K D R A B Ba s : ℕ → ℝ} {cell : ℕ → ℕ} (pw : ℕ → Fin 3 → LayerWords)
    (node : ℕ → Fin 3 → Fin 10) (r : ℕ → Fin 3 → AllowanceRoots) (a : ℕ → Fin 3 → ℝ)
    -- kernel rows
    (basis : SharpBasisRows b) (cells : ∀ c, c < M → SharpKernelRows b (w c) (cert c))
    (history : SharpHistoryRows w M reserve X G)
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
    (pi : b.piLower ≤ π ∧ π ≤ b.piUpper)
    -- analytic premises
    (premise : StepProfilePremise h hv initial N b γ cf)
    -- physical layer premise
    (layer : ∀ n, n < N → ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)),
        cf m t = modelCoefficients (h.parameters 5) (physical m t) ∧
          PhysicalLayerAt (originalPoint (h.cell n) (h.cell_valid hv n)) (h.parameters 5)
            (frequency m) (physical m t) (pw (cell n) m))
    -- modelling premises
    (slices : ∀ n, n < N → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)),
        SharpSlice (History.point h hv) (shear (cf m t)) γ (layerScale b (w (cell n))) b.shear)
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (start : errorRoot h hv initial U 0 (initial : ℝ) ≤ e) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤ H := by
  have hk0 : (0 : ℝ) < h.parameters 5 := by exact_mod_cast hv.1 5
  refine sharp_radius_height_bound h hv initial N M b w cert cf τ u U reserve X G
    (fun n m => modelWords (h.parameters 5) (pw (cell n) m))
    (fun n m => readerMoments (h.cell n) m (node (cell n) m)) r
    (fun n m => if m = 1 then 0 else a n m) basis cells history radius tiling ?_ ?_ ?_
    parameters origin charges joined pi premise ?_ ?_ slices solution start
  · intro n hn m along
    have rows := (allowances n hn m along).allowanceRows (h.cell_valid hv n) along
    rw [← (charges n hn).2.2, if_neg along]
    exact rows
  · intro n _
    simp
  · intro n hn
    refine ⟨(joint n hn).1, ?_⟩
    simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, if_false, if_true]
    have := (joint n hn).2
    norm_num
    linarith
  · intro n hn m along
    filter_upwards [layer n hn m along] with t premise
    rw [premise.1]
    exact premise.2.model hk0
  · intro n _ m along
    rw [semanticStart_real_succ]
    exact readersBelow_of_moments (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n)
      (node (cell n) m) (allowances n ‹_› m along).levelRow

end

end Navier.FreeSurface.PiecewiseCharge.DriftCheckedHeight

/-! Axiom pins. -/

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftCheckedHeight.PhysicalLayerAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftCheckedHeight.PhysicalLayerAt

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftCheckedHeight.PhysicalLayerAt.model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftCheckedHeight.PhysicalLayerAt.model

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftCheckedHeight.modelDepth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftCheckedHeight.modelDepth

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftCheckedHeight.modelDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftCheckedHeight.modelDensity

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftCheckedHeight.modelViscosity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftCheckedHeight.modelViscosity

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftCheckedHeight.windWave_along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftCheckedHeight.windWave_along

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftCheckedHeight.AllowanceKernelRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftCheckedHeight.AllowanceKernelRows

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftCheckedHeight.AllowanceKernelRows.allowanceRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftCheckedHeight.AllowanceKernelRows.allowanceRows

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftCheckedHeight.sharp_checked_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftCheckedHeight.sharp_checked_height_bound
