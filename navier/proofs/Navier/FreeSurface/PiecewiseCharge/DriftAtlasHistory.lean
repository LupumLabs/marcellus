import Navier.FreeSurface.PiecewiseCharge.DriftRefinedHistory
import Navier.FreeSurface.PiecewiseCharge.DriftSharpKineticKernel
import Navier.Semantics.DriftRelaxationAtlas

/-! The similarity atlas on kernel words, and the height bound of a drift history whose cells
read the atlas instead of a matrix.

An atlas node carries the words `z, λ, a*, K` and a certificate; its rows are those of a sharp
cell at `a1 = z`, `d = t1 = 1`: the enclosure rows of `assembly.rs`, the definiteness row, the
norm row `4 π_hi a*² + 2 z² ≥ π_hi z²`, the margin `a* < 150` and the node tail row
`150 K + λ a* ≥ (K + a*)² + K a* + 150 λ`, which is `(K - λ) (150 - a*) ≥ (K + a*)²`
(`AtlasNodeRows`). The table `AtlasRows` has `z 0 = 0`, `K 0 ≥ 0` (no certificate) and
strictly increasing `z`; it is checked once and gives `SimilarityAtlas γ 16` for the erfc shape
(`atlas_of_kernel`).

A cell reads its candidate index `j` and either the lookup rows (`AtlasLookup`)

  `bracket`  `z j d ≤ a1 t1 ≤ z (j + 1) d`,  `j < J`
  `interp`   `z (j + 1) d K j + a1 t1 K (j + 1) + z j t1 k ≤ z (j + 1) t1 k + a1 t1 K j + z j d K (j + 1)`

or the norm fallback `4 π_hi a*² + 2 a1² ≥ π_hi a1²`, `a* ≤ k` on its own word `a*`
(`NormFallback`); with the layer rows (`LayerCellRows`) and the kinetic mode rows
(`SharpModeRowsKinetic`) the cell is a checked port with no matrix (`relaxation_of_atlas_cell`).
`sharp_atlas_height_history` chains such cells on radius cells finer than the certificate
cells, as `sharp_refined_height_history` does on matrix cells. -/

namespace Navier.FreeSurface.PiecewiseCharge.DriftAtlasHistory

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
open Navier.Semantics.DriftRelaxationAtlas
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open TensorCell PhysicalModeAdapter ModalCandidate EnergyHistory
open DriftEnvelope DriftSharpEnvelope DriftHistory DriftSharpKernel DriftRefinedHistory
open DriftSharpKineticKernel
open History (semanticStart semanticStart_real_succ errorRoot)

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-! ### The atlas -/

/-- The words of one atlas node: the parameter `z`, the finite top `λ`, the norm word `a*` and
the node rate `K`. -/
structure AtlasNode where
  z : ℝ
  lam : ℝ
  norm : ℝ
  top : ℝ

/-- The rows of one atlas node, the cell rows of a sharp cell at `a1 = z`, `d = t1 = 1`: the
enclosure of the box `λ M + K + i z B`, its definiteness, the norm, margin and tail rows. -/
structure AtlasNodeRows (b : SharpBasis) (node : AtlasNode) (cert : Certificate) : Prop where
  zWord : 0 ≤ node.z
  normWord : 0 < node.norm
  enclosure : EnclosureRows 80 cert b.lower b.upper node.lam node.z 1 1
  definite : cert.Checks 81
  norm : b.piUpper * node.z ^ 2 ≤ 4 * (b.piUpper * node.norm ^ 2) + 2 * node.z ^ 2
  margin : node.norm < 150
  tail : (node.top + node.norm) ^ 2 + node.top * node.norm + 150 * node.lam ≤
    150 * node.top + node.lam * node.norm

/-- The rows of the atlas `j ≤ J`, checked once: the origin `z 0 = 0` with `K 0 ≥ 0` and no
certificate, the rows of every node `0 < j ≤ J` and strictly increasing parameters. -/
structure AtlasRows (b : SharpBasis) (atlas : ℕ → AtlasNode) (cert : ℕ → Certificate) (J : ℕ) :
    Prop where
  origin : (atlas 0).z = 0
  originTop : 0 ≤ (atlas 0).top
  nodes : ∀ j, 0 < j → j ≤ J → AtlasNodeRows b (atlas j) (cert j)
  ordered : ∀ j < J, (atlas j).z < (atlas (j + 1)).z

/-- **A node from its rows.** The basis rows, the erfc premise of the shape and the pi words
make the rows of a node the similarity bound at `(z, K)` on `[0, 16]`. -/
theorem similarity_of_kernel {b : SharpBasis} {node : AtlasNode} {cert : Certificate}
    {γ : ℝ → ℝ} (basis : SharpBasisRows b) (pi : b.piLower ≤ π ∧ π ≤ b.piUpper)
    (profile : ErfcProfile γ b.lower b.upper) (rows : AtlasNodeRows b node cert) :
    SimilarityBound γ 16 node.z node.top := by
  have near := (sharpProfile_of_erfc basis pi profile).near
  have norm : node.z ^ 2 * b.normConstant ≤ 4 * node.norm ^ 2 := by
    have hπ := basis.piUpperWord
    have key : node.z ^ 2 * b.normConstant * b.piUpper =
        b.piUpper * node.z ^ 2 - 2 * node.z ^ 2 := by
      unfold SharpBasis.normConstant
      field_simp
    refine le_of_mul_le_mul_right ?_ hπ
    rw [key]
    linarith [rows.norm]
  exact similarity_of_node width_kernel profile.continuous near profile.moments rows.enclosure
    rows.zWord rows.definite rows.normWord norm rows.margin (by nlinarith [rows.tail])

/-- **The atlas from its rows.** -/
theorem atlas_of_kernel {b : SharpBasis} {atlas : ℕ → AtlasNode} {cert : ℕ → Certificate} {J : ℕ}
    {γ : ℝ → ℝ} (basis : SharpBasisRows b) (pi : b.piLower ≤ π ∧ π ≤ b.piUpper)
    (profile : ErfcProfile γ b.lower b.upper) (rows : AtlasRows b atlas cert J) :
    SimilarityAtlas γ 16 J (fun j => (atlas j).z) (fun j => (atlas j).top) where
  nodes j hj := by
    rcases Nat.eq_zero_or_pos j with zero | positive
    · subst zero
      rw [rows.origin]
      exact relaxation_zero (by norm_num) zero_le_one rows.originTop
    · exact similarity_of_kernel basis pi profile (rows.nodes j positive hj)
  ordered j hj := rows.ordered j hj

/-! ### The cell -/

/-- The lookup rows of a cell at the candidate `j`: `j < J`, the bracket
`z j d ≤ a1 t1 ≤ z (j + 1) d` and the interpolation row, all on real words. -/
structure AtlasLookup (b : SharpBasis) (atlas : ℕ → AtlasNode) (J : ℕ) (w : SharpCell) (j : ℕ) :
    Prop where
  candidate : j < J
  lower : (atlas j).z * b.budget ≤ w.scale * w.stop
  upper : w.scale * w.stop ≤ (atlas (j + 1)).z * b.budget
  interp : (atlas (j + 1)).z * b.budget * (atlas j).top + w.scale * w.stop * (atlas (j + 1)).top +
      (atlas j).z * w.stop * w.relaxed ≤
    (atlas (j + 1)).z * w.stop * w.relaxed + w.scale * w.stop * (atlas j).top +
      (atlas j).z * b.budget * (atlas (j + 1)).top

/-- The norm fallback of a cell: the norm row on its own word `a*` and `a* ≤ k`. -/
structure NormFallback (b : SharpBasis) (w : SharpCell) : Prop where
  normWord : 0 < w.norm
  norm : b.piUpper * w.scale ^ 2 ≤ 4 * (b.piUpper * w.norm ^ 2) + 2 * w.scale ^ 2
  cover : w.norm ≤ w.relaxed

/-- The rows of one atlas cell besides the basis and the atlas: the layer rows and either the
lookup at the candidate `j` or the norm fallback. -/
structure AtlasCellRows (b : SharpBasis) (atlas : ℕ → AtlasNode) (J : ℕ) (w : SharpCell) (j : ℕ) :
    Prop where
  layer : LayerCellRows b w
  relaxation : AtlasLookup b atlas J w j ∨ NormFallback b w

/-- The rows one call of an atlas cell checks: the cell rows and, for both along-wind modes,
the port, rate and kinetic rows. -/
structure AtlasKernelRows (b : SharpBasis) (atlas : ℕ → AtlasNode) (J : ℕ) (w : SharpCell)
    (j : ℕ) : Prop where
  cell : AtlasCellRows b atlas J w j
  modes : ∀ m : Fin 3, m ≠ 1 →
    SharpModeRowsKinetic b w (frequency m) (w.jet m) (w.coupling m) (w.surface m) (w.rate m)

/-- **The relaxation of an atlas cell.** The basis rows, the atlas rows, the erfc premise, the
pi words and the cell rows give the relaxation of the cell at `(a1, d / t1, k)` on `[0, 16]`. -/
theorem relaxation_of_atlas_cell {b : SharpBasis} {atlas : ℕ → AtlasNode}
    {cert : ℕ → Certificate} {J : ℕ} {w : SharpCell} {j : ℕ} {γ : ℝ → ℝ}
    (basis : SharpBasisRows b) (pi : b.piLower ≤ π ∧ π ≤ b.piUpper)
    (profile : ErfcProfile γ b.lower b.upper) (table : AtlasRows b atlas cert J)
    (rows : AtlasCellRows b atlas J w j) :
    RelaxationBound γ 16 w.scale (b.budget / w.stop) w.relaxed := by
  rcases rows.relaxation with lookup | fallback
  · have row := lookup.interp
    exact relaxation_of_atlas (by norm_num) (atlas_of_kernel basis pi profile table)
      lookup.candidate basis.budgetWord rows.layer.stopWord (by linarith [lookup.lower])
      (by linarith [lookup.upper]) (by linarith)
  · have near := (sharpProfile_of_erfc basis pi profile).near
    have norm : w.scale ^ 2 * b.normConstant ≤ 4 * w.norm ^ 2 := by
      have hπ := basis.piUpperWord
      have key : w.scale ^ 2 * b.normConstant * b.piUpper =
          b.piUpper * w.scale ^ 2 - 2 * w.scale ^ 2 := by
        unfold SharpBasis.normConstant
        field_simp
      refine le_of_mul_le_mul_right ?_ hπ
      rw [key]
      linarith [fallback.norm]
    exact relaxation_of_norm (by norm_num) profile.continuous near fallback.normWord norm
      (div_pos basis.budgetWord rows.layer.stopWord).le fallback.cover

/-! ### The history -/

/-- **The drift height history from the atlas.** Hypotheses, in six groups.

Atlas rows, checked once: the basis rows and `AtlasRows` on the node words `atlas j` and boxes
`nodeCert j`, `j ≤ J`. Per-cell rows: for every certificate cell `c < M` the rows
`AtlasKernelRows` at its candidate `index c` (bracket and interpolation, or the norm fallback;
the layer, port, rate and kinetic rows), no matrix. History rows: `SharpHistoryRows` over the
certificate cells. Alignment: the lane parameters of the history are the basis words, radius cell
`n` lies inside certificate cell `cell n < M`, and the pi words enclose `π`. Analytic premises:
`StepProfilePremise` on the radius cells. Modelling premises: the slice of every along-wind
mode at the layer scale of its certificate cell, the actual solution, exact joins. Words no
kernel checks here: the drift allowances, the entry and the growth-free radius recursion.

Then on every radius cell `n < N` the joint height error root is at most `G R (n + 1)`. -/
theorem sharp_atlas_height_history (h : History.Data) (hv : h.Valid) (initial : ℚ) (N M J : ℕ)
    (b : SharpBasis) (atlas : ℕ → AtlasNode) (nodeCert : ℕ → Certificate) (w : ℕ → SharpCell)
    (index : ℕ → ℕ) {γ : ℝ → ℝ}
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m)) (reserve X G : ℝ)
    -- atlas rows, checked once
    (basis : SharpBasisRows b) (table : AtlasRows b atlas nodeCert J)
    -- per-cell rows
    (cells : ∀ c, c < M → AtlasKernelRows b atlas J (w c) (index c))
    -- history rows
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
    -- words not checked here
    (allowance : ℕ → Fin 3 → ℝ)
    (allowed : ∀ n, n < N → ∀ m, driftAllowance (h.cell n) (h.cell_valid hv n) m
      (semanticStart h initial n) (cf m) ≤ allowance n m)
    (R : ℕ → ℝ) (entry : errorRoot h hv initial U 0 (initial : ℝ) ≤ R 0)
    (outward : ∀ n, n < N → Real.sqrt (R n ^ 2 + ((h.cell n).I : ℝ) / 2) +
      Real.sqrt ((h.duration n : ℝ) * ((h.cell n).K : ℝ) / 2) +
      Real.sqrt (∑ m, allowance n m ^ 2) / Real.sqrt 2 ≤ R (n + 1)) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤
        G * R (n + 1) := by
  have rateWord (c : ℕ) (hc : c < M) (m : Fin 3) (along : m ≠ 1) : 0 < (w c).rate m :=
    ((cells c hc).modes m along).rateWord
  set ρ : ℕ → ℝ := fun c => max ((w c).rate 0) ((w c).rate 2)
  have exponent : ∑ n ∈ Finset.range N, ρ (cell n) * (h.duration n : ℝ) ≤ X := by
    refine (refined_exponent_le h hv initial N M cell (fun c => (w c).start) (fun c => (w c).stop)
      ρ inside (fun c hc => (cells c hc).cell.layer.interval.le)
      (fun c hc => (rateWord c hc 0 (by decide)).le.trans (le_max_left _ _))).trans ?_
    linarith [history.exponent, history.reserveWord]
  have words := along_cell_words h hv w cell X rateWord (fun n hn => (inside n hn).1) exponent
    history.range
  have upto (n : ℕ) (hn : n < N) : ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)), t ≤ (w (cell n)).stop :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => ht.2.trans (inside n hn).2.2
  have ports (n : ℕ) (hn : n < N) (m : Fin 3) (along : m ≠ 1) :=
    kinetic_cellPort_of_relaxation (History.point h hv) (frequency m)
      (t0 := semanticStart h initial n) (t1 := semanticStart h initial (n + 1))
      (by rw [semanticStart_real_succ]; ring)
      (kineticLayerRows_of_kernel (h.cell 0) (h.cell_valid hv 0) parameters basis
        (cells (cell n) (inside n hn).1).cell.layer along
        ((cells (cell n) (inside n hn).1).modes m along) (words n hn m along).1
        (words n hn m along).2)
      (sharpProfile_of_erfc basis pi premise.profile).far
      (relaxation_of_atlas_cell basis pi premise.profile table
        (cells (cell n) (inside n hn).1).cell)
      (slices n hn m along)
      (((premise.step n hn m along).and (upto n hn)).mono
        fun t ⟨step, ht⟩ => jet_word_of_layer basis (cells (cell n) (inside n hn).1).cell.layer pi
          step ht)
      (((premise.step n hn m along).and (upto n hn)).mono
        fun t ⟨step, ht⟩ => lift_word_of_layer basis (cells (cell n) (inside n hn).1).cell.layer
          pi (windWave_along along) step ht)
      (((premise.step n hn m along).and (upto n hn)).mono
        fun t ⟨step, ht⟩ => surface_word_of_step basis pi step ht)
  exact along_height_history h hv initial N joined cf τ u U solution
    (fun _ _ => b.budget * (1 + b.young) + b.surface) (fun n m => (w (cell n)).rate m)
    (fun n => 1 + ρ (cell n) * (h.duration n : ℝ) + (ρ (cell n) * (h.duration n : ℝ)) ^ 2)
    ports allowance allowed R entry outward X G exponent history.range history.growth

/-- **The atlas history on its certificate cells.** `sharp_atlas_height_history` with one radius
cell per certificate cell, `S n = t0 (w n)`, `S (n + 1) = t1 (w n)`. -/
theorem sharp_atlas_height_history_of_times (h : History.Data) (hv : h.Valid) (initial : ℚ)
    (N J : ℕ) (b : SharpBasis) (atlas : ℕ → AtlasNode) (nodeCert : ℕ → Certificate)
    (w : ℕ → SharpCell) (index : ℕ → ℕ) {γ : ℝ → ℝ}
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m)) (reserve X G : ℝ)
    (basis : SharpBasisRows b) (table : AtlasRows b atlas nodeCert J)
    (cells : ∀ c, c < N → AtlasKernelRows b atlas J (w c) (index c))
    (history : SharpHistoryRows w N reserve X G)
    (parameters : ∀ i, (h.parameters i : ℝ) = b.parameters i)
    (times : ∀ n, n < N → (semanticStart h initial n : ℝ) = (w n).start ∧
      (semanticStart h initial (n + 1) : ℝ) = (w n).stop)
    (pi : b.piLower ≤ π ∧ π ≤ b.piUpper)
    (premise : StepProfilePremise h hv initial N b γ cf)
    (slices : ∀ n, n < N → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)),
        SharpSlice (History.point h hv) (shear (cf m t)) γ (layerScale b (w n)) b.shear)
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
        G * R (n + 1) :=
  sharp_atlas_height_history h hv initial N N J b atlas nodeCert w index cf τ u U reserve X G
    basis table cells history parameters id
    (fun n hn => ⟨hn, (times n hn).1.symm.le, (times n hn).2.le⟩) pi premise slices solution
    joined allowance allowed R entry outward

end

end Navier.FreeSurface.PiecewiseCharge.DriftAtlasHistory

/-! Axiom pins. -/

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftAtlasHistory.similarity_of_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftAtlasHistory.similarity_of_kernel

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftAtlasHistory.atlas_of_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftAtlasHistory.atlas_of_kernel

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftAtlasHistory.relaxation_of_atlas_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftAtlasHistory.relaxation_of_atlas_cell

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftAtlasHistory.sharp_atlas_height_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftAtlasHistory.sharp_atlas_height_history

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftAtlasHistory.sharp_atlas_height_history_of_times' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftAtlasHistory.sharp_atlas_height_history_of_times
