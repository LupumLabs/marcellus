import Navier.FreeSurface.PiecewiseCharge.DeclaredShiftWind

/-! A drift history about references shifted by their time defect, with wind.

Per radius cell `n` and mode `m` the stored quadratic declares the summed words `Λ n m` (drift
part `Λ - Λe` and time defect `Λe n m`) and is shifted along `ψ = shiftDirection (β n m) (hw n m)`
against the rank-one load of the constant words `μw n m` (`DeclaredShift`). The shifted radius
steps by `ShiftedRadiusRows` (`DeclaredShiftHistory`); its traction and mismatch words are no
longer premises: `shiftedTraction_le_of_rows` and `shiftedMismatch_le_of_rows_split`
(`DeclaredShiftWind`) assemble them from the allowance kernel rows of two packets per radius cell,
the cell's own (at the layer words of `c - c̃`) and the shift packet (at the layer words of the
true coefficients), and the crosswind mode from the price of the shifted load.

`sharp_shifted_split_height_bound` is `shifted_radius_height_bound` with these rows, on generic
ports (any `CellPort` family on certificate cells, as `shifted_radius_height_bound` takes them, so
it composes with any growth route). `sharp_shifted_defect_height_bound` is its case without
surrogate: the declared words are the defect, the drift part is zero and no projection remainder
is assumed. -/

namespace Navier.FreeSurface.PiecewiseCharge.DeclaredShiftWindHistory

open Set Filter MeasureTheory Finset Real
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfacePrimitive
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceModeWeakEnergy
open Navier.Semantics.FreeSurfaceCellCertificate
open Navier.Semantics.FreeSurfaceModeTraction
open Navier.Semantics.FreeSurfaceModeCrosswind
open Navier.Semantics.DriftLoad Navier.Semantics.DriftPort Navier.Semantics.DriftRows
open Navier.Semantics.DriftTube
open Navier.Semantics.DriftAllowanceBound
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open TensorCell PhysicalModeAdapter ModalCandidate EnergyHistory
open DriftEnvelope DriftHistory DriftAllowanceRows DriftReaders DriftCheckedHeight DriftDeclared
open DriftDeclaredHistory DeclaredCharge DeclaredDefect DeclaredSplit DeclaredShift
open DeclaredShiftHistory DeclaredShiftWind
open History (semanticStart semanticStart_real_succ errorRoot)

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-- **The height bound of a drift history about references shifted by their time defect.** Per
radius cell `n` and mode `m`: the summed words `Λ n m` of the stored quadratic, the defect words
`Λe n m` (the drift part is `Λ - Λe`), the shift along `ψ = shiftDirection (β n m) (hw n m)`, the
rank-one load of the constant words `μw n m` and the dual words `dual n` of the shift packet
`shiftPacket (h.cell n) (β n) (hw n) (dual n)`. Hypotheses by group.

Ports, generic: certificate cells `c < M` on `[t0 c, t1 c]` with their `CellPort`s, the radius
cells inside them, the joint exponent `X ≤ 1` and the growth word `G ≥ 1 + X + X ^ 2` (as
`shifted_radius_height_bound`).

Kernel rows: `ShiftedRadiusRows` with the traction words `T` and the mismatch words `Z`; per
radius cell and mode the charge `Im ≥ modeDeclaredI (C, Λ)`, the functional row
`D Lw ^ 2 ≥ modeDeclaredI (shiftPacket, μw)`, `Lw ≥ 0`, and the size row
`D Nw ^ 2 ≥ declaredKinetic μw`, `Nw ≥ 0`; per along-wind mode the price row of
`Λe + (β/3, 0, 0)`, `ρe ^ 2 ≥ D declaredKinetic`, `ρe ≥ 0`, the allowance kernel rows of the cell's
packet at the layer words `pw` (of `c - c̃`) and of the shift packet at the layer words `qw` (of
the true coefficients), with their nodes, roots and allowance words `a`, `aψ`, the traction rows
`r_T s r_η ≤ Tc`, `r_T' s r_η' ≤ Tψ`, `Tc + (4/81) D Tψ ≤ T` at the surface word `s = speed ≥ 0`,
and the mismatch row `a + ρd + ρe + (4/81) D aψ + (D ^ 2 / 36) Nw ≤ Z`; on the crosswind mode the
price row of `Λ + (β/3, 0, 0)`, `0 ≤ T n 1` and `ρe + (D ^ 2 / 36) Nw ≤ Z n 1`.

Alignment: the sums of the rows' words (the trace sum over the exact top values of `β`), the
durations, exact joins.

Layer premises: per radius cell and along-wind mode, almost everywhere on the radius cell,
`cf - cs` is `modelCoefficients k0` of physical coefficients obeying `PhysicalLayerAt` at `pw n m`,
`cf` itself is `modelCoefficients k0` of physical coefficients obeying `PhysicalLayerAt` at
`qw n m` (for the step profile these can be the kernel-checked step layer words), and the true
model surface speed is at most `speed n m`.

Projection premises: the surrogate measurable and bounded, and the projection remainder of the
drift part, `∫ ‖driftChannel (cs t) C(t) - λ(Λ - Λe)(t)‖ ≤ ρd n m`.

Modelling premises: the actual solution on each radius cell and the entry premise `errorRoot ≤ e`.

Then on every radius cell the joint height root against the stored quadratic is at most `H`. -/
theorem sharp_shifted_split_height_bound (h : History.Data) (hv : h.Valid) (initial : ℚ) (N M : ℕ)
    (cf cs physical profile : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    -- ports
    (cell : ℕ → ℕ) (t0 t1 : ℕ → ℝ)
    (inside : ∀ n, n < N → cell n < M ∧ t0 (cell n) ≤ semanticStart h initial n ∧
      (semanticStart h initial (n + 1) : ℝ) ≤ t1 (cell n))
    (ordered : ∀ c, c < M → t0 c ≤ t1 c)
    (ε κ g : ℕ → Fin 3 → ℝ) (ρ : ℕ → ℝ)
    (ports : ∀ c, c < M → ∀ m, CellPort (History.point h hv) (frequency m) (cf m) (t0 c) (t1 c)
      (ε c m) (κ c m) (g c m))
    (dominated : ∀ c, c < M → ∀ m, κ c m ≤ ρ c)
    (X G : ℝ) (exponent : ∑ c ∈ range M, ρ c * (t1 c - t0 c) ≤ X) (range : X ≤ 1)
    (growth : 1 + X + X ^ 2 ≤ G)
    -- words
    {e H : ℝ} {I₁ L2 KH Q Hh D R S₁ T₁ S Ta A Bl Bp B Za Y : ℕ → ℝ} {T Z : ℕ → Fin 3 → ℝ}
    (words defect : ℕ → Fin 3 → Fin 2 → Fin 3 → Primal) (β μw : ℕ → Fin 3 → Fin 2 → Primal)
    (hw : ℕ → Fin 3 → Fin 2 → ℚ) (dual : ℕ → Fin 3 → DualValues)
    (Im Lw ρe ρd Nw speed Tc Tψ : ℕ → Fin 3 → ℝ) (pw qw : ℕ → Fin 3 → LayerWords)
    (node nodeψ : ℕ → Fin 3 → Fin 10) (r rψ : ℕ → Fin 3 → AllowanceRoots) (a aψ : ℕ → Fin 3 → ℝ)
    -- kernel rows
    (rows : ShiftedRadiusRows N e I₁ L2 KH Q Hh D R S₁ T₁ S Ta A Bl Bp B Za Y T Z G H)
    (charge : ∀ n, n < N → ∀ m, (modeDeclaredI (h.cell n) m (words n m) : ℝ) ≤ Im n m)
    (functional : ∀ n, n < N → ∀ m, 0 ≤ Lw n m ∧
      (modeDeclaredI (shiftPacket (h.cell n) (β n) (hw n) (dual n)) m (fun p _ => μw n m p) : ℝ) ≤
        (h.duration n : ℝ) * Lw n m ^ 2)
    (price : ∀ n, n < N → ∀ m, m ≠ 1 → 0 ≤ ρe n m ∧
      (h.duration n : ℝ) * declaredKinetic (h.cell n) m (defect n m + shiftWords (β n m)) ≤
        ρe n m ^ 2)
    (crosswindPrice : ∀ n, n < N → 0 ≤ ρe n 1 ∧
      (h.duration n : ℝ) * declaredKinetic (h.cell n) 1 (words n 1 + shiftWords (β n 1)) ≤
        ρe n 1 ^ 2)
    (size : ∀ n, n < N → ∀ m, 0 ≤ Nw n m ∧
      (declaredKinetic (h.cell n) m (fun p _ => μw n m p) : ℝ) ≤ (h.duration n : ℝ) * Nw n m ^ 2)
    (allowances : ∀ n, n < N → ∀ m, m ≠ 1 →
      AllowanceKernelRows (h.cell n) m (pw n m) (node n m) (r n m) (a n m))
    (shiftAllowances : ∀ n, n < N → ∀ m, m ≠ 1 →
      AllowanceKernelRows (shiftPacket (h.cell n) (β n) (hw n) (dual n)) m (qw n m) (nodeψ n m)
        (rψ n m) (aψ n m))
    (traction : ∀ n, n < N → ∀ m, m ≠ 1 → 0 ≤ speed n m ∧
      (r n m).traction * speed n m * (r n m).height ≤ Tc n m ∧
      (rψ n m).traction * speed n m * (rψ n m).height ≤ Tψ n m ∧
      Tc n m + 4 / 81 * (h.duration n : ℝ) * Tψ n m ≤ T n m)
    (mismatch : ∀ n, n < N → ∀ m, m ≠ 1 → a n m + ρd n m + ρe n m +
      4 / 81 * (h.duration n : ℝ) * aψ n m + (h.duration n : ℝ) ^ 2 / 36 * Nw n m ≤ Z n m)
    (crosswind : ∀ n, n < N → 0 ≤ T n 1 ∧
      ρe n 1 + (h.duration n : ℝ) ^ 2 / 36 * Nw n 1 ≤ Z n 1)
    -- alignment
    (sums : ∀ n, n < N → ∑ m, Im n m = I₁ n ∧ ∑ m, Lw n m ^ 2 = L2 n ∧
      ∑ m, (shiftedModeK (h.cell n) m (hw n m) : ℝ) = KH n ∧
      ∑ m, ((parameterScales h.parameters m).R : ℝ) *
        ∑ p, ((∑ e, increments (primalLocal (β n m p)) e : ℚ) : ℝ) ^ 2 = Q n ∧
      ∑ m, ((parameterScales h.parameters m).R : ℝ) * ∑ p, (hw n m p : ℝ) ^ 2 = Hh n ∧
      (h.duration n : ℝ) = D n)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    -- layer premises
    (layer : ∀ n, n < N → ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)),
        cf m t - cs m t = modelCoefficients (h.parameters 5) (physical m t) ∧
          PhysicalLayerAt (originalPoint (h.cell n) (h.cell_valid hv n)) (h.parameters 5)
            (frequency m) (physical m t) (pw n m))
    (trueLayer : ∀ n, n < N → ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)),
        cf m t = modelCoefficients (h.parameters 5) (profile m t) ∧
          PhysicalLayerAt (originalPoint (h.cell n) (h.cell_valid hv n)) (h.parameters 5)
            (frequency m) (profile m t) (qw n m))
    (surfaceWord : ∀ n, n < N → ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)), |surface (cf m t)| ≤ speed n m)
    -- projection premises
    (surrogate : ∀ n, n < N → ∀ m, m ≠ 1 → AEStronglyMeasurable (cs m)
      (timeMeasure (semanticStart h initial n) (semanticStart h initial (n + 1))) ∧
        ∃ Cs : ℝ, ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
          (semanticStart h initial (n + 1)), ‖cs m t‖ ≤ Cs)
    (projection : ∀ n, n < N → ∀ m, m ≠ 1 →
      ∫ x in (semanticStart h initial n : ℝ)..(semanticStart h initial (n + 1) : ℝ),
        ‖driftChannel _ _ (cs m x) (form (h.cell n) (h.cell_valid hv n) m
            (semanticStart h initial n) x) -
          declaredLoad (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n)
            (words n m - defect n m) x‖ ≤ ρd n m)
    -- modelling premises
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (start : errorRoot h hv initial U 0 (initial : ℝ) ≤ e) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤ H := by
  have hk0 : (0 : ℝ) < h.parameters 5 := by exact_mod_cast hv.1 5
  have succ (n : ℕ) := semanticStart_real_succ h initial n
  set ψ : ℕ → (m : Fin 3) → W (History.point h hv) (frequency m) := fun n m =>
    shiftDirection (h.cell n) (h.cell_valid hv n) m (β n m) (hw n m)
  set lam : ℕ → (m : Fin 3) → ℝ → Navier.Semantics.FreeSurfaceModeFamily.H (History.point h hv)
      (frequency m) := fun n m =>
    declaredLoad (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) (words n m)
  set mu : ℕ → (m : Fin 3) → Navier.Semantics.FreeSurfaceModeFamily.H (History.point h hv)
      (frequency m) := fun n m =>
    Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _
      (declaredVelocity (h.cell n) (h.cell_valid hv n) m (μw n m))
  have loads (n : ℕ) (m : Fin 3) : MemLp (lam n m) 2
      (timeMeasure (semanticStart h initial n) (semanticStart h initial (n + 1))) :=
    continuous_time_memLp (declaredLoad_continuous _ _ m _ _)
  refine shifted_radius_height_bound h hv initial N M joined cf τ u U solution cell t0 t1 inside
    ordered ε κ g ρ ports dominated X G exponent range growth ψ lam mu hw Im Lw
    (fun n m => ‖normalTrace (History.point h hv) (frequency m)
      (Navier.Semantics.FreeSurfaceModeFamily.inclusion _ _ (formVelocity _ _ (ψ n m)))‖)
    T Z (fun n _ m => loads n m) ?charge ?functional (fun n _ m => shiftDirection_height _ _ m _ _)
    (fun _ _ _ => le_rfl) ?traction ?mismatch rows ?sums start
  case charge =>
    intro n hn m
    rw [succ]
    exact (declared_full_charge (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n)
      (words n m)).trans (charge n hn m)
  case functional =>
    intro n hn m
    exact shiftPacket_functional (h.cell n) (h.cell_valid hv n) m (β n) (hw n) (dual n) (μw n m)
      (functional n hn m).1 (functional n hn m).2
  case traction =>
    intro n hn m
    rw [succ]
    by_cases along : m = 1
    · subst along
      rw [tractionRoot_crosswind]
      exact (crosswind n hn).1
    · obtain ⟨Cc, bounded⟩ := (solution n hn).bounded
      have measurable := (solution n hn).measurable m
      have bounded := bounded m
      have surface := surfaceWord n hn m along
      rw [succ] at measurable bounded surface
      have rows := allowances n hn m along
      have rowsψ := shiftAllowances n hn m along
      have below := readersBelow_of_moments (h.cell n) (h.cell_valid hv n) m
        (semanticStart h initial n) (node n m) rows.levelRow
      have belowψ := readersBelow_of_moments (shiftPacket (h.cell n) (β n) (hw n) (dual n))
        (shiftPacket_valid (h.cell_valid hv n) (β n) (hw n) (dual n)) m
        (semanticStart h initial n) (nodeψ n m) rowsψ.levelRow
      obtain ⟨word, cellRow, shiftRow, sum⟩ := traction n hn m along
      refine shiftedTraction_le_of_rows (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n)
        (β n) (hw n) (dual n) (cf m) measurable bounded word surface below.height belowψ.height
        rows.tractionRow rows.heightRow rowsψ.tractionRow rowsψ.heightRow ?_ ?_ sum
      · rw [DriftCheckedHeight.windWave_along along, one_mul]
        exact cellRow
      · rw [DriftCheckedHeight.windWave_along along, one_mul]
        exact shiftRow
  case mismatch =>
    intro n hn m
    rw [succ]
    by_cases along : m = 1
    · subst along
      exact (shiftedMismatch_crosswind_le (h.cell n) (h.cell_valid hv n) (semanticStart h initial n)
        (cf 1) (words n 1) (β n 1) (hw n 1) (mu n 1) (crosswindPrice n hn).1
        (crosswindPrice n hn).2 (declaredVelocity_norm_le (h.cell n) (h.cell_valid hv n) 1 (μw n 1)
          (size n hn 1).1 (size n hn 1).2)).trans (crosswind n hn).2
    · obtain ⟨Cc, bounded⟩ := (solution n hn).bounded
      have measurable := (solution n hn).measurable m
      have bounded := bounded m
      obtain ⟨measurableS, Cs, boundedS⟩ := surrogate n hn m along
      have remainder := projection n hn m along
      rw [succ] at measurable bounded measurableS boundedS remainder
      have rows := allowances n hn m along
      have rowsψ := shiftAllowances n hn m along
      have below := readersBelow_of_moments (h.cell n) (h.cell_valid hv n) m
        (semanticStart h initial n) (node n m) rows.levelRow
      have belowψ := readersBelow_of_moments (shiftPacket (h.cell n) (β n) (hw n) (dual n))
        (shiftPacket_valid (h.cell_valid hv n) (β n) (hw n) (dual n)) m
        (semanticStart h initial n) (nodeψ n m) rowsψ.levelRow
      have layered : ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
          ((semanticStart h initial n : ℝ) + ((h.cell n).duration : ℝ)),
          LayerAt (point (h.cell n) (h.cell_valid hv n)) (frequency m) (cf m t - cs m t)
            (modelWords (h.parameters 5) (pw n m)) := by
        have e := layer n hn m along
        rw [succ] at e
        filter_upwards [e] with t premise
        rw [premise.1]
        exact premise.2.model hk0
      have trueLayered : ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
          ((semanticStart h initial n : ℝ) + ((h.cell n).duration : ℝ)),
          LayerAt (point (h.cell n) (h.cell_valid hv n)) (frequency m) (cf m t)
            (modelWords (h.parameters 5) (qw n m)) := by
        have e := trueLayer n hn m along
        rw [succ] at e
        filter_upwards [e] with t premise
        rw [premise.1]
        exact premise.2.model hk0
      exact shiftedMismatch_le_of_rows_split (h.cell n) (h.cell_valid hv n) m
        (semanticStart h initial n) (β n) (hw n) (dual n) (cf m) (cs m) measurable bounded
        measurableS boundedS (words n m) (defect n m) (μw n m) _ _ (r n m) _ _ (rψ n m) layered
        below (rows.allowanceRows (h.cell_valid hv n) along) trueLayered belowψ
        (rowsψ.allowanceRows (shiftPacket_valid (h.cell_valid hv n) (β n) (hw n) (dual n)) along)
        remainder (price n hn m along).1 (price n hn m along).2 (size n hn m).1 (size n hn m).2
        (mismatch n hn m along)
  case sums =>
    intro n hn
    obtain ⟨hI, hL, hK, hQ, hH, hDn⟩ := sums n hn
    refine ⟨hI, hL, hK, ?_, hH, hDn⟩
    rw [← hQ]
    refine sum_congr rfl fun m _ => ?_
    have trace : normalTrace (History.point h hv) (frequency m)
        (Navier.Semantics.FreeSurfaceModeFamily.inclusion (History.point h hv) (frequency m)
          (formVelocity (History.point h hv) (frequency m) (ψ n m))) =
        WithLp.toLp 2 fun p => ((∑ e, increments (primalLocal (β n m p)) e : ℚ) : ℝ) :=
      shiftDirection_trace (h.cell n) (h.cell_valid hv n) m (β n m) (hw n m)
    rw [trace, PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]

/-- **Without a surrogate.** `sharp_shifted_split_height_bound` at `c̃ = 0`, `Λe = Λ` and
`ρd = 0`: the declared words are the time defect, the price row is on `Λ + (β/3, 0, 0)` on every
mode, both packets read the layer words `pw` of the true coefficients at one node, no projection
remainder is assumed, and the mismatch row is `a + ρe + (4/81) D aψ + (D ^ 2 / 36) Nw ≤ Z`. -/
theorem sharp_shifted_defect_height_bound (h : History.Data) (hv : h.Valid) (initial : ℚ) (N M : ℕ)
    (cf profile : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    -- ports
    (cell : ℕ → ℕ) (t0 t1 : ℕ → ℝ)
    (inside : ∀ n, n < N → cell n < M ∧ t0 (cell n) ≤ semanticStart h initial n ∧
      (semanticStart h initial (n + 1) : ℝ) ≤ t1 (cell n))
    (ordered : ∀ c, c < M → t0 c ≤ t1 c)
    (ε κ g : ℕ → Fin 3 → ℝ) (ρ : ℕ → ℝ)
    (ports : ∀ c, c < M → ∀ m, CellPort (History.point h hv) (frequency m) (cf m) (t0 c) (t1 c)
      (ε c m) (κ c m) (g c m))
    (dominated : ∀ c, c < M → ∀ m, κ c m ≤ ρ c)
    (X G : ℝ) (exponent : ∑ c ∈ range M, ρ c * (t1 c - t0 c) ≤ X) (range : X ≤ 1)
    (growth : 1 + X + X ^ 2 ≤ G)
    -- words
    {e H : ℝ} {I₁ L2 KH Q Hh D R S₁ T₁ S Ta A Bl Bp B Za Y : ℕ → ℝ} {T Z : ℕ → Fin 3 → ℝ}
    (words : ℕ → Fin 3 → Fin 2 → Fin 3 → Primal) (β μw : ℕ → Fin 3 → Fin 2 → Primal)
    (hw : ℕ → Fin 3 → Fin 2 → ℚ) (dual : ℕ → Fin 3 → DualValues)
    (Im Lw ρe Nw speed Tc Tψ : ℕ → Fin 3 → ℝ) (pw : ℕ → Fin 3 → LayerWords)
    (node : ℕ → Fin 3 → Fin 10) (r rψ : ℕ → Fin 3 → AllowanceRoots) (a aψ : ℕ → Fin 3 → ℝ)
    -- kernel rows
    (rows : ShiftedRadiusRows N e I₁ L2 KH Q Hh D R S₁ T₁ S Ta A Bl Bp B Za Y T Z G H)
    (charge : ∀ n, n < N → ∀ m, (modeDeclaredI (h.cell n) m (words n m) : ℝ) ≤ Im n m)
    (functional : ∀ n, n < N → ∀ m, 0 ≤ Lw n m ∧
      (modeDeclaredI (shiftPacket (h.cell n) (β n) (hw n) (dual n)) m (fun p _ => μw n m p) : ℝ) ≤
        (h.duration n : ℝ) * Lw n m ^ 2)
    (price : ∀ n, n < N → ∀ m, 0 ≤ ρe n m ∧
      (h.duration n : ℝ) * declaredKinetic (h.cell n) m (words n m + shiftWords (β n m)) ≤
        ρe n m ^ 2)
    (size : ∀ n, n < N → ∀ m, 0 ≤ Nw n m ∧
      (declaredKinetic (h.cell n) m (fun p _ => μw n m p) : ℝ) ≤ (h.duration n : ℝ) * Nw n m ^ 2)
    (allowances : ∀ n, n < N → ∀ m, m ≠ 1 →
      AllowanceKernelRows (h.cell n) m (pw n m) (node n m) (r n m) (a n m))
    (shiftAllowances : ∀ n, n < N → ∀ m, m ≠ 1 →
      AllowanceKernelRows (shiftPacket (h.cell n) (β n) (hw n) (dual n)) m (pw n m) (node n m)
        (rψ n m) (aψ n m))
    (traction : ∀ n, n < N → ∀ m, m ≠ 1 → 0 ≤ speed n m ∧
      (r n m).traction * speed n m * (r n m).height ≤ Tc n m ∧
      (rψ n m).traction * speed n m * (rψ n m).height ≤ Tψ n m ∧
      Tc n m + 4 / 81 * (h.duration n : ℝ) * Tψ n m ≤ T n m)
    (mismatch : ∀ n, n < N → ∀ m, m ≠ 1 → a n m + ρe n m +
      4 / 81 * (h.duration n : ℝ) * aψ n m + (h.duration n : ℝ) ^ 2 / 36 * Nw n m ≤ Z n m)
    (crosswind : ∀ n, n < N → 0 ≤ T n 1 ∧
      ρe n 1 + (h.duration n : ℝ) ^ 2 / 36 * Nw n 1 ≤ Z n 1)
    -- alignment
    (sums : ∀ n, n < N → ∑ m, Im n m = I₁ n ∧ ∑ m, Lw n m ^ 2 = L2 n ∧
      ∑ m, (shiftedModeK (h.cell n) m (hw n m) : ℝ) = KH n ∧
      ∑ m, ((parameterScales h.parameters m).R : ℝ) *
        ∑ p, ((∑ e, increments (primalLocal (β n m p)) e : ℚ) : ℝ) ^ 2 = Q n ∧
      ∑ m, ((parameterScales h.parameters m).R : ℝ) * ∑ p, (hw n m p : ℝ) ^ 2 = Hh n ∧
      (h.duration n : ℝ) = D n)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    -- layer premises
    (layer : ∀ n, n < N → ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)),
        cf m t = modelCoefficients (h.parameters 5) (profile m t) ∧
          PhysicalLayerAt (originalPoint (h.cell n) (h.cell_valid hv n)) (h.parameters 5)
            (frequency m) (profile m t) (pw n m))
    (surfaceWord : ∀ n, n < N → ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)), |surface (cf m t)| ≤ speed n m)
    -- modelling premises
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (start : errorRoot h hv initial U 0 (initial : ℝ) ≤ e) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤ H := by
  refine sharp_shifted_split_height_bound h hv initial N M cf (fun _ _ => 0) profile profile τ u U
    cell t0 t1 inside ordered ε κ g ρ ports dominated X G exponent range growth words words β μw hw
    dual Im Lw ρe (fun _ _ => 0) Nw speed Tc Tψ pw pw node node r rψ a aψ rows charge functional
    (fun n hn m _ => price n hn m) (price · · 1) size allowances shiftAllowances traction
    (fun n hn m along => by linarith [mismatch n hn m along]) crosswind sums joined ?_ layer
    surfaceWord (fun _ _ _ _ => ⟨aestronglyMeasurable_const, 0, ae_of_all _ fun _ => by simp⟩) ?_
    solution start
  · intro n hn m along
    filter_upwards [layer n hn m along] with t premise
    exact ⟨by rw [sub_zero]; exact premise.1, premise.2⟩
  · intro n _ m _
    have zero (x : ℝ) :
        declaredLoad (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) 0 x = 0 := by
      have twice := DeclaredSplit.declaredLoad_sub (h.cell n) (h.cell_valid hv n) m
        (semanticStart h initial n) 0 0 x
      simpa only [sub_self] using twice
    simp only [sub_self, driftChannel_zero, zero, norm_zero, intervalIntegral.integral_zero,
      le_refl]

end

end Navier.FreeSurface.PiecewiseCharge.DeclaredShiftWindHistory

/-! Axiom pins. -/

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShiftWindHistory.sharp_shifted_split_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShiftWindHistory.sharp_shifted_split_height_bound

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DeclaredShiftWindHistory.sharp_shifted_defect_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DeclaredShiftWindHistory.sharp_shifted_defect_height_bound
