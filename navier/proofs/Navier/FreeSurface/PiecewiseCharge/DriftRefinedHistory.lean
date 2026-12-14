import Navier.FreeSurface.PiecewiseCharge.DriftRefinement
import Navier.FreeSurface.PiecewiseCharge.DriftSharpKernel

/-! A drift history on radius cells finer than its certificate cells.

The radius steps on the cells `[S n, S (n + 1)]`, `n < N`, of the history, whose residual and
kinematic charges are the cell's own; the drift ports are certified on the coarser cells
`[t0 c, t1 c]`, `c < M`. Radius cell `n` lies inside certificate cell `cell n`. The radius
cells are consecutive, so those inside one certificate cell take at most its duration
(`fiber_duration_le`: from the first to the last of them the durations telescope), and the
radius exponent is at most the certificate's, `∑_n ρ (cell n) D n ≤ ∑_c ρ c (t1 c - t0 c)`
(`refined_exponent_le`). No exact partition is needed: containment and `t0 c ≤ t1 c` suffice.
The time rows of the radius kernel (`RadiusTiling`) tile each certificate cell exactly: they
give the containment (`RadiusTiling.history_inside`) and the equality
`∑_n ρ (cell n) D n = ∑_c ρ c (t1 c - t0 c)` (`RadiusTiling.exponent_eq`).

Each certificate port restricts to its radius cells (`CellPort.restrict`), so
`drift_height_history` applies with the rates of the certificate cells
(`refined_height_history`). The sharp rows need no restriction: read at the certificate words
`w (cell n)` and the radius duration, they give the port of the radius cell directly, with the
premises on the radius cells only (`sharp_refined_height_history`). -/

namespace Navier.FreeSurface.PiecewiseCharge.DriftRefinedHistory

open Set Filter MeasureTheory Finset Real
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceModeWeakEnergy
open Navier.Semantics.FreeSurfaceCellCertificate
open Navier.Semantics.DriftLoad Navier.Semantics.DriftPort Navier.Semantics.DriftRows
open Navier.Semantics.DriftGalerkin Navier.Semantics.DefiniteCertificate
open Navier.Semantics.DriftSharp Navier.Semantics.DriftSharpPort
open Navier.Semantics.DriftSharpMeaning
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open TensorCell PhysicalModeAdapter ModalCandidate EnergyHistory
open DriftEnvelope DriftSharpEnvelope DriftHistory DriftSharpKernel
open History (semanticStart semanticStart_real_succ errorRoot)

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-! ### The partition -/

/-- **The radius cells of one certificate cell.** Radius cells `n ∈ F` inside `[t0, t1]`,
`t0 ≤ t1`, take at most its duration: they lie between the first and the last of them, where
the durations telescope to `S (last + 1) - S first`. -/
theorem fiber_duration_le (h : History.Data) (hv : h.Valid) (initial : ℚ) (F : Finset ℕ)
    {t0 t1 : ℝ} (ordered : t0 ≤ t1)
    (inside : ∀ n ∈ F, t0 ≤ semanticStart h initial n ∧
      (semanticStart h initial (n + 1) : ℝ) ≤ t1) :
    ∑ n ∈ F, (h.duration n : ℝ) ≤ t1 - t0 := by
  rcases F.eq_empty_or_nonempty with empty | nonempty
  · rw [empty, sum_empty]
    linarith
  set first := F.min' nonempty
  set last := F.max' nonempty
  have below : first ≤ last := F.min'_le last (F.max'_mem nonempty)
  have cover : F ⊆ Ico first (last + 1) := fun n hn =>
    mem_Ico.mpr ⟨F.min'_le n hn, Nat.lt_succ_of_le (F.le_max' n hn)⟩
  have telescope (j : ℕ) : ∑ n ∈ Ico first (first + j), (h.duration n : ℝ) =
      (semanticStart h initial (first + j) : ℝ) - semanticStart h initial first := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc, sum_Ico_succ_top (by omega), ih, semanticStart_real_succ]
      ring
  have whole := telescope (last + 1 - first)
  rw [show first + (last + 1 - first) = last + 1 by omega] at whole
  have part := sum_le_sum_of_subset_of_nonneg cover fun n _ _ =>
    (by exact_mod_cast (hv.2 n).le : (0 : ℝ) ≤ (h.duration n : ℝ))
  have start := (inside first (F.min'_mem nonempty)).1
  have stop := (inside last (F.max'_mem nonempty)).2
  linarith

/-- **The radius exponent is at most the certificate exponent.** With radius cell `n < N`
inside certificate cell `cell n < M`, `t0 c ≤ t1 c` and `ρ c ≥ 0`,
`∑_n ρ (cell n) D n ≤ ∑_c ρ c (t1 c - t0 c)`. -/
theorem refined_exponent_le (h : History.Data) (hv : h.Valid) (initial : ℚ) (N M : ℕ)
    (cell : ℕ → ℕ) (t0 t1 ρ : ℕ → ℝ)
    (inside : ∀ n, n < N → cell n < M ∧ t0 (cell n) ≤ semanticStart h initial n ∧
      (semanticStart h initial (n + 1) : ℝ) ≤ t1 (cell n))
    (ordered : ∀ c, c < M → t0 c ≤ t1 c) (rate : ∀ c, c < M → 0 ≤ ρ c) :
    ∑ n ∈ range N, ρ (cell n) * (h.duration n : ℝ) ≤ ∑ c ∈ range M, ρ c * (t1 c - t0 c) := by
  have maps : ∀ n ∈ range N, cell n ∈ range M := fun n hn =>
    mem_range.mpr (inside n (mem_range.mp hn)).1
  rw [← sum_fiberwise_of_maps_to maps]
  refine sum_le_sum fun c hc => ?_
  have hc' := mem_range.mp hc
  have fiber : ∑ n ∈ (range N).filter (fun n => cell n = c), ρ (cell n) * (h.duration n : ℝ) =
      ρ c * ∑ n ∈ (range N).filter (fun n => cell n = c), (h.duration n : ℝ) := by
    rw [mul_sum]
    exact sum_congr rfl fun n hn => by rw [(mem_filter.mp hn).2]
  rw [fiber]
  refine mul_le_mul_of_nonneg_left (fiber_duration_le h hv initial _ (ordered c hc') fun n hn => ?_)
    (rate c hc')
  obtain ⟨hn, same⟩ := mem_filter.mp hn
  have within := inside n (mem_range.mp hn)
  rw [same] at within
  exact within.2

/-! ### The tiling of the radius rows -/

/-- The time rows of `radius.rs` on real words, for radius cells `n < N` of durations `D n` at
the radius times `s n` in the certificate cells `cell n` of `[t0 c, t1 c]`, `c < C`: the entry
`s 0 = 0`, `cell 0 = 0`; per step `cell n < C`, the end row `s n + D n ≤ t1 (cell n)`, the
next time `s (n + 1) = s n + D n`, and the next cell, `cell n + 1` exactly when
`s (n + 1) = t1 (cell n)` and `cell n` otherwise; the readout `cell N = C`. The start row
`a n = s n` binds the packet's start word, which no Lean cell reads, and the capacity row only
bounds the number of steps; neither is stated. -/
structure RadiusTiling (N C : ℕ) (t0 t1 D s : ℕ → ℝ) (cell : ℕ → ℕ) : Prop where
  start : s 0 = 0
  first : cell 0 = 0
  remain : ∀ n, n < N → cell n < C
  stop : ∀ n, n < N → s n + D n ≤ t1 (cell n)
  time : ∀ n, n < N → s (n + 1) = s n + D n
  boundary : ∀ n, n < N → s (n + 1) = t1 (cell n) → cell (n + 1) = cell n + 1
  interior : ∀ n, n < N → s (n + 1) ≠ t1 (cell n) → cell (n + 1) = cell n
  complete : cell N = C

section Tiling

variable {N C : ℕ} {t0 t1 D s : ℕ → ℝ} {cell : ℕ → ℕ}

/-- **Each radius cell lies inside its certificate cell.** With the history's rows
`t0 0 = 0` and `t0 (c + 1) = t1 c` and nonnegative durations, a certificate cell is entered at
its start, so `t0 (cell n) ≤ s n` by induction, and the end row gives
`s (n + 1) ≤ t1 (cell n)`. -/
theorem RadiusTiling.inside (tiling : RadiusTiling N C t0 t1 D s cell) (base : t0 0 = 0)
    (contact : ∀ c, c + 1 < C → t0 (c + 1) = t1 c) (positive : ∀ n, n < N → 0 ≤ D n) :
    ∀ n, n < N → cell n < C ∧ t0 (cell n) ≤ s n ∧ s (n + 1) ≤ t1 (cell n) := by
  have entered : ∀ n, n < N → t0 (cell n) ≤ s n := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [tiling.first, tiling.start, base]
    | succ n ih =>
      intro hn
      have hn' : n < N := by omega
      by_cases edge : s (n + 1) = t1 (cell n)
      · have next := tiling.boundary n hn' edge
        have inner : cell n + 1 < C := next ▸ tiling.remain (n + 1) hn
        rw [next, contact (cell n) inner, edge]
      · rw [tiling.interior n hn' edge, tiling.time n hn']
        linarith [ih hn', positive n hn']
  intro n hn
  exact ⟨tiling.remain n hn, entered n hn, (tiling.time n hn).trans_le (tiling.stop n hn)⟩

/-- **The radius cells tile the certificate cells.** With the history's rows `t0 0 = 0` and
`t0 (c + 1) = t1 c`, for every weight `ρ` of the certificate cells
`∑_{n < N} ρ (cell n) D n = ∑_{c < C} ρ c (t1 c - t0 c)`: up to step `n` the radius has taken
the certificate cells before `cell n` whole and `s n - t0 (cell n)` of `cell n`, and the readout
row leaves no part. -/
theorem RadiusTiling.exponent_eq (tiling : RadiusTiling N C t0 t1 D s cell) (base : t0 0 = 0)
    (contact : ∀ c, c + 1 < C → t0 (c + 1) = t1 c) (ρ : ℕ → ℝ) :
    ∑ n ∈ range N, ρ (cell n) * D n = ∑ c ∈ range C, ρ c * (t1 c - t0 c) := by
  have prefix_eq : ∀ n, n ≤ N → ∑ j ∈ range n, ρ (cell j) * D j =
      ∑ c ∈ range (cell n), ρ c * (t1 c - t0 c) +
        if cell n < C then ρ (cell n) * (s n - t0 (cell n)) else 0 := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [tiling.first, tiling.start, base]
      simp
    | succ n ih =>
      intro hn
      have hn' : n < N := by omega
      have inner := tiling.remain n hn'
      have step := ih hn'.le
      rw [if_pos inner] at step
      rw [sum_range_succ, step]
      by_cases edge : s (n + 1) = t1 (cell n)
      · rw [tiling.boundary n hn' edge, sum_range_succ]
        by_cases more : cell n + 1 < C
        · rw [if_pos more, contact (cell n) more, ← edge, tiling.time n hn']
          ring
        · rw [if_neg more, ← edge, tiling.time n hn']
          ring
      · rw [tiling.interior n hn' edge, if_pos inner, tiling.time n hn']
        ring
  have whole := prefix_eq N le_rfl
  rw [tiling.complete, if_neg (lt_irrefl C), add_zero] at whole
  exact whole

/-- **The radius times are the history's starts.** With the duration words those of the history
and `initial = s 0`, `S n = s n` for every `n ≤ N`. -/
theorem RadiusTiling.semanticStart_eq (tiling : RadiusTiling N C t0 t1 D s cell)
    (h : History.Data) (initial : ℚ) (origin : (initial : ℝ) = s 0)
    (durations : ∀ n, n < N → (h.duration n : ℝ) = D n) :
    ∀ n, n ≤ N → (semanticStart h initial n : ℝ) = s n := by
  intro n
  induction n with
  | zero =>
    intro _
    rw [History.semanticStart_zero, origin]
  | succ n ih =>
    intro hn
    rw [semanticStart_real_succ, ih (by omega), durations n (by omega), tiling.time n (by omega)]

/-- **The tiling as the containment of the history.** The time rows, the history's rows
`t0 0 = 0` and `t0 (c + 1) = t1 c`, the duration words of the history and `initial = 0` give
the containment hypothesis of `refined_height_history` and `sharp_refined_height_history`. -/
theorem RadiusTiling.history_inside (tiling : RadiusTiling N C t0 t1 D s cell)
    (h : History.Data) (hv : h.Valid) (initial : ℚ) (base : t0 0 = 0)
    (contact : ∀ c, c + 1 < C → t0 (c + 1) = t1 c) (origin : (initial : ℝ) = 0)
    (durations : ∀ n, n < N → (h.duration n : ℝ) = D n) :
    ∀ n, n < N → cell n < C ∧ t0 (cell n) ≤ semanticStart h initial n ∧
      (semanticStart h initial (n + 1) : ℝ) ≤ t1 (cell n) := by
  have starts := tiling.semanticStart_eq h initial (origin.trans tiling.start.symm) durations
  have positive (n : ℕ) (hn : n < N) : 0 ≤ D n := by
    rw [← durations n hn]
    exact_mod_cast (hv.2 n).le
  intro n hn
  rw [starts n hn.le, starts (n + 1) hn]
  exact tiling.inside base contact positive n hn

end Tiling

/-! ### The refined history -/

/-- **The drift height history on finer radius cells.** Per certificate cell `c < M` and mode a
checked port on `[t0 c, t1 c]` at rate `κ c m ≤ ρ c` with any growth word; radius cell `n < N`
inside certificate cell `cell n < M`, and `t0 c ≤ t1 c`; per radius cell the actual solution,
the drift allowances and the growth-free recursion; exact joins and the entry once; the
certificate exponent `∑_{c < M} ρ c (t1 c - t0 c) ≤ X ≤ 1` and `1 + X + X ^ 2 ≤ G`. Then on
every radius cell `n < N` the joint height error root is at most `G R (n + 1)`. -/
theorem refined_height_history (h : History.Data) (hv : h.Valid) (initial : ℚ) (N M : ℕ)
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
    (dominated : ∀ c, c < M → ∀ m, κ c m ≤ ρ c) (allowance : ℕ → Fin 3 → ℝ)
    (allowed : ∀ n, n < N → ∀ m, driftAllowance (h.cell n) (h.cell_valid hv n) m
      (semanticStart h initial n) (cf m) ≤ allowance n m)
    (R : ℕ → ℝ) (entry : errorRoot h hv initial U 0 (initial : ℝ) ≤ R 0)
    (outward : ∀ n, n < N → Real.sqrt (R n ^ 2 + ((h.cell n).I : ℝ) / 2) +
      Real.sqrt ((h.duration n : ℝ) * ((h.cell n).K : ℝ) / 2) +
      Real.sqrt (∑ m, allowance n m ^ 2) / Real.sqrt 2 ≤ R (n + 1))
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
  exact drift_height_history h hv initial N joined cf τ u U solution (fun n => ε (cell n))
    (fun n => κ (cell n))
    (fun n m => Real.exp (κ (cell n) m *
      ((semanticStart h initial (n + 1) : ℝ) - semanticStart h initial n)))
    (fun n => ρ (cell n)) restricted (fun n hn => dominated (cell n) (inside n hn).1) allowance
    allowed R entry outward X G
    ((refined_exponent_le h hv initial N M cell t0 t1 ρ inside ordered rate).trans exponent)
    range growth

/-- **The refined history at the final radius.** As `refined_height_history`, with the
monotone radii: on every radius cell `n < N` the joint height error root is at most `G R N`. -/
theorem refined_height_history_final (h : History.Data) (hv : h.Valid) (initial : ℚ) (N M : ℕ)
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
    (dominated : ∀ c, c < M → ∀ m, κ c m ≤ ρ c) (allowance : ℕ → Fin 3 → ℝ)
    (allowed : ∀ n, n < N → ∀ m, driftAllowance (h.cell n) (h.cell_valid hv n) m
      (semanticStart h initial n) (cf m) ≤ allowance n m)
    (R : ℕ → ℝ) (entry : errorRoot h hv initial U 0 (initial : ℝ) ≤ R 0)
    (outward : ∀ n, n < N → Real.sqrt (R n ^ 2 + ((h.cell n).I : ℝ) / 2) +
      Real.sqrt ((h.duration n : ℝ) * ((h.cell n).K : ℝ) / 2) +
      Real.sqrt (∑ m, allowance n m ^ 2) / Real.sqrt 2 ≤ R (n + 1))
    (X G : ℝ) (exponent : ∑ c ∈ range M, ρ c * (t1 c - t0 c) ≤ X) (range : X ≤ 1)
    (growth : 1 + X + X ^ 2 ≤ G) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤
        G * R N := by
  intro n hn t ht
  have bound := refined_height_history h hv initial N M joined cf τ u U solution cell t0 t1 inside
    ordered ε κ g ρ ports dominated allowance allowed R entry outward X G exponent range growth n
    hn t ht
  have unit : 0 ≤ G := by nlinarith [sq_nonneg X]
  exact bound.trans (mul_le_mul_of_nonneg_left
    (drift_radii_monotone h hv N allowance R outward N le_rfl (n + 1) hn) unit)

/-! ### The sharp kernel on finer radius cells -/

/-- **The sharp kernel history on finer radius cells.** `sharp_kernel_height_history` with the
kernel rows on the certificate cells `w c`, `c < M`, and the radius on the history cells
`n < N`. Hypotheses, in five groups.

Kernel rows: the basis rows, the rows of every certificate cell `c < M` (`SharpKernelRows` on
the words `w c` and the box `cert c`) and the history rows over the certificate cells.
Alignment of the contact: the lane parameters of the history are the basis words, radius cell
`n` lies inside certificate cell `cell n < M` (`(w (cell n)).start ≤ S n`,
`S (n + 1) ≤ (w (cell n)).stop`), and the pi words enclose `π`. Analytic premises:
`StepProfilePremise` on the radius cells. Modelling premises: the slice of every along-wind mode
at almost every time of each radius cell at the layer scale of its certificate cell; the actual
solution on each radius cell; exact joins. Words no kernel checks here: the drift allowances,
the entry `errorRoot ≤ R 0` and the growth-free radius recursion over the radius cells.

Then on every radius cell `n < N` the joint height error root is at most `G R (n + 1)`. The
port of a radius cell is read at the words of its certificate cell and the radius duration;
the exponent over the radius cells is at most the history row's over the certificate cells. -/
theorem sharp_refined_height_history (h : History.Data) (hv : h.Valid) (initial : ℚ) (N M : ℕ)
    (b : SharpBasis) (w : ℕ → SharpCell) (cert : ℕ → Certificate) {γ : ℝ → ℝ}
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
  -- the exponent over the radius cells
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
  -- the certificate words on each radius cell
  have upto (n : ℕ) (hn : n < N) : ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)), t ≤ (w (cell n)).stop :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => ht.2.trans (inside n hn).2.2
  have rows (n : ℕ) (hn : n < N) (m : Fin 3) (along : m ≠ 1) :=
    sharpRows_of_kernel (h.cell 0) (h.cell_valid hv 0) parameters basis
      (cells (cell n) (inside n hn).1) along (D := (h.duration n : ℝ)) (g := 1 + x n + x n ^ 2)
      ((modeRange n m along).trans ((single n hn).trans history.range)) (modeGrowth n hn m along)
  refine sharp_height_history h hv initial N joined cf τ u U solution
    (g := fun n => 1 + x n + x n ^ 2) (Nn := fun _ _ => 80) (L := fun _ _ => 16)
    (C := fun _ _ => b.normConstant) (T := fun _ _ => b.tailConstant)
    (a := fun n _ => (w (cell n)).scale) (b := fun n _ => b.budget / (w (cell n)).stop)
    (lam := fun n _ => (w (cell n)).lam) (kRelax := fun n _ => (w (cell n)).relaxed)
    (astar := fun n _ => (w (cell n)).norm) (c2 := fun _ _ => 1 / 150)
    (r := fun n _ => (w (cell n)).remote) (d := fun _ _ => b.budget) (θ := fun _ _ => b.young)
    (δ₁ := fun n _ => layerScale b (w (cell n))) (S₁ := fun _ _ => b.shear)
    (kCurve := fun _ m => b.strain (frequency m)) (e2 := fun _ _ => b.surface)
    (K := fun n m => 2 * ((w (cell n)).relaxed + (w (cell n)).remote + b.strain (frequency m)))
    (Tw := fun _ m => waveNumber (frequency m))
    (J := fun n m => jetNative b (w (cell n)) (frequency m))
    (Cw := fun n m => liftNative b (w (cell n)) (frequency m))
    (s := fun n _ => speedWord b (w (cell n))) (kJet := fun n m => (w (cell n)).jet m)
    (kLift := fun n m => (w (cell n)).coupling m) (kSurface := fun n m => (w (cell n)).surface m)
    (kSmall := fun n m => (w (cell n)).jet m + (w (cell n)).coupling m + (w (cell n)).surface m)
    (κ := fun n m => (w (cell n)).rate m) (γ := fun _ _ => γ) (fun n _ => cert (cell n))
    rows
    (fun n hn m along => sharpProfile_of_erfc basis pi premise.profile)
    (fun n hn m along => sharpBox_of_kernel (cells (cell n) (inside n hn).1).cell premise.profile)
    (fun n hn m along => (cells (cell n) (inside n hn).1).cell.definite)
    slices
    (fun n hn m along => ((premise.step n hn m along).and (upto n hn)).mono
      fun t ⟨step, ht⟩ => jet_word_of_step basis (cells (cell n) (inside n hn).1).cell pi step ht)
    (fun n hn m along => ((premise.step n hn m along).and (upto n hn)).mono
      fun t ⟨step, ht⟩ => lift_word_of_step basis (cells (cell n) (inside n hn).1).cell pi
        (windWave_along along) step ht)
    (fun n hn m along => ((premise.step n hn m along).and (upto n hn)).mono
      fun t ⟨step, ht⟩ => surface_word_of_step basis pi step ht)
    allowance allowed R entry outward X G exponent history.range history.growth

/-- **The sharp kernel history on finer radius cells at the final radius.** As
`sharp_refined_height_history`, with the monotone radii: on every radius cell `n < N` the joint
height error root is at most `G R N`. -/
theorem sharp_refined_height_history_final (h : History.Data) (hv : h.Valid) (initial : ℚ)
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
        G * R N := by
  intro n hn t ht
  have bound := sharp_refined_height_history h hv initial N M b w cert cf τ u U reserve X G basis
    cells history parameters cell inside pi premise slices solution joined allowance allowed R
    entry outward n hn t ht
  exact bound.trans (mul_le_mul_of_nonneg_left
    (drift_radii_monotone h hv N allowance R outward N le_rfl (n + 1) hn) history.growthWord.le)

end

end Navier.FreeSurface.PiecewiseCharge.DriftRefinedHistory

/-! Axiom pins. -/

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftRefinedHistory.fiber_duration_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftRefinedHistory.fiber_duration_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftRefinedHistory.refined_exponent_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftRefinedHistory.refined_exponent_le

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftRefinedHistory.refined_height_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftRefinedHistory.refined_height_history

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftRefinedHistory.refined_height_history_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftRefinedHistory.refined_height_history_final

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftRefinedHistory.sharp_refined_height_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftRefinedHistory.sharp_refined_height_history

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftRefinedHistory.sharp_refined_height_history_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftRefinedHistory.sharp_refined_height_history_final

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftRefinedHistory.RadiusTiling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftRefinedHistory.RadiusTiling

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftRefinedHistory.RadiusTiling.inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftRefinedHistory.RadiusTiling.inside

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftRefinedHistory.RadiusTiling.exponent_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftRefinedHistory.RadiusTiling.exponent_eq

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftRefinedHistory.RadiusTiling.semanticStart_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftRefinedHistory.RadiusTiling.semanticStart_eq

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftRefinedHistory.RadiusTiling.history_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftRefinedHistory.RadiusTiling.history_inside
