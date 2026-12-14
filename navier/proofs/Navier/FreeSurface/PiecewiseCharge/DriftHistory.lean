import Navier.FreeSurface.PiecewiseCharge.DriftSharpEnvelope
import Navier.FreeSurface.PiecewiseCharge.History

/-! A drift history: the cells of `drift_outward_cell_bound` chained in the joint poloidal root.

Over cell `n` of duration `D n` each mode carries a checked port at rate `κ n m ≤ ρ n`. Its growth
word may be any: `CellPort.withExp` swaps it for `exp (κ D)` and `CellPort.joint` raises it to
the joint word `exp (ρ n D n)`, so the quadratic words `1 + x + x ^ 2` of the cells are never
multiplied. With exact state joins both cells read one snapshot at a join, so the poloidal root
does not jump (`poloidalErrorRoot_join`). With `E n = exp (∑_{j < n} ρ j D j) ≥ 1` the cell
bound at `X = E n R n` and growth `exp (ρ n D n)` closes on the growth-free recursion
`√(R n ^ 2 + I n / 2) + √(D n K n / 2) + √(∑_m allowance n m ^ 2) / √2 ≤ R (n + 1)` at
`Z = E (n + 1) R (n + 1)`; the residual charge enters at `I / 2` and the kinematic charge at
`D K / 2`, as `drift_cell_bound` has them. The joint error root is entered once at the start
of the history and the joint height root read out once; `∑_n ρ n D n ≤ X ≤ 1` and
`1 + X + X ^ 2 ≤ G` give `E n ≤ G`. The sharp route is the instance of `sharp_cells`. -/

namespace Navier.FreeSurface.PiecewiseCharge.DriftHistory

open Set Filter MeasureTheory Finset
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceModeWeakEnergy
open Navier.Semantics.FreeSurfaceCellCertificate
open Navier.Semantics.FreeSurfaceModeCrosswind
open Navier.Semantics.FreeSurfaceModePortStability (exp_le_quadratic)
open Navier.Semantics.DriftLoad Navier.Semantics.DriftPort Navier.Semantics.DriftRows
open Navier.Semantics.DriftGalerkin Navier.Semantics.DefiniteCertificate
open Navier.Semantics.DriftSharpPort
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open TensorCell PhysicalModeAdapter ModalCandidate EnergyHistory
open DriftEnvelope DriftSharpEnvelope
open History (semanticStart semanticStart_zero semanticStart_real_succ semanticStart_strictMono
  reference reference_at_start reference_at_end errorRoot)

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-! ### Growth words of a checked cell -/

section Growth

variable {p : Point} {k : Frequency} {c : ℝ → DriftCoefficients} {a b ε κ g : ℝ}

/-- A checked cell stays one under a larger growth word. -/
theorem _root_.Navier.Semantics.DriftRows.CellPort.mono (cell : CellPort p k c a b ε κ g)
    {g' : ℝ} (larger : g ≤ g') :
    CellPort p k c a b ε κ g' where
  port := cell.port
  half := cell.half
  rate := cell.rate
  growth s hs t ht order := (cell.growth s hs t ht order).trans larger

/-- A checked cell at rate `κ` on `[a, b]` with `b - a = D` grows by at most `exp (ρ D)` for every
`ρ ≥ κ`: on `s ≤ t` in the cell `(t - s) κ ≤ (t - s) ρ ≤ D ρ`. -/
theorem _root_.Navier.Semantics.DriftRows.CellPort.joint (cell : CellPort p k c a b ε κ g)
    {D ρ : ℝ} (duration : b - a = D)
    (dominated : κ ≤ ρ) : CellPort p k c a b ε κ (Real.exp (ρ * D)) where
  port := cell.port
  half := cell.half
  rate := cell.rate
  growth s hs t ht order := by
    rw [intervalIntegral.integral_const, smul_eq_mul, Real.exp_le_exp]
    have elapsed : 0 ≤ t - s := sub_nonneg.mpr order
    have within : t - s ≤ D := by linarith [hs.1, ht.2]
    have rate : 0 ≤ ρ := cell.rate.trans dominated
    calc (t - s) * κ ≤ (t - s) * ρ := mul_le_mul_of_nonneg_left dominated elapsed
      _ ≤ D * ρ := mul_le_mul_of_nonneg_right within rate
      _ = ρ * D := mul_comm _ _

/-- **Any growth word to the exponential.** A checked cell with any growth word is the same cell
with growth word `exp (κ D)`, `D = b - a`: the port, share and rate do not change. -/
theorem _root_.Navier.Semantics.DriftRows.CellPort.withExp (cell : CellPort p k c a b ε κ g)
    {D : ℝ} (duration : b - a = D) :
    CellPort p k c a b ε κ (Real.exp (κ * D)) :=
  cell.joint duration le_rfl

end Growth

/-! ### The join -/

/-- **Poloidal join.** With the exact state join after cell `n`, the poloidal root of cell `n` at
its end equals the poloidal root of cell `n + 1` at its start: both read the snapshot of
`h.states n 2 = h.states (n + 1) 0`, so the root does not jump. -/
theorem poloidalErrorRoot_join (h : History.Data) (hv : h.Valid) (initial : ℚ) (n : ℕ)
    (joined : h.states n 2 = h.states (n + 1) 0)
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m)) :
    poloidalErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U
        (semanticStart h initial (n + 1)) =
      poloidalErrorRoot (h.cell (n + 1)) (h.cell_valid hv (n + 1))
        (semanticStart h initial (n + 1)) U (semanticStart h initial (n + 1)) := by
  unfold poloidalErrorRoot
  change Real.sqrt (∑ m, ‖poloidalX _ _ (U m _ - reference h hv initial n m _)‖ ^ 2 / 2) =
    Real.sqrt (∑ m, ‖poloidalX _ _ (U m _ - reference h hv initial (n + 1) m _)‖ ^ 2 / 2)
  simp_rw [reference_at_end, reference_at_start, joined]

/-! ### The actual solution on a cell -/

/-- The decoded load of cell `n`, read at the point of the history. -/
def cellLoad (h : History.Data) (hv : h.Valid) (initial : ℚ) (n : ℕ) (m : Fin 3) (t : ℝ) :
    StrongDual ℝ (V (History.point h hv) (frequency m)) :=
  load (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) t

/-- The actual drift solution on cell `n` of a history: drift coefficients measurable and bounded
on the cell, a square integrable remainder `τ` that annihilates poloidal tests, and the actual
weak solution class `u` of the decoded load plus the drift load plus `τ` with its continuous
representative `U`. -/
structure DriftSolutionOn (h : History.Data) (hv : h.Valid) (initial : ℚ)
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m)) (n : ℕ) : Prop where
  measurable : ∀ m, AEStronglyMeasurable (cf m)
    (timeMeasure (semanticStart h initial n) (semanticStart h initial (n + 1)))
  bounded : ∃ Cc : ℝ, ∀ m, ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
    (semanticStart h initial (n + 1)), ‖cf m t‖ ≤ Cc
  remainder : ∀ m, MemLp (τ m) 2
    (timeMeasure (semanticStart h initial n) (semanticStart h initial (n + 1)))
  transverse : ∀ m, ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
    (semanticStart h initial (n + 1)), (τ m t).comp (poloidalV _ _) = 0
  memLp : ∀ m, MemLp (u m) 2
    (timeMeasure (semanticStart h initial n) (semanticStart h initial (n + 1)))
  weak : ∀ m, HasWeakTimeDerivative _ _ (semanticStart h initial n)
    (semanticStart h initial (n + 1)) (u m)
    (evolutionRhs _ _ (fun t => cellLoad h hv initial n m t + driftLoad _ _ (cf m t) (u m t) +
      τ m t) (u m))
  continuous : ∀ m, ContinuousOn (U m)
    (Icc (semanticStart h initial n) (semanticStart h initial (n + 1)))
  representative : ∀ m, U m =ᵐ[timeMeasure (semanticStart h initial n)
    (semanticStart h initial (n + 1))] fun t => stateInclusion _ _ (u m t)

/-! ### One cell of the chain -/

private theorem chain_cell (h : History.Data) (hv : h.Valid) (initial : ℚ) (n : ℕ)
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    (solution : DriftSolutionOn h hv initial cf τ u U n) (ε κ g : Fin 3 → ℝ) (ρ : ℝ)
    (ports : ∀ m, CellPort (History.point h hv) (frequency m) (cf m) (semanticStart h initial n)
      (semanticStart h initial (n + 1)) (ε m) (κ m) (g m))
    (dominated : ∀ m, κ m ≤ ρ) (allowance : Fin 3 → ℝ)
    (allowed : ∀ m, driftAllowance (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n)
      (cf m) ≤ allowance m)
    {E R0 R1 : ℝ} (unit : 1 ≤ E)
    (hX : poloidalErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U
      (semanticStart h initial n) ≤ E * R0)
    (outward : Real.sqrt (R0 ^ 2 + ((h.cell n).I : ℝ) / 2) +
      Real.sqrt ((h.duration n : ℝ) * ((h.cell n).K : ℝ) / 2) +
      Real.sqrt (∑ m, allowance m ^ 2) / Real.sqrt 2 ≤ R1)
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
  have hI : (0 : ℝ) ≤ ((h.cell n).I : ℝ) := by
    exact_mod_cast (h.cell n).I_nonneg (h.cell_valid hv n)
  have E0 : 0 ≤ E := zero_le_one.trans unit
  have hA : Real.sqrt ((E * R0) ^ 2 + ((h.cell n).I : ℝ) / 2) ≤
      E * Real.sqrt (R0 ^ 2 + ((h.cell n).I : ℝ) / 2) := by
    have square : 1 ≤ E ^ 2 := one_le_pow₀ unit
    have root : Real.sqrt ((E * R0) ^ 2 + ((h.cell n).I : ℝ) / 2) ≤
        Real.sqrt (E ^ 2 * (R0 ^ 2 + ((h.cell n).I : ℝ) / 2)) :=
      Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr square) hI])
    rwa [Real.sqrt_mul (sq_nonneg E), Real.sqrt_sq E0] at root
  have scaleUp {x : ℝ} (hx : 0 ≤ x) : x ≤ E * x := le_mul_of_one_le_left hx unit
  have total := add_le_add (add_le_add hA (scaleUp (Real.sqrt_nonneg
    ((h.duration n : ℝ) * ((h.cell n).K : ℝ) / 2))))
    (scaleUp (div_nonneg (Real.sqrt_nonneg (∑ m, allowance m ^ 2)) (Real.sqrt_nonneg 2)))
  have step : Real.exp (ρ * (h.duration n : ℝ)) *
      (E * Real.sqrt (R0 ^ 2 + ((h.cell n).I : ℝ) / 2) +
        E * Real.sqrt ((h.duration n : ℝ) * ((h.cell n).K : ℝ) / 2) +
        E * (Real.sqrt (∑ m, allowance m ^ 2) / Real.sqrt 2)) ≤
      Real.exp (ρ * (h.duration n : ℝ)) * E * R1 := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left outward E0
  exact drift_outward_cell_bound (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) ε κ
    cf cell
    (by intro m; have hm := solution.measurable m; rw [succ] at hm; exact hm)
    (by intro m; have hm := bounded m; rw [succ] at hm; exact hm) τ
    (by intro m; have hm := solution.remainder m; rw [succ] at hm; exact hm)
    (by intro m; have hm := solution.transverse m; rw [succ] at hm; exact hm) u U
    (by intro m; have hm := solution.memLp m; rw [succ] at hm; exact hm)
    (by intro m; have hm := solution.weak m; rw [succ] at hm; exact hm)
    (by intro m; have hm := solution.continuous m; rw [succ] at hm; exact hm)
    (by intro m; have hm := solution.representative m; rw [succ] at hm; exact hm)
    allowance allowed (E * R0) _ _ _ _ hX hA (scaleUp (Real.sqrt_nonneg _)) (scaleUp
      (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg 2))) step t (by rw [succ] at ht; exact ht)

/-! ### The history -/

/-- **The poloidal history.** Per cell `n < N` and mode a checked port at rate `κ n m ≤ ρ n` with
any growth word, the drift allowances, the actual solution on the cell, exact joins, the entry
`errorRoot ≤ R 0` once and the growth-free recursion for `R`. Then at the start of cell `n ≤ N`
the poloidal root is at most `exp (∑_{j < n} ρ j D j) R n`, and on cell `n < N` at most
`exp (∑_{j ≤ n} ρ j D j) R (n + 1)`. -/
theorem drift_poloidal_history (h : History.Data) (hv : h.Valid) (initial : ℚ) (N : ℕ)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (ε κ g : ℕ → Fin 3 → ℝ) (ρ : ℕ → ℝ)
    (ports : ∀ n, n < N → ∀ m, CellPort (History.point h hv) (frequency m) (cf m)
      (semanticStart h initial n) (semanticStart h initial (n + 1)) (ε n m) (κ n m) (g n m))
    (dominated : ∀ n, n < N → ∀ m, κ n m ≤ ρ n) (allowance : ℕ → Fin 3 → ℝ)
    (allowed : ∀ n, n < N → ∀ m, driftAllowance (h.cell n) (h.cell_valid hv n) m
      (semanticStart h initial n) (cf m) ≤ allowance n m)
    (R : ℕ → ℝ) (entry : errorRoot h hv initial U 0 (initial : ℝ) ≤ R 0)
    (outward : ∀ n, n < N → Real.sqrt (R n ^ 2 + ((h.cell n).I : ℝ) / 2) +
      Real.sqrt ((h.duration n : ℝ) * ((h.cell n).K : ℝ) / 2) +
      Real.sqrt (∑ m, allowance n m ^ 2) / Real.sqrt 2 ≤ R (n + 1)) :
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
    exact chain_cell h hv initial n cf τ u U (solution n hn) (ε n) (κ n) (g n) (ρ n) (ports n hn)
      (dominated n hn) (allowance n) (allowed n hn) (unit n hn.le) hX (outward n hn) t ht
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

/-- **The drift height history.** Under the hypotheses of `drift_poloidal_history`, the joint
exponent `∑_{n < N} ρ n D n ≤ X ≤ 1` and the growth word `1 + X + X ^ 2 ≤ G`, on every cell
`n < N` the joint height error root is at most `G R (n + 1)`. Entry and readout happen once. -/
theorem drift_height_history (h : History.Data) (hv : h.Valid) (initial : ℚ) (N : ℕ)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (ε κ g : ℕ → Fin 3 → ℝ) (ρ : ℕ → ℝ)
    (ports : ∀ n, n < N → ∀ m, CellPort (History.point h hv) (frequency m) (cf m)
      (semanticStart h initial n) (semanticStart h initial (n + 1)) (ε n m) (κ n m) (g n m))
    (dominated : ∀ n, n < N → ∀ m, κ n m ≤ ρ n) (allowance : ℕ → Fin 3 → ℝ)
    (allowed : ∀ n, n < N → ∀ m, driftAllowance (h.cell n) (h.cell_valid hv n) m
      (semanticStart h initial n) (cf m) ≤ allowance n m)
    (R : ℕ → ℝ) (entry : errorRoot h hv initial U 0 (initial : ℝ) ≤ R 0)
    (outward : ∀ n, n < N → Real.sqrt (R n ^ 2 + ((h.cell n).I : ℝ) / 2) +
      Real.sqrt ((h.duration n : ℝ) * ((h.cell n).K : ℝ) / 2) +
      Real.sqrt (∑ m, allowance n m ^ 2) / Real.sqrt 2 ≤ R (n + 1))
    (X G : ℝ) (exponent : ∑ n ∈ range N, ρ n * (h.duration n : ℝ) ≤ X) (range : X ≤ 1)
    (growth : 1 + X + X ^ 2 ≤ G) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤
        G * R (n + 1) := by
  intro n hn t ht
  have chain := (drift_poloidal_history h hv initial N joined cf τ u U solution ε κ g ρ ports
    dominated allowance allowed R entry outward).2 n hn t ht
  have part (j : ℕ) (hj : j < N) : 0 ≤ ρ j * (h.duration j : ℝ) :=
    mul_nonneg ((ports j hj 0).rate.trans (dominated j hj 0)) (by exact_mod_cast (hv.2 j).le)
  have prefix_le : ∑ j ∈ Finset.range (n + 1), ρ j * (h.duration j : ℝ) ≤ X :=
    (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hn)
      fun j hj _ => part j (mem_range.mp hj)).trans exponent
  have nonnegative : 0 ≤ X :=
    ((sum_nonneg fun j hj => part j (by have := mem_range.mp hj; omega) :
      0 ≤ ∑ j ∈ Finset.range (n + 1), ρ j * (h.duration j : ℝ))).trans prefix_le
  have radius : 0 ≤ R (n + 1) := by
    have := outward n hn
    have := Real.sqrt_nonneg (R n ^ 2 + ((h.cell n).I : ℝ) / 2)
    have := Real.sqrt_nonneg ((h.duration n : ℝ) * ((h.cell n).K : ℝ) / 2)
    have := div_nonneg (Real.sqrt_nonneg (∑ m, allowance n m ^ 2)) (Real.sqrt_nonneg 2)
    linarith
  have factor : Real.exp (∑ j ∈ Finset.range (n + 1), ρ j * (h.duration j : ℝ)) ≤ G :=
    ((Real.exp_le_exp.mpr prefix_le).trans (exp_le_quadratic nonnegative range)).trans growth
  exact (drift_readout (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t).trans
    (chain.trans (mul_le_mul_of_nonneg_right factor radius))

/-- The radii of the growth-free recursion are monotone: `R j ≤ R n` for `j ≤ n ≤ N`. -/
theorem drift_radii_monotone (h : History.Data) (hv : h.Valid) (N : ℕ) (allowance : ℕ → Fin 3 → ℝ)
    (R : ℕ → ℝ)
    (outward : ∀ n, n < N → Real.sqrt (R n ^ 2 + ((h.cell n).I : ℝ) / 2) +
      Real.sqrt ((h.duration n : ℝ) * ((h.cell n).K : ℝ) / 2) +
      Real.sqrt (∑ m, allowance n m ^ 2) / Real.sqrt 2 ≤ R (n + 1)) :
    ∀ n, n ≤ N → ∀ j, j ≤ n → R j ≤ R n := by
  have step (n : ℕ) (hn : n < N) : R n ≤ R (n + 1) := by
    have hI : (0 : ℝ) ≤ ((h.cell n).I : ℝ) := by
      exact_mod_cast (h.cell n).I_nonneg (h.cell_valid hv n)
    have root : R n ≤ Real.sqrt (R n ^ 2 + ((h.cell n).I : ℝ) / 2) :=
      (le_abs_self _).trans (by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith))
    have := Real.sqrt_nonneg ((h.duration n : ℝ) * ((h.cell n).K : ℝ) / 2)
    have := div_nonneg (Real.sqrt_nonneg (∑ m, allowance n m ^ 2)) (Real.sqrt_nonneg 2)
    linarith [outward n hn]
  intro n hn j hj
  induction n with
  | zero =>
    have : j = 0 := by omega
    rw [this]
  | succ n ih =>
    rcases Nat.lt_or_ge j (n + 1) with below | above
    · exact (ih (by omega) (by omega)).trans (step n (by omega))
    · rw [show j = n + 1 by omega]

/-- **The drift height history at the final radius.** As `drift_height_history`, with the
monotone radii: on every cell `n < N` the joint height error root is at most `G R N`. -/
theorem drift_height_history_final (h : History.Data) (hv : h.Valid) (initial : ℚ) (N : ℕ)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (ε κ g : ℕ → Fin 3 → ℝ) (ρ : ℕ → ℝ)
    (ports : ∀ n, n < N → ∀ m, CellPort (History.point h hv) (frequency m) (cf m)
      (semanticStart h initial n) (semanticStart h initial (n + 1)) (ε n m) (κ n m) (g n m))
    (dominated : ∀ n, n < N → ∀ m, κ n m ≤ ρ n) (allowance : ℕ → Fin 3 → ℝ)
    (allowed : ∀ n, n < N → ∀ m, driftAllowance (h.cell n) (h.cell_valid hv n) m
      (semanticStart h initial n) (cf m) ≤ allowance n m)
    (R : ℕ → ℝ) (entry : errorRoot h hv initial U 0 (initial : ℝ) ≤ R 0)
    (outward : ∀ n, n < N → Real.sqrt (R n ^ 2 + ((h.cell n).I : ℝ) / 2) +
      Real.sqrt ((h.duration n : ℝ) * ((h.cell n).K : ℝ) / 2) +
      Real.sqrt (∑ m, allowance n m ^ 2) / Real.sqrt 2 ≤ R (n + 1))
    (X G : ℝ) (exponent : ∑ n ∈ range N, ρ n * (h.duration n : ℝ) ≤ X) (range : X ≤ 1)
    (growth : 1 + X + X ^ 2 ≤ G) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤ G * R N := by
  intro n hn t ht
  have bound := drift_height_history h hv initial N joined cf τ u U solution ε κ g ρ ports dominated
    allowance allowed R entry outward X G exponent range growth n hn t ht
  have unit : 0 ≤ G := by nlinarith [sq_nonneg X]
  exact bound.trans (mul_le_mul_of_nonneg_left
    (drift_radii_monotone h hv N allowance R outward N le_rfl (n + 1) hn) unit)

/-! ### The sharp route -/

/-- **The sharp drift height history.** Per cell `n < N` the rows on real words of the two
along-wind modes (`SharpRows` at the cell's growth word `g n`), the profile, box, certificate,
slice and kernel premises of `sharp_cells`, the actual solution, the allowances, exact joins,
the entry once and the growth-free recursion; the joint exponent over the per-cell maximum
`∑_{n < N} max (κ n 0) (κ n 2) D n ≤ X ≤ 1` and `1 + X + X ^ 2 ≤ G`. Then on every cell the
joint height error root is at most `G R (n + 1)`. The crosswind mode is at rate zero; the words
`g n` are never chained. -/
theorem sharp_height_history (h : History.Data) (hv : h.Valid) (initial : ℚ) (N : ℕ)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    {g : ℕ → ℝ} {Nn : ℕ → Fin 3 → ℕ}
    {L C T a b lam kRelax astar c2 r d θ δ₁ S₁ kCurve e2 K Tw J Cw s kJet kLift kSurface kSmall
      κ : ℕ → Fin 3 → ℝ} {γ : ℕ → Fin 3 → ℝ → ℝ} (cert : ℕ → Fin 3 → Certificate)
    (rows : ∀ n, n < N → ∀ m, m ≠ 1 → SharpRows (History.point h hv) (frequency m) (Nn n m)
      (L n m) (C n m) (T n m) (a n m) (b n m) (lam n m) (kRelax n m) (astar n m) (c2 n m) (r n m)
      (d n m) (θ n m) (δ₁ n m) (S₁ n m) (kCurve n m) (e2 n m) (K n m) (h.duration n : ℝ) (Tw n m)
      (J n m) (Cw n m) (s n m) (kJet n m) (kLift n m) (kSurface n m) (kSmall n m) (κ n m) (g n))
    (profile : ∀ n, n < N → ∀ m, m ≠ 1 → SharpProfile (γ n m) (L n m) (C n m) (T n m))
    (box : ∀ n, n < N → ∀ m, m ≠ 1 → (cert n m).Encloses ((lam n m : ℂ) •
      massMatrix (Nn n m) (L n m) - ((a n m : ℂ) • shearMatrix (γ n m) (Nn n m) (L n m) -
        (b n m : ℂ) • stiffnessMatrix (Nn n m) (L n m))))
    (check : ∀ n, n < N → ∀ m, m ≠ 1 → (cert n m).Checks (Nn n m + 1))
    (slices : ∀ n, n < N → ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)),
        SharpSlice (History.point h hv) (shear (cf m t)) (γ n m) (δ₁ n m) (S₁ n m))
    (jetWord : ∀ n, n < N → ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)),
        ‖jetKernel (History.point h hv) (frequency m) (jet (cf m t))‖ ≤ J n m)
    (liftWord : ∀ n, n < N → ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)),
        liftNorm (History.point h hv) (frequency m) (lift (cf m t)) ≤ Cw n m)
    (surfaceWord : ∀ n, n < N → ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)), |surface (cf m t)| ≤ s n m)
    (allowance : ℕ → Fin 3 → ℝ)
    (allowed : ∀ n, n < N → ∀ m, driftAllowance (h.cell n) (h.cell_valid hv n) m
      (semanticStart h initial n) (cf m) ≤ allowance n m)
    (R : ℕ → ℝ) (entry : errorRoot h hv initial U 0 (initial : ℝ) ≤ R 0)
    (outward : ∀ n, n < N → Real.sqrt (R n ^ 2 + ((h.cell n).I : ℝ) / 2) +
      Real.sqrt ((h.duration n : ℝ) * ((h.cell n).K : ℝ) / 2) +
      Real.sqrt (∑ m, allowance n m ^ 2) / Real.sqrt 2 ≤ R (n + 1))
    (X G : ℝ)
    (exponent : ∑ n ∈ range N, max (κ n 0) (κ n 2) * (h.duration n : ℝ) ≤ X) (range : X ≤ 1)
    (growth : 1 + X + X ^ 2 ≤ G) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤
        G * R (n + 1) := by
  have succ (n : ℕ) := semanticStart_real_succ h initial n
  have cells (n : ℕ) (hn : n < N) := sharp_cells (h.cell n) (h.cell_valid hv n)
    (semanticStart h initial n) cf (cert n) (rows n hn) (profile n hn) (box n hn) (check n hn)
    (by intro m hm; have e := slices n hn m hm; rw [succ] at e; exact e)
    (by intro m hm; have e := jetWord n hn m hm; rw [succ] at e; exact e)
    (by intro m hm; have e := liftWord n hn m hm; rw [succ] at e; exact e)
    (by intro m hm; have e := surfaceWord n hn m hm; rw [succ] at e; exact e)
  have ports (n : ℕ) (hn : n < N) (m : Fin 3) : CellPort (History.point h hv) (frequency m) (cf m)
      (semanticStart h initial n) (semanticStart h initial (n + 1))
      (![d n 0 * (1 + θ n 0) + e2 n 0, 0, d n 2 * (1 + θ n 2) + e2 n 2] m)
      (![κ n 0, 0, κ n 2] m) (g n) := by
    rw [succ]
    exact cells n hn m
  have dominated (n : ℕ) (hn : n < N) (m : Fin 3) : ![κ n 0, 0, κ n 2] m ≤ max (κ n 0) (κ n 2) := by
    fin_cases m
    · exact le_max_left _ _
    · exact (ports n hn 0).rate.trans (le_max_left _ _)
    · exact le_max_right _ _
  exact drift_height_history h hv initial N joined cf τ u U solution
    (fun n => ![d n 0 * (1 + θ n 0) + e2 n 0, 0, d n 2 * (1 + θ n 2) + e2 n 2])
    (fun n => ![κ n 0, 0, κ n 2]) (fun n _ => g n) (fun n => max (κ n 0) (κ n 2)) ports dominated
    allowance allowed R entry outward X G exponent range growth

end

end Navier.FreeSurface.PiecewiseCharge.DriftHistory

/-! Axiom pins. -/

/-- info: 'Navier.Semantics.DriftRows.CellPort.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRows.CellPort.mono

/-- info: 'Navier.Semantics.DriftRows.CellPort.joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRows.CellPort.joint

/-- info: 'Navier.Semantics.DriftRows.CellPort.withExp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Semantics.DriftRows.CellPort.withExp

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftHistory.poloidalErrorRoot_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftHistory.poloidalErrorRoot_join

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftHistory.cellLoad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftHistory.cellLoad

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftHistory.DriftSolutionOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftHistory.DriftSolutionOn

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftHistory.drift_poloidal_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftHistory.drift_poloidal_history

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftHistory.drift_height_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftHistory.drift_height_history

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftHistory.drift_radii_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftHistory.drift_radii_monotone

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftHistory.drift_height_history_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftHistory.drift_height_history_final

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftHistory.sharp_height_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftHistory.sharp_height_history
