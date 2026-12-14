import Navier.FreeSurface.PiecewiseCharge.DriftCheckedHeight
import Navier.Semantics.DriftSlab

/-! The drift height bound on the no-slip slab profile, with the shape premises of the step
discharged.

`sharp_cells_slab`, `sharp_height_history_slab`, `sharp_refined_height_history_slab` (and its
final-radius form), `sharp_radius_height_bound_slab` and `sharp_checked_height_bound_slab` are
the landed sharp chain with two changes. The shape is `γ = erfc (· / 2)`: its continuity, near
and far moments are theorems and its moment premise follows from the containment rows of the
kernel's moment words against the Lean table (`MomentTableRows`, `erfcProfile_of_rows`,
`sharpProfile_of_rows`). The slices are slab slices (`SharpSliceSlab`,
`sharp_cellPort_of_checks_slab`), whose image part the existing remote row covers because the
kernel's tail word is `T = 2^-128 / (64 π_lo) ≥ 1024 exp (-128)` (`tailConstant_slab`). In the
final theorem the slab slices come from the modelling premise that at almost every time `t` of
each radius cell the shear of each along-wind mode is the slab profile `slabShear` at the depth
of the model point, the model layer scale `k0 √(ν t)` and the shear word `S`
(`slabSlice_of_laminar`). `StepAt` (the jet, lift and surface words of the step coefficients)
and the physical layer premise remain premises. -/

namespace Navier.FreeSurface.PiecewiseCharge.DriftSlabHeight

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
open Navier.Semantics.ErfcShape Navier.Semantics.DriftSlab
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open TensorCell PhysicalModeAdapter ModalCandidate EnergyHistory
open DriftEnvelope DriftSharpEnvelope DriftHistory DriftSharpKernel DriftRefinedHistory
open DriftAllowanceRows DriftRadiusMeaning DriftReaders DriftCheckedHeight
open History (semanticStart semanticStart_zero semanticStart_real_succ semanticStart_strictMono
  errorRoot)

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-- **A laminar slab time is a slab slice.** With the basis rows, at a time `0 < t ≤ t1` of a
cell, a shear class equal almost everywhere to the slab profile at the model layer scale
`k0 √(ν t)` and the shear word is a slab slice at the cell's layer scale `k0 √(ν t1)`. -/
theorem slabSlice_of_laminar {b : SharpBasis} {w : SharpCell} {p : Point} {g : L2} {t : ℝ}
    (basis : SharpBasisRows b) (tpos : 0 < t) (stop : t ≤ w.stop)
    (slab : (g : ℝ → ℝ) =ᵐ[unitMeasure]
      slabShear p.1.depth (b.base * Real.sqrt (b.kinematic * t)) b.shear) :
    SharpSliceSlab p g (layerScale b w) b.shear := by
  have ν : 0 < b.kinematic := mul_pos (basis.parameters 2) (inv_pos.2 (basis.parameters 1))
  have k0 : 0 < b.base := basis.parameters 5
  have δpos : 0 < b.base * Real.sqrt (b.kinematic * t) :=
    mul_pos k0 (Real.sqrt_pos.2 (mul_pos ν tpos))
  have δle : b.base * Real.sqrt (b.kinematic * t) ≤ layerScale b w :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left stop ν.le)) k0.le
  exact sharpSliceSlab_of_slab slab δpos δle (mul_le_mul_of_nonneg_left δle (abs_nonneg _))

/-- **The landed step premise from the containment rows.** With the moment containment rows,
`StepProfilePremise` holds for `γ = erfc (· / 2)` as soon as `StepAt` does: its profile part is
`erfcProfile_of_rows`. -/
theorem stepProfilePremise_of_rows (h : History.Data) (hv : h.Valid) (initial : ℚ) (N : ℕ)
    (b : SharpBasis) (cf : Fin 3 → ℝ → DriftCoefficients)
    (moments : MomentTableRows b.lower b.upper)
    (step : ∀ n, n < N → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)), StepAt (History.point h hv) (frequency m) b (cf m t) t) :
    StepProfilePremise h hv initial N b shape cf where
  profile := erfcProfile_of_rows moments
  step := step

/-- The benchmark cells on the slab: the modes `(1, 0)` and `(1, 2)` by
`sharp_cellPort_of_checks_slab` at their own words on `[0, 16]` with the shape
`γ = erfc (· / 2)`, the crosswind mode `(0, 2)` at share and rate zero, all under the growth
word `g`. -/
theorem sharp_cells_slab (c : CellData) (hc : c.Valid) (start : ℝ) {g : ℝ} {N : Fin 3 → ℕ}
    {C T a b lam kRelax astar c2 r d θ δ₁ S₁ kCurve e2 K Tw J Cw s kJet kLift kSurface kSmall
      κ : Fin 3 → ℝ}
    (cf : Fin 3 → ℝ → DriftCoefficients) (cert : Fin 3 → Certificate)
    (rows : ∀ m, m ≠ 1 → SharpRows (point c hc) (frequency m) (N m) 16 (C m) (T m) (a m)
      (b m) (lam m) (kRelax m) (astar m) (c2 m) (r m) (d m) (θ m) (δ₁ m) (S₁ m) (kCurve m) (e2 m)
      (K m) (c.duration : ℝ) (Tw m) (J m) (Cw m) (s m) (kJet m) (kLift m) (kSurface m)
      (kSmall m) (κ m) g)
    (profile : ∀ m, m ≠ 1 → SharpProfile shape 16 (C m) (T m))
    (word : ∀ m, m ≠ 1 → 1024 * Real.exp (-128) ≤ T m)
    (box : ∀ m, m ≠ 1 → (cert m).Encloses ((lam m : ℂ) • massMatrix (N m) 16 -
      ((a m : ℂ) • shearMatrix shape (N m) 16 - (b m : ℂ) • stiffnessMatrix (N m) 16)))
    (check : ∀ m, m ≠ 1 → (cert m).Checks (N m + 1))
    (slices : ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)),
      SharpSliceSlab (point c hc) (shear (cf m t)) (δ₁ m) (S₁ m))
    (jetWord : ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)),
      ‖jetKernel (point c hc) (frequency m) (jet (cf m t))‖ ≤ J m)
    (liftWord : ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)),
      liftNorm (point c hc) (frequency m) (lift (cf m t)) ≤ Cw m)
    (surfaceWord : ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure start (start + (c.duration : ℝ)),
      |surface (cf m t)| ≤ s m) :
    ∀ m, CellPort (point c hc) (frequency m) (cf m) start (start + (c.duration : ℝ))
      (![d 0 * (1 + θ 0) + e2 0, 0, d 2 * (1 + θ 2) + e2 2] m) (![κ 0, 0, κ 2] m) g := by
  have mode (m : Fin 3) (along : m ≠ 1) :=
    sharp_cellPort_of_checks_slab (point c hc) (frequency m) (t0 := start)
      (t1 := start + (c.duration : ℝ)) (by ring) (rows m along) (profile m along) (word m along)
      (cert m)
      (box m along) (check m along) (slices m along) (jetWord m along) (liftWord m along)
      (surfaceWord m along)
  exact benchmark_cells c hc start (fun m => d m * (1 + θ m) + e2 m) κ cf (mode 0 (by decide))
    (mode 2 (by decide))

/-- **The sharp drift height history on the slab.** `sharp_height_history` on `[0, 16]` with
`γ = erfc (· / 2)`, tail words `T ≥ 1024 exp (-128)` and slab slices: per cell `n < N` the rows
of the two along-wind modes at the growth word `g n`, the profile, tail word, box, certificate,
slab slice and kernel premises of `sharp_cells_slab`, the actual solution, the allowances, exact
joins, the entry once, the growth-free recursion, `∑_{n < N} max (κ n 0) (κ n 2) D n ≤ X ≤ 1`
and `1 + X + X ^ 2 ≤ G`. Then on every cell the joint height error root is at most
`G R (n + 1)`. -/
theorem sharp_height_history_slab (h : History.Data) (hv : h.Valid) (initial : ℚ) (N : ℕ)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m))
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    {g : ℕ → ℝ} {Nn : ℕ → Fin 3 → ℕ}
    {C T a b lam kRelax astar c2 r d θ δ₁ S₁ kCurve e2 K Tw J Cw s kJet kLift kSurface kSmall
      κ : ℕ → Fin 3 → ℝ} (cert : ℕ → Fin 3 → Certificate)
    (rows : ∀ n, n < N → ∀ m, m ≠ 1 → SharpRows (History.point h hv) (frequency m) (Nn n m)
      16 (C n m) (T n m) (a n m) (b n m) (lam n m) (kRelax n m) (astar n m) (c2 n m) (r n m)
      (d n m) (θ n m) (δ₁ n m) (S₁ n m) (kCurve n m) (e2 n m) (K n m) (h.duration n : ℝ) (Tw n m)
      (J n m) (Cw n m) (s n m) (kJet n m) (kLift n m) (kSurface n m) (kSmall n m) (κ n m) (g n))
    (profile : ∀ n, n < N → ∀ m, m ≠ 1 → SharpProfile shape 16 (C n m) (T n m))
    (word : ∀ n, n < N → ∀ m, m ≠ 1 → 1024 * Real.exp (-128) ≤ T n m)
    (box : ∀ n, n < N → ∀ m, m ≠ 1 → (cert n m).Encloses ((lam n m : ℂ) •
      massMatrix (Nn n m) 16 - ((a n m : ℂ) • shearMatrix shape (Nn n m) 16 -
        (b n m : ℂ) • stiffnessMatrix (Nn n m) 16)))
    (check : ∀ n, n < N → ∀ m, m ≠ 1 → (cert n m).Checks (Nn n m + 1))
    (slices : ∀ n, n < N → ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)),
        SharpSliceSlab (History.point h hv) (shear (cf m t)) (δ₁ n m) (S₁ n m))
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
  have cells (n : ℕ) (hn : n < N) := sharp_cells_slab (h.cell n) (h.cell_valid hv n)
    (semanticStart h initial n) cf (cert n) (rows n hn) (profile n hn) (word n hn) (box n hn)
    (check n hn)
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

/-- **The sharp kernel history on finer radius cells, on the slab.** As
`sharp_refined_height_history`. Hypotheses by group.

Kernel rows: the basis rows, the rows of every certificate cell `c < M`, the history rows, and
the containment rows of the moment words against the Lean table (`MomentTableRows`). Alignment:
the lane parameters, radius cell `n` inside certificate cell `cell n < M`, the pi words.
Analytic premise: `StepAt` of every along-wind mode at almost every time of each radius cell
(the shape premises are theorems). Modelling premises: the slab slice of every along-wind mode
at almost every time of each radius cell at the layer scale of its certificate cell; the actual
solution; exact joins. Words no kernel checks here: the drift allowances, the entry and the
growth-free radius recursion.

Then on every radius cell `n < N` the joint height error root is at most `G R (n + 1)`. -/
theorem sharp_refined_height_history_slab (h : History.Data) (hv : h.Valid) (initial : ℚ)
    (N M : ℕ)
    (b : SharpBasis) (w : ℕ → SharpCell) (cert : ℕ → Certificate)
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m)) (reserve X G : ℝ)
    -- kernel rows
    (basis : SharpBasisRows b) (cells : ∀ c, c < M → SharpKernelRows b (w c) (cert c))
    (history : SharpHistoryRows w M reserve X G) (moments : MomentTableRows b.lower b.upper)
    -- alignment
    (parameters : ∀ i, (h.parameters i : ℝ) = b.parameters i) (cell : ℕ → ℕ)
    (inside : ∀ n, n < N → cell n < M ∧ (w (cell n)).start ≤ semanticStart h initial n ∧
      (semanticStart h initial (n + 1) : ℝ) ≤ (w (cell n)).stop)
    (pi : b.piLower ≤ π ∧ π ≤ b.piUpper)
    -- analytic premises
    (step : ∀ n, n < N → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)), StepAt (History.point h hv) (frequency m) b (cf m t) t)
    -- modelling premises
    (slices : ∀ n, n < N → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)),
        SharpSliceSlab (History.point h hv) (shear (cf m t)) (layerScale b (w (cell n))) b.shear)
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
  refine sharp_height_history_slab h hv initial N joined cf τ u U solution
    (g := fun n => 1 + x n + x n ^ 2) (Nn := fun _ _ => 80)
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
    (κ := fun n m => (w (cell n)).rate m) (fun n _ => cert (cell n))
    rows
    (fun n hn m along => sharpProfile_of_rows basis pi moments)
    (fun n hn m along => tailConstant_slab basis pi)
    (fun n hn m along => sharpBox_of_kernel (cells (cell n) (inside n hn).1).cell
      (erfcProfile_of_rows moments))
    (fun n hn m along => (cells (cell n) (inside n hn).1).cell.definite)
    slices
    (fun n hn m along => ((step n hn m along).and (upto n hn)).mono
      fun t ⟨step, ht⟩ => jet_word_of_step basis (cells (cell n) (inside n hn).1).cell pi step ht)
    (fun n hn m along => ((step n hn m along).and (upto n hn)).mono
      fun t ⟨step, ht⟩ => lift_word_of_step basis (cells (cell n) (inside n hn).1).cell pi
        (windWave_along along) step ht)
    (fun n hn m along => ((step n hn m along).and (upto n hn)).mono
      fun t ⟨step, ht⟩ => surface_word_of_step basis pi step ht)
    allowance allowed R entry outward X G exponent history.range history.growth

/-- **The sharp kernel history on finer radius cells, on the slab, at the final radius.** As
`sharp_refined_height_history_slab`, with the monotone radii: on every radius cell `n < N` the
joint height error root is at most `G R N`. -/
theorem sharp_refined_height_history_final_slab (h : History.Data) (hv : h.Valid) (initial : ℚ)
    (N M : ℕ) (b : SharpBasis) (w : ℕ → SharpCell) (cert : ℕ → Certificate)
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m)) (reserve X G : ℝ)
    -- kernel rows
    (basis : SharpBasisRows b) (cells : ∀ c, c < M → SharpKernelRows b (w c) (cert c))
    (history : SharpHistoryRows w M reserve X G) (moments : MomentTableRows b.lower b.upper)
    -- alignment
    (parameters : ∀ i, (h.parameters i : ℝ) = b.parameters i) (cell : ℕ → ℕ)
    (inside : ∀ n, n < N → cell n < M ∧ (w (cell n)).start ≤ semanticStart h initial n ∧
      (semanticStart h initial (n + 1) : ℝ) ≤ (w (cell n)).stop)
    (pi : b.piLower ≤ π ∧ π ≤ b.piUpper)
    -- analytic premises
    (step : ∀ n, n < N → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)), StepAt (History.point h hv) (frequency m) b (cf m t) t)
    -- modelling premises
    (slices : ∀ n, n < N → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)),
        SharpSliceSlab (History.point h hv) (shear (cf m t)) (layerScale b (w (cell n))) b.shear)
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
  have bound := sharp_refined_height_history_slab h hv initial N M b w cert cf τ u U reserve X G
    basis cells history moments parameters cell inside pi step slices solution joined allowance
    allowed R
    entry outward n hn t ht
  exact bound.trans (mul_le_mul_of_nonneg_left
    (drift_radii_monotone h hv N allowance R outward N le_rfl (n + 1) hn) history.growthWord.le)


/-- **The height bound of the radius kernel on the slab.** `sharp_radius_height_bound` with the
moment containment rows among the kernel rows, `StepAt` as the only analytic premise and slab
slices among the modelling premises; the other groups (radius rows and tiling, allowance rows,
crosswind word, quadrature, alignment, layer premise words `LayerAt` and `ReadersBelow`, the
solution and the entry) are those of `sharp_radius_height_bound`. Then on every radius cell
`n < N` the joint height error root is at most `H`. -/
theorem sharp_radius_height_bound_slab (h : History.Data) (hv : h.Valid) (initial : ℚ)
    (N M : ℕ)
    (b : SharpBasis) (w : ℕ → SharpCell) (cert : ℕ → Certificate)
    (cf : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m)) (reserve X G : ℝ)
    {e H : ℝ} {I K D R A B Ba s : ℕ → ℝ} {cell : ℕ → ℕ} (lw : ℕ → Fin 3 → LayerWords)
    (Mo : ℕ → Fin 3 → ReaderMoments) (r : ℕ → Fin 3 → AllowanceRoots) (a : ℕ → Fin 3 → ℝ)
    -- kernel rows
    (basis : SharpBasisRows b) (cells : ∀ c, c < M → SharpKernelRows b (w c) (cert c))
    (history : SharpHistoryRows w M reserve X G) (moments : MomentTableRows b.lower b.upper)
    (radius : DriftRadiusRows N e I K D R A B Ba G H)
    (tiling : RadiusTiling N M (fun c => (w c).start) (fun c => (w c).stop) D s cell)
    (allowances : ∀ n, n < N → ∀ m, m ≠ 1 → AllowanceRows (point (h.cell n) (h.cell_valid hv n))
      (frequency m) (D n) (lw n m) (Mo n m) (r n m) (a n m))
    (crosswind : ∀ n, n < N → 0 ≤ a n 1)
    (quadrature : ∀ n, n < N → 0 ≤ Ba n ∧ ∑ m, a n m ^ 2 ≤ 2 * Ba n ^ 2)
    -- alignment
    (parameters : ∀ i, (h.parameters i : ℝ) = b.parameters i) (origin : (initial : ℝ) = 0)
    (charges : ∀ n, n < N → ((h.cell n).I : ℝ) = I n ∧ ((h.cell n).K : ℝ) = K n ∧
      (h.duration n : ℝ) = D n)
    (joined : ∀ n, n < N → h.states n 2 = h.states (n + 1) 0)
    (pi : b.piLower ≤ π ∧ π ≤ b.piUpper)
    -- analytic premises
    (step : ∀ n, n < N → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)), StepAt (History.point h hv) (frequency m) b (cf m t) t)
    -- layer premise words
    (layer : ∀ n, n < N → ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)),
        LayerAt (point (h.cell n) (h.cell_valid hv n)) (frequency m) (cf m t) (lw n m))
    (below : ∀ n, n < N → ∀ m, m ≠ 1 → ReadersBelow (point (h.cell n) (h.cell_valid hv n))
      (frequency m) (semanticStart h initial n) (semanticStart h initial (n + 1)) (lw n m).level
      (form (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n)) (Mo n m))
    -- modelling premises
    (slices : ∀ n, n < N → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)),
        SharpSliceSlab (History.point h hv) (shear (cf m t)) (layerScale b (w (cell n))) b.shear)
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (start : errorRoot h hv initial U 0 (initial : ℝ) ≤ e) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤ H := by
  have succ (n : ℕ) := semanticStart_real_succ h initial n
  have inside := tiling.history_inside h hv initial history.first history.contact origin
    fun n hn => (charges n hn).2.2
  have allowed (n : ℕ) (hn : n < N) (m : Fin 3) :
      driftAllowance (h.cell n) (h.cell_valid hv n) m (semanticStart h initial n) (cf m) ≤
        a n m :=
    allowed_of_rows (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) cf (lw n) (Mo n)
      (r n) (a n)
      (by intro m along; have e := layer n hn m along; rw [succ] at e; exact e)
      (by intro m along; have e := below n hn m along; rw [succ] at e; exact e)
      (by
        intro m along
        have e := allowances n hn m along
        rw [← (charges n hn).2.2] at e
        exact e)
      (crosswind n hn) m
  intro n hn t ht
  exact (sharp_refined_height_history_final_slab h hv initial N M b w cert cf τ u U reserve X G
    basis cells history moments parameters cell inside pi step slices solution joined a allowed R
    (radius.entry_of h hv initial U start)
    (radius.outward h a charges fun n hn =>
      quadrature_of_row (quadrature n hn).1 (quadrature n hn).2) n hn t ht).trans
    radius.readout


/-- **The height bound of a sharp drift history with checked allowances, on the slab.**
`sharp_checked_height_bound` with the premise group `premise.profile` and the slices removed.
Hypotheses by group.

Kernel rows: the basis rows, the rows of every certificate cell `c < M`, the history rows, the
moment containment rows (`MomentTableRows b.lower b.upper`), the radius rows and their time
rows, per radius cell and along-wind mode the allowance kernel rows at the physical layer words
of its certificate cell, the per-cell joint row.

Alignment of the contact: the lane parameters, `initial = 0`, the charge and duration words of
each radius cell, exact joins, the pi words.

Analytic premise: `StepAt` of every along-wind mode at almost every time of each radius cell
(jet, lift and surface words of the step coefficients).

Physical layer premise: as `sharp_checked_height_bound` (`PhysicalLayerAt` of physical
coefficients whose model coefficients are `cf m t`).

Modelling premises: at almost every time `t` of each radius cell the shear of each along-wind
mode is the slab profile `slabShear` at the model depth, layer scale `k0 √(ν t)` and the shear
word; the actual solution on each radius cell; the entry `errorRoot ≤ e`.

Then on every radius cell `n < N` the joint height error root is at most `H`. -/
theorem sharp_checked_height_bound_slab (h : History.Data) (hv : h.Valid) (initial : ℚ)
    (N M : ℕ)
    (b : SharpBasis) (w : ℕ → SharpCell) (cert : ℕ → Certificate)
    (cf physical : Fin 3 → ℝ → DriftCoefficients)
    (τ : (m : Fin 3) → ℝ → StrongDual ℝ (V (History.point h hv) (frequency m)))
    (u : (m : Fin 3) → ℝ → W (History.point h hv) (frequency m))
    (U : (m : Fin 3) → ℝ → X (History.point h hv) (frequency m)) (reserve X G : ℝ)
    {e H : ℝ} {I K D R A B Ba s : ℕ → ℝ} {cell : ℕ → ℕ} (pw : ℕ → Fin 3 → LayerWords)
    (node : ℕ → Fin 3 → Fin 10) (r : ℕ → Fin 3 → AllowanceRoots) (a : ℕ → Fin 3 → ℝ)
    -- kernel rows
    (basis : SharpBasisRows b) (cells : ∀ c, c < M → SharpKernelRows b (w c) (cert c))
    (history : SharpHistoryRows w M reserve X G) (moments : MomentTableRows b.lower b.upper)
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
    (step : ∀ n, n < N → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)), StepAt (History.point h hv) (frequency m) b (cf m t) t)
    -- physical layer premise
    (layer : ∀ n, n < N → ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)),
        cf m t = modelCoefficients (h.parameters 5) (physical m t) ∧
          PhysicalLayerAt (originalPoint (h.cell n) (h.cell_valid hv n)) (h.parameters 5)
            (frequency m) (physical m t) (pw (cell n) m))
    -- modelling premises
    (laminar : ∀ n, n < N → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)), (shear (cf m t) : ℝ → ℝ) =ᵐ[unitMeasure]
        slabShear (History.point h hv).1.depth (b.base * Real.sqrt (b.kinematic * t)) b.shear)
    (solution : ∀ n, n < N → DriftSolutionOn h hv initial cf τ u U n)
    (start : errorRoot h hv initial U 0 (initial : ℝ) ≤ e) :
    ∀ n, n < N → ∀ t ∈ Icc (semanticStart h initial n : ℝ) (semanticStart h initial (n + 1)),
      heightErrorRoot (h.cell n) (h.cell_valid hv n) (semanticStart h initial n) U t ≤ H := by
  have hk0 : (0 : ℝ) < h.parameters 5 := by exact_mod_cast hv.1 5
  refine sharp_radius_height_bound_slab h hv initial N M b w cert cf τ u U reserve X G
    (fun n m => modelWords (h.parameters 5) (pw (cell n) m))
    (fun n m => readerMoments (h.cell n) m (node (cell n) m)) r
    (fun n m => if m = 1 then 0 else a n m) basis cells history moments radius tiling ?_ ?_ ?_
    parameters origin charges joined pi step ?_ ?_ ?_ solution start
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

  · intro n hn m along
    have inside := tiling.history_inside h hv initial history.first history.contact origin
      fun n hn => (charges n hn).2.2
    have start0 : (0 : ℝ) ≤ semanticStart h initial n := by
      have mono := (semanticStart_strictMono h hv initial).monotone (Nat.zero_le n)
      have cast : ((semanticStart h initial 0 : ℚ) : ℝ) ≤ semanticStart h initial n := by
        exact_mod_cast mono
      rw [semanticStart_zero, origin] at cast
      exact cast
    have nonzero : ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
        (semanticStart h initial (n + 1)), t ≠ 0 :=
      ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [laminar n hn m along, ae_restrict_mem measurableSet_Icc, nonzero] with
      t slab ht t0
    exact slabSlice_of_laminar basis (lt_of_le_of_ne (start0.trans ht.1) (Ne.symm t0))
      (ht.2.trans (inside n hn).2.2) slab

end

end Navier.FreeSurface.PiecewiseCharge.DriftSlabHeight

/-! Axiom pins. -/

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftSlabHeight.slabSlice_of_laminar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftSlabHeight.slabSlice_of_laminar

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftSlabHeight.stepProfilePremise_of_rows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftSlabHeight.stepProfilePremise_of_rows

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftSlabHeight.sharp_cells_slab' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftSlabHeight.sharp_cells_slab

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftSlabHeight.sharp_height_history_slab' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftSlabHeight.sharp_height_history_slab

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftSlabHeight.sharp_refined_height_history_slab' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftSlabHeight.sharp_refined_height_history_slab

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftSlabHeight.sharp_refined_height_history_final_slab' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftSlabHeight.sharp_refined_height_history_final_slab

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftSlabHeight.sharp_radius_height_bound_slab' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftSlabHeight.sharp_radius_height_bound_slab

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftSlabHeight.sharp_checked_height_bound_slab' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftSlabHeight.sharp_checked_height_bound_slab
