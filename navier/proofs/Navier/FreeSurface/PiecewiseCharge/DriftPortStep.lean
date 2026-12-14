import Navier.FreeSurface.PiecewiseCharge.DriftPortFamily
import Navier.FreeSurface.PiecewiseCharge.DriftStepHeight

/-! The analytic premises of the step discharged on the certificate cells, and the port families
on the step profile.

The modelling premise of `DriftStepHeight`: at almost every time `t` of each certificate cell the
model coefficients of each along-wind mode are `modelCoefficients k0` of the step profile
`profileCoefficients p k0 k S t` of the no-slip slab at the physical point `p` of the history,
`k0` its scale and `S` the shear word (`profile`). The times of a cell starting at `t0 ≥ 0` are
positive almost everywhere (`cell_times`); with the window and root rows of `LayerCellRows`
they are `StepTime`s (`stepTime_of_layer`: `stepTime_of_cell` reads no more of `SharpCellRows`).
A premise read on the radius cells, the same on every cell (`profile`, `laminar`, `StepAt`), is
one on the certificate cells: the radius cells of a tiling fill `[0, t1 (M - 1)]`
(`RadiusTiling.ae_cells`, `RadiusTiling.history_ae_cells`). Then, as statements of their own:

* `StepAt` (`stepAt_of_profile`, from `stepAt_step`);
* the laminar slab shear (`laminar_of_profile`, from `shear_slab` and `slabShear_scaled`), and
  from it the slab slices at the cell's layer scale (`slabSlices_of_laminar`, from
  `slabSlice_of_laminar`);
* the physical layer premise of the allowance kernel on every radius cell inside, at the words of
  its certificate cell (`physicalLayer_of_profile`, from `physicalLayerAt_step_layer`, which is
  `physicalLayerAt_step_full` on `LayerCellRows`);
* the surface word on every radius cell inside, under the speed row `k0² s² ≤ speed²`
  (`surfaceWord_of_step`, `speedWord_le_of_row`).

The shape is `erfcProfile_of_rows` of the moment containment rows. The step families are the
slab families of `DriftPortFamily` at these premises: only kernel rows, alignment and `profile`
remain (`portFamily_of_kinetic_step`, `portFamily_of_matrix_step`, `portFamily_of_atlas_step`). -/

namespace Navier.FreeSurface.PiecewiseCharge.DriftPortStep

open Set Filter MeasureTheory Finset Real
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfacePrimitive
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceCellCertificate
open Navier.Semantics.DriftKernel Navier.Semantics.DriftLoad Navier.Semantics.DriftPort
open Navier.Semantics.DriftRows
open Navier.Semantics.DriftSharp Navier.Semantics.DriftSharpPort
open Navier.Semantics.DriftSharpMeaning Navier.Semantics.DriftAllowanceBound
open Navier.Semantics.DefiniteCertificate
open Navier.Semantics.ErfcShape Navier.Semantics.DriftSlab Navier.Semantics.DriftStepProfile
open Navier.Semantics.FreeSurfaceHilbertTimeRegularization (timeMeasure)
open TensorCell PhysicalModeAdapter ModalCandidate EnergyHistory
open DriftEnvelope DriftHistory DriftSharpKernel DriftRefinedHistory DriftRefinement
open DriftAllowanceRows DriftCheckedHeight DriftSlabHeight DriftStepLayer DriftStepMajorants
open DriftStepHeight DriftSharpKineticKernel DriftAtlasHistory DriftPortFamily
open History (semanticStart semanticStart_real_succ)

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-! ### Times of a certificate cell -/

/-- The times of a cell `[t0, t1]` with `0 ≤ t0` are positive and at most `t1` almost
everywhere. -/
theorem cell_times {t0 t1 : ℝ} (start : 0 ≤ t0) : ∀ᵐ t ∂timeMeasure t0 t1, 0 < t ∧ t ≤ t1 := by
  have nonzero : ∀ᵐ t ∂timeMeasure t0 t1, t ≠ 0 := ae_restrict_of_ae (by rw [ae_iff]; simp)
  filter_upwards [ae_restrict_mem measurableSet_Icc, nonzero] with t ht t0'
  exact ⟨lt_of_le_of_ne (start.trans ht.1) (Ne.symm t0'), ht.2⟩

/-- **`StepTime` from the layer rows.** The physical point of a history at a time `0 < t ≤ t1`
of a cell with the layer rows of `LayerCellRows` (window, root and root word). -/
theorem stepTime_of_layer {h : History.Data} (hv : h.Valid) {b : SharpBasis} {w : SharpCell}
    {t : ℝ} (parameters : ∀ i, (h.parameters i : ℝ) = b.parameters i)
    (cell : LayerCellRows b w) (positive : 0 < t) (before : t ≤ w.stop) :
    StepTime b w (originalPoint (h.cell 0) (h.cell_valid hv 0)) t where
  depth := parameters 0
  kinematic := by
    change ((h.parameters 2 : ℚ) : ℝ) / (h.parameters 1 : ℝ) = b.parameters 2 * (b.parameters 1)⁻¹
    rw [parameters 2, parameters 1, div_eq_mul_inv]
  positive := positive
  before := before
  window := cell.window
  root := cell.root
  rootWord := cell.rootWord

/-! ### Premises on the radius cells -/

/-- **The radius cells cover the certificate cells.** The radius cells of a tiling fill
`[s 0, s N]`, and every certificate cell lies in it: `s N - s 0 = ∑_n D n = ∑_c (t1 c - t0 c)`
(`RadiusTiling.exponent_eq` at weight one) `= t1 (M - 1) - t0 0` by the contact rows. So a premise
at almost every time of every radius cell, the same on every cell, holds at almost every time of
every certificate cell. -/
theorem _root_.Navier.FreeSurface.PiecewiseCharge.DriftRefinedHistory.RadiusTiling.ae_cells
    {N M : ℕ} {t0 t1 D s : ℕ → ℝ} {cell : ℕ → ℕ} (tiling : RadiusTiling N M t0 t1 D s cell)
    (base : t0 0 = 0) (contact : ∀ c, c + 1 < M → t0 (c + 1) = t1 c)
    (ordered : ∀ c, c < M → t0 c ≤ t1 c) (positive : ∀ n, n < N → 0 ≤ D n) {P : ℝ → Prop}
    (premise : ∀ n, n < N → ∀ᵐ t ∂timeMeasure (s n) (s (n + 1)), P t) :
    ∀ c, c < M → ∀ᵐ t ∂timeMeasure (t0 c) (t1 c), P t := by
  have mono : ∀ n, n ≤ N → s 0 ≤ s n := by
    intro n
    induction n with
    | zero => intro _; exact le_rfl
    | succ n ih =>
      intro hn
      rw [tiling.time n (by omega)]
      linarith [ih (by omega), positive n (by omega)]
  have fill : ∀ n, n ≤ N → ∀ᵐ t ∂timeMeasure (s 0) (s n), P t := by
    intro n
    induction n with
    | zero =>
      intro _
      have null : timeMeasure (s 0) (s 0) = 0 := by
        rw [timeMeasure, Set.Icc_self, Measure.restrict_eq_zero]
        exact Real.volume_singleton
      rw [null]
      exact ae_zero.symm ▸ Filter.eventually_bot
    | succ n ih =>
      intro hn
      have step : s n ≤ s (n + 1) := by
        rw [tiling.time n (by omega)]
        linarith [positive n (by omega)]
      have union := Icc_union_Icc_eq_Icc (mono n (by omega)) step
      rw [timeMeasure, ← union, ae_restrict_union_iff]
      exact ⟨ih (by omega), premise n (by omega)⟩
  have total : ∑ n ∈ Finset.range N, D n = s N - s 0 := by
    have prefixSum : ∀ n, n ≤ N → ∑ j ∈ Finset.range n, D j = s n - s 0 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [sum_range_succ, ih (by omega), tiling.time n (by omega)]
        ring
    exact prefixSum N le_rfl
  have weight := tiling.exponent_eq base contact (fun _ => 1)
  simp only [one_mul] at weight
  have telescope : ∀ k, 0 < k → k ≤ M →
      ∑ c ∈ Finset.range k, (t1 c - t0 c) = t1 (k - 1) - t0 0 := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hk
      rcases Nat.eq_zero_or_pos k with zero | positive
      · subst zero
        simp
      · have join := contact (k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega] at join
        rw [sum_range_succ, ih positive (by omega), join, show k + 1 - 1 = k by omega]
        ring
  have t1mono : ∀ c, c < M → t1 c ≤ t1 (M - 1) := by
    have step : ∀ j c, c + j < M → t1 c ≤ t1 (c + j) := by
      intro j
      induction j with
      | zero => intro c _; exact le_rfl
      | succ j ih =>
        intro c hc
        have := ih c (by omega)
        have next := contact (c + j) (by omega)
        have order := ordered (c + j + 1) (by omega)
        rw [show c + (j + 1) = c + j + 1 by omega]
        linarith
    intro c hc
    have := step (M - 1 - c) c (by omega)
    rwa [show c + (M - 1 - c) = M - 1 by omega] at this
  have t0low : ∀ c, c < M → t0 0 ≤ t0 c := by
    intro c
    induction c with
    | zero => intro _; exact le_rfl
    | succ c ih =>
      intro hc
      rw [contact c hc]
      linarith [ih (by omega), ordered c (by omega)]
  intro c hc
  have top : t1 c ≤ s N := by
    have := telescope M (by omega) le_rfl
    linarith [t1mono c hc, base, tiling.start, total, weight]
  have bottom : s 0 ≤ t0 c := by
    rw [tiling.start]
    linarith [t0low c hc, base]
  exact ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc bottom top) (fill N le_rfl)

/-- **Premises on the radius cells of a history.** `RadiusTiling.ae_cells` at the starts of the
history: with `initial = 0` and the duration words those of the history, a premise at almost
every time of every radius cell holds at almost every time of every certificate cell. -/
theorem _root_.Navier.FreeSurface.PiecewiseCharge.DriftRefinedHistory.RadiusTiling.history_ae_cells
    {N M : ℕ} {t0 t1 D s : ℕ → ℝ} {cell : ℕ → ℕ} (tiling : RadiusTiling N M t0 t1 D s cell)
    (h : History.Data) (hv : h.Valid) (initial : ℚ) (base : t0 0 = 0)
    (contact : ∀ c, c + 1 < M → t0 (c + 1) = t1 c) (ordered : ∀ c, c < M → t0 c ≤ t1 c)
    (origin : (initial : ℝ) = 0) (durations : ∀ n, n < N → (h.duration n : ℝ) = D n)
    {P : ℝ → Prop}
    (premise : ∀ n, n < N → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)), P t) :
    ∀ c, c < M → ∀ᵐ t ∂timeMeasure (t0 c) (t1 c), P t := by
  have starts := tiling.semanticStart_eq h initial (origin.trans tiling.start.symm) durations
  have positive (n : ℕ) (hn : n < N) : 0 ≤ D n := by
    rw [← durations n hn]
    exact_mod_cast (hv.2 n).le
  refine tiling.ae_cells base contact ordered positive fun n hn => ?_
  have e := premise n hn
  rwa [starts n hn.le, starts (n + 1) hn] at e

/-! ### The analytic premises from the step profile -/

section Premises

variable (h : History.Data) (hv : h.Valid) {M : ℕ} {b : SharpBasis} {w : ℕ → SharpCell}
variable {cf : Fin 3 → ℝ → DriftCoefficients}

/-- **`StepAt` from the step profile.** The basis rows, the lane parameters and the layer rows of
every certificate cell turn the modelling premise `profile` into `StepAt` of every along-wind
mode at almost every time of every certificate cell. -/
theorem stepAt_of_profile (basis : SharpBasisRows b)
    (parameters : ∀ i, (h.parameters i : ℝ) = b.parameters i)
    (layer : ∀ c, c < M → LayerCellRows b (w c))
    (profile : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (w c).start (w c).stop,
      cf m t = modelCoefficients (h.parameters 5)
        (profileCoefficients (originalPoint (h.cell 0) (h.cell_valid hv 0)) (h.parameters 5)
          (frequency m) b.shear t)) :
    ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (w c).start (w c).stop,
      StepAt (History.point h hv) (frequency m) b (cf m t) t := by
  intro c hc m along
  have hk : ((h.parameters 5 : ℚ) : ℝ) = b.base := parameters 5
  have hk0 : (0 : ℝ) < h.parameters 5 := by exact_mod_cast hv.1 5
  filter_upwards [profile c hc m along, cell_times (t1 := (w c).stop) (layer c hc).startWord]
    with t eq ht
  rw [eq]
  exact stepAt_step_at basis hk hk0 (stepTime_of_layer hv parameters (layer c hc) ht.1 ht.2)
    (by rw [DriftSharpKernel.windWave_along along]; norm_num)

/-- **The laminar slab shear from the step profile.** At almost every time `t` of every
certificate cell the shear of every along-wind mode is the slab profile `slabShear` at the model
depth, layer scale `k0 √(ν t)` and the shear word: the modelling premise `laminar` of
`sharp_checked_height_bound_slab`. -/
theorem laminar_of_profile (parameters : ∀ i, (h.parameters i : ℝ) = b.parameters i)
    (layer : ∀ c, c < M → LayerCellRows b (w c))
    (profile : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (w c).start (w c).stop,
      cf m t = modelCoefficients (h.parameters 5)
        (profileCoefficients (originalPoint (h.cell 0) (h.cell_valid hv 0)) (h.parameters 5)
          (frequency m) b.shear t)) :
    ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (w c).start (w c).stop,
      (shear (cf m t) : ℝ → ℝ) =ᵐ[unitMeasure]
        slabShear (History.point h hv).1.depth (b.base * Real.sqrt (b.kinematic * t)) b.shear := by
  intro c hc m along
  have hk : ((h.parameters 5 : ℚ) : ℝ) = b.base := parameters 5
  have hk0 : (0 : ℝ) < h.parameters 5 := by exact_mod_cast hv.1 5
  set p0 := originalPoint (h.cell 0) (h.cell_valid hv 0)
  filter_upwards [profile c hc m along, cell_times (t1 := (w c).stop) (layer c hc).startWord]
    with t eq ht
  rw [eq]
  have time := stepTime_of_layer hv parameters (layer c hc) ht.1 ht.2
  have slab := shear_slab p0 (h.parameters 5) (frequency m) b.shear t
  change (shear (profileCoefficients p0 (h.parameters 5) (frequency m) b.shear t) : ℝ → ℝ)
    =ᵐ[unitMeasure] _
  filter_upwards [slab] with s hs
  rw [hs]
  have scale : b.base * Real.sqrt (b.kinematic * t) = (h.parameters 5 : ℝ) * stepScale p0 t := by
    rw [hk]
    unfold stepScale
    rw [time.kinematic]
  change _ = slabShear ((h.parameters 5 : ℝ) * p0.1.depth) (b.base * Real.sqrt (b.kinematic * t))
    b.shear s
  rw [scale, slabShear_scaled hk0.ne']

/-- **The slab slices from the laminar shear.** With the basis rows and the layer rows of every
certificate cell, the laminar premise gives the slab slice of every along-wind mode at the
layer scale `k0 √(ν t1)` of its cell (`slabSlice_of_laminar`). -/
theorem slabSlices_of_laminar (basis : SharpBasisRows b)
    (layer : ∀ c, c < M → LayerCellRows b (w c))
    (laminar : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (w c).start (w c).stop,
      (shear (cf m t) : ℝ → ℝ) =ᵐ[unitMeasure]
        slabShear (History.point h hv).1.depth (b.base * Real.sqrt (b.kinematic * t)) b.shear) :
    ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (w c).start (w c).stop,
      SharpSliceSlab (History.point h hv) (shear (cf m t)) (layerScale b (w c)) b.shear := by
  intro c hc m along
  filter_upwards [laminar c hc m along, cell_times (t1 := (w c).stop) (layer c hc).startWord]
    with t slab ht
  exact slabSlice_of_laminar basis ht.1 ht.2 slab

end Premises

/-! ### The physical layer premise -/

open DriftEnvelope in
/-- **The physical layer premise of the step on the layer rows.** `physicalLayerAt_step_full`,
which reads of `SharpCellRows` only the layer rows: with the basis rows, separated pi words, the
layer rows, the closed-form rows of the layer words, at a time `0 < t ≤ t1` of the cell, for an
along-wind mode, `PhysicalLayerAt` of the step profile at the words. -/
theorem physicalLayerAt_step_layer {b : SharpBasis} {w : SharpCell} {p : Point} {t : ℝ}
    {k : Frequency} {r : LayerRoots} {pw : LayerWords} (basis : SharpBasisRows b)
    (sep : PiSeparated b) (cell : LayerCellRows b w) (time : StepTime b w p t)
    (rows : LayerClosedRows b w k r pw) (wind : windWave k = 1) :
    PhysicalLayerAt p b.base k (profileCoefficients p b.base k b.shear t) pw := by
  have hk0 : 0 < b.base := basis.parameters 5
  have step := stepAt_step basis hk0 time (k := k) (by rw [wind]; norm_num)
  have jet := jet_word_of_layer basis cell sep.pi step time.before
  rw [jetKernel_model hk0] at jet
  have liftw := lift_word_of_layer basis cell sep.pi wind step time.before
  change liftNorm (PhysicalModeAdapter.scaledPoint p b.base hk0) k
    ((lift (profileCoefficients p b.base k b.shear t)).1,
      (b.base • (lift (profileCoefficients p b.base k b.shear t)).2.1,
        b.base • (lift (profileCoefficients p b.base k b.shear t)).2.2)) ≤ _ at liftw
  rw [liftNorm_scaled] at liftw
  refine physicalLayerAt_step basis sep time rows ⟨carryBound_step basis time rows jet,
    crossBound_step basis sep time rows jet, liftw.trans ?_⟩
  have h0 : 0 < b.depth := basis.parameters 0
  have rh := Real.sqrt_pos.2 h0
  have inv : (Real.sqrt b.depth)⁻¹ ≤ r.inverse := by
    rw [inv_le_iff_one_le_mul₀ rh]
    have sq : (1 : ℝ) ^ 2 ≤ (Real.sqrt b.depth * r.inverse) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h0.le, one_pow]
      linarith [rows.inverseRow.2]
    have := (pow_le_pow_iff_left₀ zero_le_one (mul_nonneg rh.le rows.inverseRow.1)
      two_ne_zero).1 sq
    linarith
  have Cp0 : 0 ≤ liftMajorant b w k := by
    have := (Real.sqrt_nonneg _).trans liftw
    unfold liftNative at this
    rcases div_nonneg_iff.1 this with h | h
    · exact h.1
    · linarith [h.2, rh]
  calc liftNative b w k = liftMajorant b w k * (Real.sqrt b.depth)⁻¹ := by
        rw [liftNative, div_eq_mul_inv]
    _ ≤ liftMajorant b w k * r.inverse := mul_le_mul_of_nonneg_left inv Cp0
    _ ≤ pw.lift := rows.liftRow

/-- **The physical layer premise of the step on the radius cells.** With the basis rows,
separated pi words, the lane parameters, the layer rows and the closed-form rows of the layer
words `pw c m` of every certificate cell, and radius cell `n` inside certificate cell `cell n`,
the modelling premise `profile` gives, at almost every time of every radius cell, the model
coefficients as `modelCoefficients k0` of the step profile and its `PhysicalLayerAt` at the
words of the certificate cell: the physical layer premise of `sharp_checked_height_bound`. -/
theorem physicalLayer_of_profile (h : History.Data) (hv : h.Valid) (initial : ℚ) {N M : ℕ}
    {b : SharpBasis} {w : ℕ → SharpCell} {cf : Fin 3 → ℝ → DriftCoefficients} {cell : ℕ → ℕ}
    {pw : ℕ → Fin 3 → LayerWords} {roots : ℕ → Fin 3 → LayerRoots}
    (basis : SharpBasisRows b) (separated : PiSeparated b)
    (parameters : ∀ i, (h.parameters i : ℝ) = b.parameters i)
    (layer : ∀ c, c < M → LayerCellRows b (w c))
    (closed : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 →
      LayerClosedRows b (w c) (frequency m) (roots c m) (pw c m))
    (inside : ∀ n, n < N → cell n < M ∧ (w (cell n)).start ≤ semanticStart h initial n ∧
      (semanticStart h initial (n + 1) : ℝ) ≤ (w (cell n)).stop)
    (profile : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (w c).start (w c).stop,
      cf m t = modelCoefficients (h.parameters 5)
        (profileCoefficients (originalPoint (h.cell 0) (h.cell_valid hv 0)) (h.parameters 5)
          (frequency m) b.shear t)) :
    ∀ n, n < N → ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)),
        cf m t = modelCoefficients (h.parameters 5)
          (profileCoefficients (originalPoint (h.cell 0) (h.cell_valid hv 0)) (h.parameters 5)
            (frequency m) b.shear t) ∧
          PhysicalLayerAt (originalPoint (h.cell n) (h.cell_valid hv n)) (h.parameters 5)
            (frequency m)
            (profileCoefficients (originalPoint (h.cell 0) (h.cell_valid hv 0)) (h.parameters 5)
              (frequency m) b.shear t) (pw (cell n) m) := by
  intro n hn m along
  have hk : ((h.parameters 5 : ℚ) : ℝ) = b.base := parameters 5
  have hc := (inside n hn).1
  have restricted := ae_restrict_cell (inside n hn).2.1 (inside n hn).2.2
    ((profile (cell n) hc m along).and
      (cell_times (t1 := (w (cell n)).stop) (layer (cell n) hc).startWord))
  filter_upwards [restricted] with t ⟨eq, ht⟩
  refine ⟨eq, ?_⟩
  have time := stepTime_of_layer hv parameters (layer (cell n) hc) ht.1 ht.2
  have full := physicalLayerAt_step_layer basis separated (layer (cell n) hc) time
    (closed (cell n) hc m along) (DriftSharpKernel.windWave_along along)
  rw [← hk] at full
  exact full

/-! ### The surface word -/

/-- **The surface word from its row.** `speedWord b w = k0 2 S ψ √(ν t1)` is at most a word
`speed ≥ 0` with `k0² s² ≤ speed²`, `s² = 4 S² ψ² ν t1` (`speedSquare`). -/
theorem speedWord_le_of_row {b : SharpBasis} {w : SharpCell} {speed : ℝ}
    (basis : SharpBasisRows b) (cell : LayerCellRows b w)
    (row : 0 ≤ speed ∧ b.base ^ 2 * speedSquare b w ≤ speed ^ 2) : speedWord b w ≤ speed := by
  have ν : 0 < b.kinematic := mul_pos (basis.parameters 2) (inv_pos.2 (basis.parameters 1))
  have layer : 0 ≤ b.kinematic * w.stop := (mul_pos ν cell.stopWord).le
  have k0 := basis.parameters 5
  have S := basis.shearWord
  have ψ := basis.psiWord
  have word : 0 ≤ speedWord b w := by
    unfold speedWord SharpBasis.base at *
    positivity
  have square : speedWord b w ^ 2 = b.base ^ 2 * speedSquare b w := by
    unfold speedWord speedSquare
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt layer]
    ring
  exact (sq_le_sq₀ word row.1).mp (square.trans_le row.2)

/-- **The surface word on the radius cells.** With the basis rows, the pi words, the layer rows
of every certificate cell, `StepAt` on the certificate cells and radius cell `n` inside
certificate cell `cell n`, the speed rows `speed n m ≥ 0`, `k0² s² ≤ speed n m ²` at the words of
the certificate cell bound the model surface speed at almost every time of every radius cell. -/
theorem surfaceWord_of_step (h : History.Data) (hv : h.Valid) (initial : ℚ) {N M : ℕ}
    {b : SharpBasis} {w : ℕ → SharpCell} {cf : Fin 3 → ℝ → DriftCoefficients} {cell : ℕ → ℕ}
    {speed : ℕ → Fin 3 → ℝ} (basis : SharpBasisRows b) (pi : b.piLower ≤ π ∧ π ≤ b.piUpper)
    (layer : ∀ c, c < M → LayerCellRows b (w c))
    (inside : ∀ n, n < N → cell n < M ∧ (w (cell n)).start ≤ semanticStart h initial n ∧
      (semanticStart h initial (n + 1) : ℝ) ≤ (w (cell n)).stop)
    (step : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (w c).start (w c).stop,
      StepAt (History.point h hv) (frequency m) b (cf m t) t)
    (speedRow : ∀ n, n < N → ∀ m, m ≠ 1 →
      0 ≤ speed n m ∧ b.base ^ 2 * speedSquare b (w (cell n)) ≤ speed n m ^ 2) :
    ∀ n, n < N → ∀ m, m ≠ 1 → ∀ᵐ t ∂timeMeasure (semanticStart h initial n)
      (semanticStart h initial (n + 1)), |surface (cf m t)| ≤ speed n m := by
  intro n hn m along
  have hc := (inside n hn).1
  have upto : ∀ᵐ t ∂timeMeasure (w (cell n)).start (w (cell n)).stop, t ≤ (w (cell n)).stop :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => ht.2
  have restricted := ae_restrict_cell (inside n hn).2.1 (inside n hn).2.2
    ((step (cell n) hc m along).and upto)
  filter_upwards [restricted] with t ⟨s, ht⟩
  exact (surface_word_of_step basis pi s ht).trans
    (speedWord_le_of_row basis (layer (cell n) hc) (speedRow n hn m along))

/-! ### The families on the step profile -/

/-- **The family of the kinetic matrix route on the step profile.** Hypotheses by group. Kernel
rows: the basis rows, the kinetic rows of every certificate cell, the history rows, the moment
containment rows. Alignment: the lane parameters, the pi words. Modelling premises: `profile` on
the certificate cells. No analytic premise remains. -/
theorem portFamily_of_kinetic_step (h : History.Data) (hv : h.Valid) (M : ℕ) (b : SharpBasis)
    (w : ℕ → SharpCell) (cert : ℕ → Certificate) (cf : Fin 3 → ℝ → DriftCoefficients)
    (reserve X G : ℝ)
    -- kernel rows
    (basis : SharpBasisRows b) (cells : ∀ c, c < M → SharpKernelRowsKinetic b (w c) (cert c))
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
  have layer (c : ℕ) (hc : c < M) := (cells c hc).cell.layer
  portFamily_of_kinetic_slab h hv M b w cert cf reserve X G basis cells history moments
    parameters pi (stepAt_of_profile h hv basis parameters layer profile)
    (slabSlices_of_laminar h hv basis layer (laminar_of_profile h hv parameters layer profile))

/-- **The family of the landed matrix route on the step profile.** `portFamily_of_kinetic_step`
on the curvature rows. -/
theorem portFamily_of_matrix_step (h : History.Data) (hv : h.Valid) (M : ℕ) (b : SharpBasis)
    (w : ℕ → SharpCell) (cert : ℕ → Certificate) (cf : Fin 3 → ℝ → DriftCoefficients)
    (reserve X G : ℝ)
    -- kernel rows
    (basis : SharpBasisRows b) (cells : ∀ c, c < M → SharpKernelRows b (w c) (cert c))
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
  portFamily_of_kinetic_step h hv M b w cert cf reserve X G basis
    (fun c hc => (cells c hc).kinetic basis) history moments parameters pi profile

/-- **The family of the atlas route on the step profile.** Hypotheses by group. Atlas rows,
checked once: the basis rows and `AtlasRows`. Kernel rows: `AtlasKernelRows` per certificate
cell, the history rows, the moment containment rows. Alignment: the lane parameters, the pi
words. Modelling premises: `profile` on the certificate cells. No analytic premise remains. -/
theorem portFamily_of_atlas_step (h : History.Data) (hv : h.Valid) (M J : ℕ) (b : SharpBasis)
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
    -- modelling premises
    (profile : ∀ c, c < M → ∀ m : Fin 3, m ≠ 1 → ∀ᵐ t ∂timeMeasure (w c).start (w c).stop,
      cf m t = modelCoefficients (h.parameters 5)
        (profileCoefficients (originalPoint (h.cell 0) (h.cell_valid hv 0)) (h.parameters 5)
          (frequency m) b.shear t)) :
    PortFamily (History.point h hv) cf M (fun c => (w c).start) (fun c => (w c).stop)
      (fun _ _ => b.budget * (1 + b.young) + b.surface) (fun c m => (w c).rate m) X G :=
  have layer (c : ℕ) (hc : c < M) := (cells c hc).cell.layer
  portFamily_of_atlas_slab h hv M J b atlas nodeCert w index cf reserve X G basis table cells
    history moments parameters pi (stepAt_of_profile h hv basis parameters layer profile)
    (slabSlices_of_laminar h hv basis layer (laminar_of_profile h hv parameters layer profile))

end

end Navier.FreeSurface.PiecewiseCharge.DriftPortStep

/-! Axiom pins. -/

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftPortStep.cell_times' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftPortStep.cell_times

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftPortStep.stepTime_of_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftPortStep.stepTime_of_layer

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftRefinedHistory.RadiusTiling.ae_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftRefinedHistory.RadiusTiling.ae_cells

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftRefinedHistory.RadiusTiling.history_ae_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftRefinedHistory.RadiusTiling.history_ae_cells

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftPortStep.stepAt_of_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftPortStep.stepAt_of_profile

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftPortStep.laminar_of_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftPortStep.laminar_of_profile

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftPortStep.slabSlices_of_laminar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftPortStep.slabSlices_of_laminar

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftPortStep.physicalLayerAt_step_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftPortStep.physicalLayerAt_step_layer

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftPortStep.physicalLayer_of_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftPortStep.physicalLayer_of_profile

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftPortStep.speedWord_le_of_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftPortStep.speedWord_le_of_row

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftPortStep.surfaceWord_of_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftPortStep.surfaceWord_of_step

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftPortStep.portFamily_of_kinetic_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftPortStep.portFamily_of_kinetic_step

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftPortStep.portFamily_of_matrix_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftPortStep.portFamily_of_matrix_step

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftPortStep.portFamily_of_atlas_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftPortStep.portFamily_of_atlas_step
