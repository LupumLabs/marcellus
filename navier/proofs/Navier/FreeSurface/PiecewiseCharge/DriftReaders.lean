import Navier.FreeSurface.PiecewiseCharge.DriftAllowanceRows
import Navier.FreeSurface.PiecewiseCharge.ModalMoments
import Navier.FreeSurface.PiecewiseCharge.ChartMoments
import Navier.FreeSurface.PiecewiseCharge.Degrees

/-! The exact reader moments of a decoded cell: the contact of the drift allowance kernel
(`kernel/drift/sharp/allowance/readers.rs`) with `ReadersBelow`.

For mode `m`, phase `p`, `b = c.block m p` and `θ = (t - a) / D` the reference `form c hc m a`
reads phase by phase as quadratics in `θ` (`velocity_form`, `height_form`): the curvature is
`∑ θ ^ i b.c i` with `b.c i = denote (derivativePieces (b.V i))`, the slopes
`∑ θ ^ i denote (b.V i)`, the top slope and the top value their traces `∑_e increments`, the
height `scalarCurve (scalarPowers b.eta)`. With `dt = D dθ` on `[a, a + D]` and
`∫_0^1 θ ^ (i + j) = 1 / (i + j + 1)` the six mean squares are rationals of the cell data
(`readerMoments`), at equality (`slope_integral` to `height_integral`), so `ReadersBelow` holds
at them (`readersBelow_of_moments`). At a mesh node `s0 = node j` the upper curvature is the
curvature of the elements above `j` (`upper_denote`), so `M_t` sums whole elements. The readers
are those of the model point `point c hc`, where `below` of `sharp_radius_height_bound` lives;
their values do not depend on the point. The kernel's readings (`tops_curvature`,
`readerMoments_kernel`): the top slope is `V(1)` on the last element, the space-time squares
are element sums of `width e * diagonalSquare`, the time squares `timeSquare / 540`. -/

namespace Navier.FreeSurface.PiecewiseCharge.DriftReaders

open Set Filter MeasureTheory Finset
open Navier.Semantics.FreeSurfaceVertical
open Navier.Semantics.FreeSurfacePrimitive
open Navier.Semantics.DriftKernel
open Navier.Semantics.FreeSurfaceModeFamily
open Navier.Semantics.FreeSurfaceModeStateSpace
open Navier.Semantics.FreeSurfaceCellCertificate
open Navier.Semantics.DriftAllowanceBound
open TensorCell PhysicalModeAdapter ModalCandidate ModalMoments DriftAllowanceRows
open TensorMoments MomentBridge ChartMoments

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

/-! ### The moments of the kernel -/

/-- The elements `e ≥ j` of a piecewise polynomial, zero below node `j`. -/
def abovePieces (j : Fin 10) (p : Pieces) : Pieces := fun e => if j ≤ e.castSucc then p e else 0

/-- The curvature pieces `V' = derivativePieces V` of a block, per power of `θ`. -/
def curvaturePieces (b : BlockData) : Fin 3 → Pieces := fun i => derivativePieces (b.V i)

/-- The top values `∫_0^1` of pieces per power of `θ`: `∑_e increments`. -/
def tops (P : Fin 3 → Pieces) : Fin 3 → ℚ := fun i => ∑ e, increments (P i) e

/-- The six reader moments of mode `m` of a cell, the upper curvature above node `j`, as the
kernel computes them: `D` times the sum over both phases of the time moments of the top slope
`tops V'`, the top value `tops V`, the curvature above `j`, the curvature `V'`, the slopes `V`
and the height. -/
def readerMoments (c : CellData) (m : Fin 3) (j : Fin 10) : ReaderMoments where
  slope := ((c.duration * ∑ p, scalarTimeMoment (tops (curvaturePieces (c.block m p))) : ℚ) : ℝ)
  value := ((c.duration * ∑ p, scalarTimeMoment (tops (c.block m p).V) : ℚ) : ℝ)
  upper := ((c.duration * ∑ p, timeProductMoment (fun i => abovePieces j (curvaturePieces
    (c.block m p) i)) (fun i => abovePieces j (curvaturePieces (c.block m p) i)) : ℚ) : ℝ)
  curvature := ((c.duration * ∑ p, timeProductMoment (curvaturePieces (c.block m p))
    (curvaturePieces (c.block m p)) : ℚ) : ℝ)
  slopes := ((c.duration * ∑ p, timeProductMoment (c.block m p).V (c.block m p).V : ℚ) : ℝ)
  height := ((c.duration * ∑ p, scalarTimeMoment (scalarPowers (c.block m p).eta) : ℚ) : ℝ)

/-! ### The upper depths at a node -/

/-- At a mesh node the upper restriction of a piecewise polynomial keeps the elements above
the node. -/
theorem upper_denote (j : Fin 10) (p : Pieces) :
    upper (t9.node j : ℝ) (denote p) = denote (abovePieces j p) := by
  apply Lp.ext
  have off : ∀ᵐ r ∂unitMeasure, r ≠ (t9.node j : ℝ) := ae_restrict_of_ae (by simp [ae_iff])
  filter_upwards [upper_coe (t9.node j : ℝ) (denote p), denote_coe p,
    denote_coe (abovePieces j p), off] with r hu hp ha hr
  rw [hu, ha]
  by_cases inCell : ∃ e, r ∈ cell e
  · obtain ⟨e, he⟩ := inCell
    rw [whole_on_cell _ e he]
    have unit := cell_subset_unit e he
    by_cases above : j ≤ e.castSucc
    · have low : (t9.node j : ℝ) ≤ left e := by
        have := node_mono.monotone above
        exact_mod_cast this
      have mem : r ∈ Icc (t9.node j : ℝ) 1 := ⟨low.trans he.1.le, unit.2⟩
      rw [indicator_of_mem mem, hp, whole_on_cell p e he]
      simp [localValue, abovePieces, above]
    · have high : (right e : ℝ) ≤ t9.node j := by
        have succ : e.succ ≤ j := Fin.castSucc_lt_iff_succ_le.1 (not_le.1 above)
        have := node_mono.monotone succ
        exact_mod_cast this
      have notMem : r ∉ Icc (t9.node j : ℝ) 1 := fun h =>
        hr (le_antisymm (he.2.trans high) h.1)
      rw [indicator_of_notMem notMem]
      simp [localValue, abovePieces, above, PiecewisePolynomial.value,
        PiecewisePolynomial.realPolynomial]
  · have zero (q : Pieces) : whole q r = 0 := by
      unfold whole
      exact sum_eq_zero fun e _ => indicator_of_notMem (fun h => inCell ⟨e, h⟩) _
    rw [zero]
    by_cases mem : r ∈ Icc (t9.node j : ℝ) 1
    · rw [indicator_of_mem mem, hp, zero]
    · rw [indicator_of_notMem mem]

/-- The level the kernel checks (`level_node`): `s0 2 ^ 32` is the word of node `j`. -/
theorem level_eq_node {s0 : ℝ} {j : Fin 10} (level : s0 * 2 ^ 32 = nodesQ32 j) :
    s0 = t9.node j := by
  simp only [t9, PiecewisePolynomial.Mesh.node, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow,
    Rat.cast_ofNat]
  rw [← level]
  field_simp

/-! ### The readers of the reference -/

section Phases

variable {P : Point} {k : Frequency} (C : W P k) (i : Fin 2)

private theorem formSlopes_phase : formSlopes P k C i = K (curvature P k C i) := rfl
private theorem topSlope_phase : topSlope P k C i = trace (curvature P k C i) := rfl
private theorem topValue_phase : topValue P k C i = trace (formSlopes P k C i) := rfl
private theorem upperCurvature_phase (s0 : ℝ) :
    upperCurvature P k s0 C i = upper s0 (curvature P k C i) := rfl

end Phases

section Readers

variable (c : CellData) (hc : c.Valid) (m : Fin 3) (start t : ℝ) (p : Fin 2)

/-- The trace of a field curve is the scalar curve of its top values. -/
theorem trace_fieldCurve (P : Fin 3 → Pieces) (θ : ℝ) :
    trace (fieldCurve P θ) = scalarCurve (tops P) θ := by
  rw [fieldCurve, ← powerValue_map]
  congr 1
  funext i
  exact trace_denote (P i)

/-- Phase `p` of the curvature of the reference: `∑ θ ^ i b.c i`. -/
theorem curvature_reference :
    curvature (point c hc) (frequency m) (form c hc m start t) p =
      fieldCurve (curvaturePieces (c.block m p)) ((t - start) / c.duration) := by
  rw [curvature_apply, velocity_form, ContinuousLinearEquiv.symm_apply_apply]
  simp only [data, WithLp.ofLp_toLp, Matrix.cons_val_zero, fieldCurve, curvaturePieces]
  rfl

/-- Phase `p` of the slopes of the reference: `∑ θ ^ i denote (b.V i)`. -/
theorem slopes_reference :
    formSlopes (point c hc) (frequency m) (form c hc m start t) p =
      fieldCurve (c.block m p).V ((t - start) / c.duration) := by
  rw [formSlopes_phase, curvature_reference, fieldCurve, ← powerValue_map]
  congr 1
  funext i
  exact ((c.block m p).V_canonical i).symm

/-- Phase `p` of the top slope of the reference: the scalar curve of `tops V'`. -/
theorem topSlope_reference :
    topSlope (point c hc) (frequency m) (form c hc m start t) p =
      scalarCurve (tops (curvaturePieces (c.block m p))) ((t - start) / c.duration) := by
  rw [topSlope_phase, curvature_reference, trace_fieldCurve]

/-- Phase `p` of the top value of the reference: the scalar curve of `tops V`. -/
theorem topValue_reference :
    topValue (point c hc) (frequency m) (form c hc m start t) p =
      scalarCurve (tops (c.block m p).V) ((t - start) / c.duration) := by
  rw [topValue_phase, slopes_reference, trace_fieldCurve]

/-- Phase `p` of the upper curvature of the reference at node `j`: the curvature of the
elements above `j`. -/
theorem upper_reference (j : Fin 10) :
    upperCurvature (point c hc) (frequency m) (t9.node j : ℝ) (form c hc m start t) p =
      fieldCurve (fun i => abovePieces j (curvaturePieces (c.block m p) i))
        ((t - start) / c.duration) := by
  rw [upperCurvature_phase, curvature_reference, fieldCurve, fieldCurve, ← powerValue_map]
  congr 1
  funext i
  exact upper_denote j _

/-- Phase `p` of the height of the reference. -/
theorem height_reference :
    formPhysicalHeight (point c hc) (frequency m) (form c hc m start t) p =
      scalarCurve (scalarPowers (c.block m p).eta) ((t - start) / c.duration) :=
  height_form c hc m start t p

end Readers

/-! ### The mean squares over the cell -/

/-- `∫_a^{a + D} ∑_p g_p ((t - a) / D) dt = D ∑_p q_p` when `∫_0^1 g_p = q_p`. -/
theorem cell_integral (c : CellData) (hc : c.Valid) (start : ℝ) (g : Fin 2 → ℝ → ℝ)
    (hg : ∀ p, Continuous (g p)) (q : Fin 2 → ℚ) (hq : ∀ p, ∫ θ in (0 : ℝ)..1, g p θ = q p) :
    ∫ t in start..start + (c.duration : ℝ), ∑ p, g p ((t - start) / c.duration) =
      ((c.duration * ∑ p, q p : ℚ) : ℝ) := by
  have hD : (c.duration : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hc.2)
  rw [physical_time_integral (fun θ => ∑ p, g p θ) (c.duration : ℝ) start hD,
    intervalIntegral.integral_finsetSum fun p _ => (hg p).intervalIntegrable 0 1]
  simp only [hq, Rat.cast_mul, Rat.cast_sum]

private theorem pair_sq (F : PhasePair) : ‖F‖ ^ 2 = ∑ p, ‖F p‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ F

private theorem vector_sq (v : PhaseVector) : ‖v‖ ^ 2 = ∑ p, v p ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]

section Moments

variable (c : CellData) (hc : c.Valid) (m : Fin 3) (start : ℝ) (j : Fin 10)

/-- **Top slope.** `∫_a^{a + D} ‖topSlope‖ ^ 2 = M_a`. -/
theorem slope_integral :
    ∫ t in start..start + (c.duration : ℝ),
      ‖topSlope (point c hc) (frequency m) (form c hc m start t)‖ ^ 2 =
        (readerMoments c m j).slope := by
  simp only [vector_sq, topSlope_reference]
  exact cell_integral c hc start _ (fun p => (scalarCurve_continuous _).pow 2) _
    fun p => scalar_time_denotes _

/-- **Top value.** `∫_a^{a + D} ‖topValue‖ ^ 2 = M_z`. -/
theorem value_integral :
    ∫ t in start..start + (c.duration : ℝ),
      ‖topValue (point c hc) (frequency m) (form c hc m start t)‖ ^ 2 =
        (readerMoments c m j).value := by
  simp only [vector_sq, topValue_reference]
  exact cell_integral c hc start _ (fun p => (scalarCurve_continuous _).pow 2) _
    fun p => scalar_time_denotes _

/-- **Upper curvature.** At node `j`, `∫_a^{a + D} ‖upperCurvature (node j)‖ ^ 2 = M_t`. -/
theorem upper_integral :
    ∫ t in start..start + (c.duration : ℝ),
      ‖upperCurvature (point c hc) (frequency m) (t9.node j : ℝ) (form c hc m start t)‖ ^ 2 =
        (readerMoments c m j).upper := by
  simp only [pair_sq, upper_reference]
  exact cell_integral c hc start _ (fun p => (fieldCurve_continuous _).norm.pow 2) _
    fun p => time_square_denotes _

/-- **Curvature.** `∫_a^{a + D} ‖curvature‖ ^ 2 = M_N`. -/
theorem curvature_integral :
    ∫ t in start..start + (c.duration : ℝ),
      ‖curvature (point c hc) (frequency m) (form c hc m start t)‖ ^ 2 =
        (readerMoments c m j).curvature := by
  simp only [pair_sq, curvature_reference]
  exact cell_integral c hc start _ (fun p => (fieldCurve_continuous _).norm.pow 2) _
    fun p => time_square_denotes _

/-- **Slopes.** `∫_a^{a + D} ‖formSlopes‖ ^ 2 = M_S`. -/
theorem slopes_integral :
    ∫ t in start..start + (c.duration : ℝ),
      ‖formSlopes (point c hc) (frequency m) (form c hc m start t)‖ ^ 2 =
        (readerMoments c m j).slopes := by
  simp only [pair_sq, slopes_reference]
  exact cell_integral c hc start _ (fun p => (fieldCurve_continuous _).norm.pow 2) _
    fun p => time_square_denotes _

/-- **Height.** `∫_a^{a + D} ‖formPhysicalHeight‖ ^ 2 = M_η`. -/
theorem height_integral :
    ∫ t in start..start + (c.duration : ℝ),
      ‖formPhysicalHeight (point c hc) (frequency m) (form c hc m start t)‖ ^ 2 =
        (readerMoments c m j).height := by
  simp only [vector_sq, height_reference]
  exact cell_integral c hc start _ (fun p => (scalarCurve_continuous _).pow 2) _
    fun p => scalar_time_denotes _

/-- **The readers are below the kernel's moments**, at equality, for a split level at the
node the kernel checks. -/
theorem readersBelow_of_moments {s0 : ℝ} (level : s0 * 2 ^ 32 = nodesQ32 j) :
    ReadersBelow (point c hc) (frequency m) start (start + (c.duration : ℝ)) s0
      (form c hc m start) (readerMoments c m j) where
  slope := (slope_integral c hc m start j).le
  value := (value_integral c hc m start j).le
  upper := by
    rw [level_eq_node level]
    exact (upper_integral c hc m start j).le
  curvature := (curvature_integral c hc m start j).le
  slopes := (slopes_integral c hc m start j).le
  height := (height_integral c hc m start j).le

end Moments

/-! ### The kernel's readings -/

/-- The top slope the kernel reads (`top` of the last element): `tops V' = V(1)`. -/
theorem tops_curvature (b : BlockData) (i : Fin 3) :
    tops (curvaturePieces b) i = ((b.V i) 8).eval 1 := by
  have unit : (memLp_const (1 : ℝ) : MemLp (fun _ : ℝ => (1 : ℝ)) 2 unitMeasure).toLp _ = one :=
    Lp.ext ((MemLp.coeFn_toLp _).trans one_coe.symm)
  have nil : (memLp_const (0 : ℝ) : MemLp (fun _ : ℝ => (0 : ℝ)) 2 unitMeasure).toLp _ = 0 :=
    Lp.ext ((MemLp.coeFn_toLp _).trans (Lp.coeFn_zero _ _ _).symm)
  have flat : ContDiff ℝ 1 (fun _ : ℝ => (1 : ℝ)) := contDiff_const
  have parts := piecewise_parts (b.V i)
    (primal_conforming (interpolate (b.v 0) (b.v 1) (b.v 2) i)) (fun _ => 1) (fun _ => 0)
    flat.contDiffOn.absolutelyContinuousOnInterval
    (Eventually.of_forall fun r => hasDerivAt_const r 1) (memLp_const 1) (memLp_const 0)
  rw [unit, nil, inner_zero_right, add_zero, real_inner_comm,
    show ((b.V i) 0).eval 0 = 0 from primal_bottom _] at parts
  have top : trace (denote (derivativePieces (b.V i))) = (tops (curvaturePieces b) i : ℝ) :=
    trace_denote _
  rw [show trace (denote (derivativePieces (b.V i))) =
    inner ℝ one (denote (derivativePieces (b.V i))) from rfl, parts] at top
  simp only [mul_one, Rat.cast_zero, sub_zero] at top
  exact_mod_cast top.symm

private theorem above_degree {n : ℕ} (j : Fin 10) {p : Pieces} (hp : HasDegree n p) :
    HasDegree n (abovePieces j p) := by
  intro e
  unfold abovePieces
  split_ifs
  · exact hp e
  · simp

/-- The kernel's upper sum (`e >= block.node`): the element squares of `V'` above node `j`. -/
theorem upper_elements (j : Fin 10) (b : BlockData) :
    timeProductMoment (fun i => abovePieces j (curvaturePieces b i))
      (fun i => abovePieces j (curvaturePieces b i)) =
      ∑ e, if j ≤ e.castSucc then width e * diagonalSquare (coefficients (curvaturePieces b) e)
        else 0 := by
  rw [actual_diagonal_moment (fun i => abovePieces j (curvaturePieces b i))
    fun i => above_degree j (((b.V_degree i).derivative).mono (by norm_num))]
  apply sum_congr rfl
  intro e _
  by_cases above : j ≤ e.castSucc
  · rw [if_pos above]
    congr 2
    funext k
    simp [coefficients, abovePieces, above]
  · rw [if_neg above]
    have nil : coefficients (fun i => abovePieces j (curvaturePieces b i)) e = 0 := by
      funext k
      simp [coefficients, abovePieces, above]
    rw [nil]
    simp [diagonalSquare, transformed]

/-- The kernel's curvature sum: the element squares of `V'`. -/
theorem curvature_elements (b : BlockData) :
    timeProductMoment (curvaturePieces b) (curvaturePieces b) =
      ∑ e, width e * diagonalSquare (coefficients (curvaturePieces b) e) :=
  actual_diagonal_moment _ fun i => ((b.V_degree i).derivative).mono (by norm_num)

/-- The kernel's slope sum: the element squares of `V`. -/
theorem slopes_elements (b : BlockData) :
    timeProductMoment b.V b.V = ∑ e, width e * diagonalSquare (coefficients b.V e) :=
  actual_diagonal_moment _ fun i => (b.V_degree i).mono (by norm_num)

/-- **The moments as the kernel computes them** (`readers.rs`): the time squares are
`timeSquare / 540` of the top slope `V(1)` on the last element, of the top value
`∑_e w_e moment V_e` and of the height curve; the space-time squares are element sums of
`w_e diagonalSquare` of the coefficients of `V'` (above node `j` for `M_t`) and of `V`. -/
theorem readerMoments_kernel (c : CellData) (m : Fin 3) (j : Fin 10) :
    (readerMoments c m j).slope = ((c.duration * ∑ p,
      timeSquare (fun i => (((c.block m p).V i) 8).eval 1) / 540 : ℚ) : ℝ) ∧
    (readerMoments c m j).value =
      ((c.duration * ∑ p, timeSquare (tops (c.block m p).V) / 540 : ℚ) : ℝ) ∧
    (readerMoments c m j).upper = ((c.duration * ∑ p, ∑ e, if j ≤ e.castSucc then
      width e * diagonalSquare (coefficients (curvaturePieces (c.block m p)) e) else 0 : ℚ) : ℝ) ∧
    (readerMoments c m j).curvature = ((c.duration * ∑ p, ∑ e,
      width e * diagonalSquare (coefficients (curvaturePieces (c.block m p)) e) : ℚ) : ℝ) ∧
    (readerMoments c m j).slopes = ((c.duration * ∑ p, ∑ e,
      width e * diagonalSquare (coefficients (c.block m p).V e) : ℚ) : ℝ) ∧
    (readerMoments c m j).height =
      ((c.duration * ∑ p, timeSquare (scalarPowers (c.block m p).eta) / 540 : ℚ) : ℝ) := by
  have top (b : BlockData) : tops (curvaturePieces b) = fun i => ((b.V i) 8).eval 1 :=
    funext (tops_curvature b)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [readerMoments, time_square_normalized, top, upper_elements, curvature_elements,
      slopes_elements]

end

end Navier.FreeSurface.PiecewiseCharge.DriftReaders

/-! Axiom pins. -/

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftReaders.abovePieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftReaders.abovePieces

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftReaders.curvaturePieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftReaders.curvaturePieces

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftReaders.tops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftReaders.tops

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftReaders.readerMoments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftReaders.readerMoments

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftReaders.upper_denote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftReaders.upper_denote

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftReaders.level_eq_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftReaders.level_eq_node

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftReaders.trace_fieldCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftReaders.trace_fieldCurve

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftReaders.curvature_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftReaders.curvature_reference

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftReaders.slopes_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftReaders.slopes_reference

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftReaders.topSlope_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftReaders.topSlope_reference

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftReaders.topValue_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftReaders.topValue_reference

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftReaders.upper_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftReaders.upper_reference

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftReaders.height_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftReaders.height_reference

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftReaders.cell_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftReaders.cell_integral

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftReaders.slope_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftReaders.slope_integral

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftReaders.value_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftReaders.value_integral

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftReaders.upper_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftReaders.upper_integral

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftReaders.curvature_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftReaders.curvature_integral

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftReaders.slopes_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftReaders.slopes_integral

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftReaders.height_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftReaders.height_integral

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftReaders.readersBelow_of_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftReaders.readersBelow_of_moments

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftReaders.tops_curvature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftReaders.tops_curvature

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftReaders.upper_elements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftReaders.upper_elements

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftReaders.curvature_elements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftReaders.curvature_elements

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftReaders.slopes_elements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftReaders.slopes_elements

/-- info: 'Navier.FreeSurface.PiecewiseCharge.DriftReaders.readerMoments_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.FreeSurface.PiecewiseCharge.DriftReaders.readerMoments_kernel
