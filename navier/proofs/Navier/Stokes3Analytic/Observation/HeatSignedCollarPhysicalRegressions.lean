import Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysical
import Navier.Stokes3Analytic.Observation.HeatSignedCollarRegressions

/-! Exact controls for the continuum physical collar. Infinite-tail controls
exercise the terminal adapter; they do not construct a nonlinear mild path. -/

namespace Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions

open Set MeasureTheory Bilinear Mild Local Trace Pressure Physical
open HeatIntegral HeatTerminal HeatRow HeatSignedCollar HeatSignedCollarTraction HeatSignedCollarPhysical
open HeatSignedCollarRegressions Reference.FinitePath

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
set_option maxSynthPendingDepth 16

noncomputable section

def periods : Lengths where
  L _ := 2 * Real.pi
  positive _ := mul_pos (by norm_num) Real.pi_pos

theorem kappa_periods (l : Mode) (i : Fin 3) : kappa periods l i = (l i : ℝ) := by
  rw [kappa_apply]
  dsimp [periods]
  field_simp [Real.pi_ne_zero]

def ex : Mode := ![1, 0, 0]
def ey : Mode := ![0, 1, 0]
def ez : Mode := ![0, 0, 1]
def output : Mode := ex + ey
def carrier3 : Finset Mode := {ex, -ex, ey, -ey, ez, -ez}

/-- Six real cosine coefficients with non-coplanar spatial support. Each
axis interacts with the other two rather than embedding a planar flow. -/
def velocity3 : Coeff := fun l =>
  if l = ex ∨ l = -ex then Reference.Residual.complexVector ![0, 1, 1]
  else if l = ey ∨ l = -ey then Reference.Residual.complexVector ![1, 0, 1]
  else if l = ez ∨ l = -ez then Reference.Residual.complexVector ![1, 1, 0]
  else 0

theorem velocity3_finite : OnCarrier carrier3 velocity3 := by
  intro l hl
  have off : ¬ (l = ex ∨ l = -ex) ∧ ¬ (l = ey ∨ l = -ey) ∧ ¬ (l = ez ∨ l = -ez) := by
    simpa only [carrier3, Finset.mem_insert, Finset.mem_singleton, not_or, and_assoc] using hl
  simp [velocity3, off.1, off.2.1, off.2.2]

theorem velocity3_real : IsReal velocity3 := by
  intro l i
  have flip (m : Mode) : (-l = m ∨ -l = -m) ↔ (l = m ∨ l = -m) := by
    simp only [neg_eq_iff_eq_neg, neg_neg, or_comm]
  simp only [velocity3, flip]
  split_ifs <;> simp [Reference.Residual.complexVector]

theorem velocity3_mean : MeanZero velocity3 := by
  have hx : ¬ ((0 : Mode) = ex ∨ 0 = -ex) := by decide
  have hy : ¬ ((0 : Mode) = ey ∨ 0 = -ey) := by decide
  have hz : ¬ ((0 : Mode) = ez ∨ 0 = -ez) := by decide
  change velocity3 0 = 0
  simp only [velocity3, if_neg hx, if_neg hy, if_neg hz]

theorem velocity3_solenoidal : Solenoidal periods velocity3 := by
  intro l
  change dot periods l (velocity3 l) = 0
  unfold velocity3
  split_ifs with hx hy hz
  · rcases hx with rfl | rfl <;>
      simp [dot, kappa_periods, Reference.Residual.complexVector, ex, Fin.sum_univ_three]
  · rcases hy with rfl | rfl <;>
      simp [dot, kappa_periods, Reference.Residual.complexVector, ey, Fin.sum_univ_three]
  · rcases hz with rfl | rfl <;>
      simp [dot, kappa_periods, Reference.Residual.complexVector, ez, Fin.sum_univ_three]
  · simp [dot]

theorem spatial_rank_three :
    ex 0 * (ey 1 * ez 2 - ey 2 * ez 1) - ex 1 * (ey 0 * ez 2 - ey 2 * ez 0) +
      ex 2 * (ey 0 * ez 1 - ey 1 * ez 0) = 1 := by decide

theorem pressure_output : output ∉ carrier3 ∧ pressure periods velocity3 velocity3 output = -1 := by
  refine ⟨by decide, ?_⟩
  have finite : ∀ m ∉ carrier3, pair periods velocity3 velocity3 output m = 0 := by
    intro m hm
    simp [pair, velocity3_finite m hm, dot]
  rw [pressure, tsum_eq_sum finite]
  norm_num [carrier3, velocity3, pair, dot, output, ex, ey, ez, kappa_periods,
    Reference.Residual.complexVector, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq,
    Matrix.cons_val_two]

def piece3 : FinitePiece periods where
  carrier := carrier3
  value := fun _ => velocity3
  rate := fun _ => 0
  finite := fun _ => velocity3_finite
  finite_rate := fun _ => onCarrier_zero _
  derivative := fun t _ => hasDerivAt_const t _
  continuous_rate := fun _ => continuous_const
  solenoidal := fun _ => velocity3_solenoidal

/-- A zero-width endpoint control isolates a nonzero seam without heat or
moment arithmetic: the signed correction itself has nonzero diagonal
pressure outside both terminal-reference and correction input support. -/
theorem correction_diagonal_pressure :
    correction 1 0 0 0 0 piece3 (zeroPiece periods) = velocity3 ∧
      pressure periods (correction 1 0 0 0 0 piece3 (zeroPiece periods))
        (correction 1 0 0 0 0 piece3 (zeroPiece periods)) output = -1 ∧
      centre 1 0 0 0 0 piece3 (zeroPiece periods) = velocity3 := by
  have corr : correction 1 0 0 0 0 piece3 (zeroPiece periods) = velocity3 := by
    ext l i
    simp [correction, heatIntegral, seam, S, heat, zeroPiece, piece3]
  exact ⟨corr, by rw [corr]; exact pressure_output.2,
    by unfold centre; rw [corr]; simp only [zeroPiece, zero_add]⟩

/-- Both mixed orders and the diagonal are nonzero for these real 3D
coefficients. Dropping any pressure order changes the actual coefficient. -/
theorem all_pressure_orders :
    pressure periods velocity3 velocity3 output = -1 ∧
      pressure periods (velocity3 + velocity3) (velocity3 + velocity3) output = -4 := by
  have split := pressure_sub le_rfl
    ((inX velocity3_finite 0 periods).add (inX velocity3_finite 0 periods))
    (inX velocity3_finite 0 periods)
  have diff : velocity3 + velocity3 - velocity3 = velocity3 := by abel
  rw [diff] at split
  have coeff := congrFun split output
  simp only [Pi.sub_apply, Pi.add_apply, pressure_output.2] at coeff
  exact ⟨pressure_output.2, by linear_combination coeff⟩

/-- Strict physical times retain a nonzero negative seam correction. -/
theorem strict_seam :
    correction 1 0 0 1 2 (zeroPiece periods) (heatPiece periods 1 1) = -S 1 1 periods shear ∧
      correction 1 0 0 1 2 (zeroPiece periods) (heatPiece periods 1 1) ≠ 0 ∧
      centre 1 0 0 1 2 (zeroPiece periods) (heatPiece periods 1 1) = 0 := by
  have h := nonzero_seam_control periods 1 0 1 2 (by norm_num) (by norm_num) (by norm_num)
  norm_num only [show (2 : ℝ) - 1 = 1 by norm_num] at h
  have nonzero : S 1 1 periods shear ≠ 0 := by
    simpa only [heatPiece_value, show (2 : ℝ) - 1 = 1 by norm_num] using heatPiece_nonzero periods 1 1 2
  exact ⟨h.2.1, by rw [h.2.1]; exact neg_ne_zero.mpr nonzero,
    by
      unfold centre
      ext l i
      have e := congrArg (fun z : Coeff => z l i) h.2.2
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, PiLp.add_apply, PiLp.sub_apply,
        PiLp.zero_apply] at e ⊢
      linear_combination -e⟩

theorem zero_correction_reduction :
    correction 1 0 0 1 2 (heatPiece periods 1 0) (heatPiece periods 1 0) = 0 ∧
      centre 1 0 0 1 2 (heatPiece periods 1 0) (heatPiece periods 1 0) =
        (heatPiece periods 1 0).value 2 := by
  have h := inherited_heat_control periods 1 0 0 1 2 (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.2.1, by simp only [centre, h.2.1, add_zero]⟩

def patch : Patch where
  axis := 0
  positive := true
  plane := 0
  start _ := 0
  span _ := 1
  span_nonneg _ := by norm_num

/-- A mean-zero axial cosine pressure, independent of the velocity lattice. -/
def prescribed : Scalar := fun l => if l = ex ∨ l = -ex then 1 else 0

theorem prescribed_finite : InS 0 periods prescribed := by
  apply summable_of_ne_finset_zero (s := {ex, -ex})
  intro l hl
  have off : ¬ (l = ex ∨ l = -ex) := by simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hl
  simp only [prescribed, if_neg off, norm_zero, mul_zero]

theorem prescribed_real : Reality.IsRealScalar prescribed := by
  intro l
  have flip : (-l = ex ∨ -l = -ex) ↔ (l = ex ∨ l = -ex) := by
    simp only [neg_eq_iff_eq_neg, neg_neg, or_comm]
  simp only [prescribed, flip]
  split_ifs <;> simp

theorem prescribed_gauge : prescribed 0 = 0 := by
  have off : ¬ ((0 : Mode) = ex ∨ 0 = -ex) := by decide
  simp only [prescribed, if_neg off]

theorem prescribed_axial (nu : ℝ) : axialTraction nu periods patch 0 prescribed = -2 := by
  have fz : InX 0 periods (0 : Coeff) := by simp [InX]
  have mz : InH 0 periods (0 : Coeff) := by simp [InH]
  unfold axialTraction
  rw [traction_eq_physicalTrue patch fz mz (inS_momentum le_rfl fz prescribed_finite)]
  have pp : pressure periods (0 : Coeff) 0 = 0 := by
    ext l
    simp [pressure, pair, dot]
  simp only [pp, zero_add, traction]
  have pv : viscous nu periods patch 0 = 0 := by simp [viscous, Trace.shear]
  rw [pv, zero_add, pressureTraction_apply]
  have sum : (∑' l, patchIntegral periods patch l * prescribed l) = 2 := by
    rw [tsum_eq_sum (s := {ex, -ex}) (fun l hl => by
      have off : ¬ (l = ex ∨ l = -ex) := by simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hl
      simp [prescribed, off])]
    norm_num [prescribed, ex, patchIntegral, Trace.segment, patch, tangent, phase, kappa_periods,
      Matrix.cons_val_two]
  change (-(patch.sign * ∑' l, patchIntegral periods patch l * prescribed l)).re = -2
  rw [sum]
  norm_num [patch, Patch.sign]

theorem orientation_control (nu : ℝ) :
    axialTraction nu periods {patch with positive := false} 0 prescribed = 2 := by
  have h := axial_reverse nu periods patch 0 prescribed
  rw [prescribed_axial] at h
  norm_num only [neg_neg] at h
  exact h

def axisMode (n : ℤ) : Mode := ![n, 0, 0]

def infiniteTail : Coeff := fun l =>
  if l 1 = 0 ∧ l 2 = 0 ∧ l 0 ≠ 0 then
    (((1 / 2 : ℝ) ^ (l 0).natAbs : ℝ) : ℂ) • EuclideanSpace.single (1 : Fin 3) 1
  else 0

theorem geometric_int : Summable (fun n : ℤ => (1 / 2 : ℝ) ^ n.natAbs) := by
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor <;> simpa only [Int.natAbs_natCast, Int.natAbs_neg] using
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))

theorem geometric_moment_int : Summable (fun n : ℤ => |(n : ℝ)| * (1 / 2 : ℝ) ^ n.natAbs) := by
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor <;> simpa only [Int.natAbs_natCast, Int.natAbs_neg, pow_one, Int.cast_natCast,
    Int.cast_neg, abs_neg, Nat.abs_cast] using
    (summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1))

private theorem axis_injective : Function.Injective axisMode := by
  intro m n h
  exact congrFun h 0

private theorem tail_off_axis (l : Mode) (hl : l ∉ Set.range axisMode) : infiniteTail l = 0 := by
  have off : ¬ (l 1 = 0 ∧ l 2 = 0 ∧ l 0 ≠ 0) := by
    rintro ⟨h1, h2, _⟩
    apply hl
    refine ⟨l 0, ?_⟩
    ext i
    fin_cases i <;> simp [axisMode, h1, h2]
  simp [infiniteTail, off]

private theorem tail_norm_axis (n : ℤ) : ‖infiniteTail (axisMode n)‖ ≤ (1 / 2 : ℝ) ^ n.natAbs := by
  by_cases hn : n = 0
  · subst n
    simp [infiniteTail, axisMode]
  · simp [infiniteTail, axisMode, hn, norm_smul]

private theorem kappa_axis (n : ℤ) : ‖kappa periods (axisMode n)‖ = |(n : ℝ)| := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three, kappa_periods, axisMode, Real.norm_eq_abs, sq_abs,
    Real.sqrt_sq_eq_abs]

theorem infiniteTail_finite : InX 0 periods infiniteTail ∧ InH 0 periods infiniteTail := by
  constructor
  · have along : Summable (fun n : ℤ => ‖infiniteTail (axisMode n)‖) :=
      geometric_int.of_nonneg_of_le (fun _ => norm_nonneg _) tail_norm_axis
    have all := (axis_injective.summable_iff (f := fun l => ‖infiniteTail l‖)
      (fun l hl => by rw [tail_off_axis l hl, norm_zero])).mp along
    simpa only [InX, weight_zero, one_mul] using all
  · have along : Summable (fun n : ℤ =>
        ‖kappa periods (axisMode n)‖ * ‖infiniteTail (axisMode n)‖) :=
      geometric_moment_int.of_nonneg_of_le (fun _ => by positivity) fun n => by
        rw [kappa_axis]
        exact mul_le_mul_of_nonneg_left (tail_norm_axis n) (by positivity)
    have all := (axis_injective.summable_iff
      (f := fun l => ‖kappa periods l‖ * ‖infiniteTail l‖)
      (fun l hl => by rw [tail_off_axis l hl, norm_zero, mul_zero])).mp along
    simpa only [InH, weight_zero, one_mul] using all

theorem infiniteTail_class : IsReal infiniteTail ∧ MeanZero infiniteTail ∧ Solenoidal periods infiniteTail := by
  refine ⟨?_, ?_, ?_⟩
  · intro l i
    have flip : ((-l) 1 = 0 ∧ (-l) 2 = 0 ∧ (-l) 0 ≠ 0) ↔
        (l 1 = 0 ∧ l 2 = 0 ∧ l 0 ≠ 0) := by simp
    simp only [infiniteTail, flip]
    split_ifs
    · simp only [Pi.neg_apply, Int.natAbs_neg, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      have two : starRingEnd ℂ (2 : ℂ) = 2 := Complex.conj_ofReal 2
      by_cases hi : i = 1 <;> simp [hi, two]
    · simp
  · simp [MeanZero, infiniteTail]
  · intro l
    change dot periods l (infiniteTail l) = 0
    unfold infiniteTail
    split_ifs with h
    · simp [dot, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, kappa_periods, h.1]
    · simp [dot]

theorem infiniteTail_unbounded (S : Finset Mode) : ∃ l ∉ S, infiniteTail l ≠ 0 := by
  have inj : Function.Injective (fun n : ℕ => axisMode (n + 1)) := by
    intro m n h
    have equal := axis_injective h
    omega
  obtain ⟨l, ⟨n, rfl⟩, outside⟩ := (Set.infinite_range_of_injective inj).exists_notMem_finset S
  refine ⟨axisMode (n + 1), outside, ?_⟩
  intro zero
  have coordinate := congrArg (fun z : Vector => z 1) zero
  have nonzero : (n : ℤ) + 1 ≠ 0 := by omega
  simp [infiniteTail, axisMode, nonzero, PiLp.smul_apply, smul_eq_mul] at coordinate

/-- A genuinely infinite unknown with 3D interacting finite content reaches
the physical terminal bound without a finite-support premise. This is a
terminal stress control, not an explicit nonlinear evolution construction. -/
theorem untruncated_physical_tail :
    |axialTraction 0 periods patch (velocity3 + infiniteTail) prescribed -
      axialTraction 0 periods patch 0 prescribed| ≤
        patch.area * (1 / 2 * normRho 0 periods (velocity3 + infiniteTail) ^ 2) := by
  have fv := inX velocity3_finite 0 periods
  have mv := inH velocity3_finite 0 periods
  have fu := fv.add infiniteTail_finite.1
  have mu := (HeatBilinear.moment_add mv infiniteTail_finite.2).1
  have su := Local.Solenoidal.add velocity3_solenoidal infiniteTail_class.2.2
  have mean_u := Local.MeanZero.add velocity3_mean infiniteTail_class.2.1
  have zr : row 0 periods patch 0 patch.axis = 0 := by
    ext l i
    simp [row, rowVisc, rowPress, dot]
  have finite : Summable (fun l => rowWeight (⊤ : AddSubgroup Mode) periods
      (row 0 periods patch 0 patch.axis) l * ‖((velocity3 + infiniteTail) - 0) l‖) := by
    simp [zr, rowWeight, leray]
  have bound : rowMass (⊤ : AddSubgroup Mode) periods (row 0 periods patch 0 patch.axis)
      ((velocity3 + infiniteTail) - 0) ≤ 0 := by simp [rowMass, zr, rowWeight, leray]
  have result := axial_error_le_of_rowMass (Λ := ⊤) patch fu (by simp [InX]) mu (by simp [InH])
    prescribed_finite su (by intro l; simp) mean_u (by rfl)
    (by intro l hl; exact (hl (AddSubgroup.mem_top l)).elim)
    (by intro l hl; exact (hl (AddSubgroup.mem_top l)).elim)
    (by simp only [sub_zero]; exact le_rfl) finite bound
  simpa only [zero_add, sub_zero] using result

private theorem zero_centre : centre 0 0 0 1 2 (zeroPiece periods) (zeroPiece periods) = 0 := by
  ext l i
  simp [centre, correction, heatIntegral, seam, zeroPiece, FinitePiece.defect,
    Reference.Residual.actual, Reference.Residual.diagonal, B_zero_left, S]

private theorem zero_row : row 0 periods patch 0 patch.axis = 0 := by
  ext l i
  simp [row, rowVisc, rowPress, dot]

private def zeroCell (b c : ℝ) : RowCell (⊤ : AddSubgroup Mode)
    (row 0 periods patch (centre 0 0 0 1 2 (zeroPiece periods) (zeroPiece periods)) patch.axis)
      0 2 b c (fun _ => 0) (zeroPiece periods) where
  radius _ := 0
  mixedPrice _ := 0
  derivativePrice _ := 0
  amplitude _ _ := 0
  radius_bound := Filter.Eventually.of_forall (fun _ => by simp [zeroPiece, normRho])
  mean := Filter.Eventually.of_forall (fun _ => by simp [MeanZero, zeroPiece])
  supported := Filter.Eventually.of_forall (fun _ l hl => (hl (AddSubgroup.mem_top l)).elim)
  amplitudes := Filter.Eventually.of_forall (fun _ m hm => by simp [zeroPiece] at hm)
  mixed_nonneg := Filter.Eventually.of_forall (fun _ => le_rfl)
  derivative_nonneg := Filter.Eventually.of_forall (fun _ => le_rfl)
  mixed := Filter.Eventually.of_forall (fun _ j _ _ => by
    simp [HeatMixedProjected.projectedCoeff, zeroPiece])
  derivative := Filter.Eventually.of_forall (fun _ l _ _ => by simp [zero_centre, zero_row, leray])
  integrable := by simp

/-- This control instantiates the integrated collar theorem itself: strict
times, the unchanged canonical zero mild solution, zero transport debts,
and a nonzero physical pressure centre supplied by the prescribed force. -/
theorem integrated_prescribed_control :
    |axialTraction 0 periods patch 0 prescribed -
      axialTraction 0 periods patch (centre 0 0 0 1 2 (zeroPiece periods) (zeroPiece periods)) prescribed| ≤ 0 ∧
      axialTraction 0 periods patch
        (centre 0 0 0 1 2 (zeroPiece periods) (zeroPiece periods)) prescribed = -2 := by
  have solzero : Solenoidal periods (0 : Coeff) := by intro l; simp
  have price : MultiplierBound (⊤ : AddSubgroup Mode) periods
      (row 0 periods patch (centre 0 0 0 1 2 (zeroPiece periods) (zeroPiece periods)) patch.axis)
        0 0 (2 - 0) 0 0 := by
    rw [zero_centre]
    intro l _ _
    simp [zero_row, leray]
  let cell0 : RowCell (⊤ : AddSubgroup Mode)
      (row 0 periods patch (centre 0 0 0 1 2 (zeroPiece periods) (zeroPiece periods)) patch.axis)
        0 2 0 1 (fun _ => 0) (zeroPiece periods) := by
    exact zeroCell 0 1
  let cell1 : RowCell (⊤ : AddSubgroup Mode)
      (row 0 periods patch (centre 0 0 0 1 2 (zeroPiece periods) (zeroPiece periods)) patch.axis)
        0 2 1 2 (fun _ => 0) (zeroPiece periods) := by
    exact zeroCell 1 2
  have result := physical_error_le (nu := 0) (a := 0) (s := 1) (T := 2) (K := 0) (r := 0) (R := 0)
    (U := 0) (F := ∅) (Λ := ⊤) patch (zeroPiece periods) (zeroPiece periods) (u := fun _ => 0)
    (by norm_num) (by norm_num) (by norm_num) ((zeroPiece periods).pathIn 2)
    (fun _ _ => solzero) (fun t _ => zero_mild periods 0 t) (onCarrier_zero ∅)
    (by intro l i; simp) solzero (fun _ l i => by simp [zeroPiece])
    (fun _ l i => by simp [zeroPiece]) (by rfl)
    (by simp) (by simp [zeroPiece]) (by simp [zeroPiece]) (by simp [InH]) (by rfl)
    (by intro l hl; exact (hl (AddSubgroup.mem_top l)).elim) prescribed_finite
    (by simp [zeroPiece, normRho]) le_rfl price cell0 cell1
    (by rw [zero_centre]; simp [normRho])
  refine ⟨?_, by rw [zero_centre]; exact prescribed_axial 0⟩
  simpa only [RowCell.majorant, cell0, cell1, zeroCell, mul_zero, add_zero,
    zero_mul, zero_pow (by decide : 2 ≠ 0), intervalIntegral.integral_zero] using result

/-- The prescribed pressure closes the full physical force convention for
the unchanged zero solution at an interior time. Its gradient cancels in
the projected equation but its nonzero traction remains above. -/
theorem prescribed_force_control :
    ∀ l, HasDerivAt (fun _ : ℝ => (0 : Coeff) l)
      (fullForce 1 periods 0 prescribed 1 l -
        (convolve periods 0 0 l + Momentum.gradCoeff periods prescribed l)) 1 := by
  have result := prescribed_pressure_iff (nu := 1) (δ := 2) (L := periods) (U := 0)
    (u := fun _ => 0) (fun _ => by simpa only [B_zero_left] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : Vector)) (Icc 0 2)))
    (fun t _ => zero_mild periods 1 t) (t := 1) (by norm_num)
    (by simp [InX]) (by simp [InH]) (by intro l; simp)
    (f := prescribed) (q := prescribed) prescribed_gauge prescribed_gauge
  have pp : pressure periods (0 : Coeff) 0 = 0 := by ext l; simp [pressure, pair, dot]
  have balance := result.mpr (by rw [pp, zero_add])
  simpa only [Pi.zero_apply, smul_zero, zero_add] using balance

def partialPatch : Patch := { patch with
  span := fun _ => Real.pi / 2
  span_nonneg := fun _ => (div_pos Real.pi_pos (by norm_num)).le }

private theorem segment_positive : Trace.segment 1 0 (Real.pi / 2) = 1 + Complex.I := by
  unfold Trace.segment phase
  simp only [one_mul]
  have reindex : (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)) =
      fun x : ℝ => Complex.exp (Complex.I * x) := by funext x; rw [mul_comm]
  rw [reindex, integral_exp_mul_complex Complex.I_ne_zero]
  have endpoint : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm]
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using Complex.exp_pi_div_two_mul_I
  simp only [zero_add]
  rw [endpoint]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  apply (div_eq_iff Complex.I_ne_zero).mpr
  norm_num [add_mul, Complex.I_sq]
  ring

private theorem segment_negative : Trace.segment (-1) 0 (Real.pi / 2) = 1 - Complex.I := by
  have conj : Trace.segment (-1) 0 (Real.pi / 2) =
      starRingEnd ℂ (Trace.segment 1 0 (Real.pi / 2)) := by
    unfold Trace.segment
    rw [← intervalIntegral.intervalIntegral_conj]
    apply intervalIntegral.integral_congr
    intro x _
    simp [phase, ← Complex.exp_conj]
  rw [conj, segment_positive]
  simp [sub_eq_add_neg]

private theorem velocity_pressure_integral :
    (∑' l, patchIntegral periods partialPatch l * pressure periods velocity3 velocity3 l) = 4 := by
  have finite : ∀ x ∉ carrier3 ×ˢ carrier3, kernel periods partialPatch velocity3 velocity3 x = 0 := by
    intro x hx
    have outside : x.1 ∉ carrier3 ∨ x.2 ∉ carrier3 := by
      simpa only [Finset.mem_product, not_and_or] using hx
    rcases outside with hl | hr
    · simp [kernel, velocity3_finite x.1 hl, dot]
    · simp [kernel, velocity3_finite x.2 hr, dot]
  rw [tsum_patch_pressure partialPatch (inX velocity3_finite 0 periods) (inX velocity3_finite 0 periods),
    tsum_eq_sum finite, Finset.sum_product]
  norm_num [carrier3, kernel, velocity3, dot, ex, ey, ez, kappa_periods,
    Reference.Residual.complexVector, Fin.sum_univ_three, EuclideanSpace.norm_sq_eq,
    patchIntegral, partialPatch, patch, tangent, phase, segment_positive, segment_negative,
    Matrix.cons_val_two]
  simp [Trace.segment, phase]
  ring_nf
  norm_num [Complex.I_sq]

/-- Actual nonzero velocity-induced traction on a sharp partial patch.
The six spatial modes span three dimensions. At `x=0` the normal viscous
component vanishes, while the integrated convection pressure is `4`. -/
theorem velocity_induced_axial (nu : ℝ) : axialTraction nu periods partialPatch velocity3 0 = -4 := by
  have fv := inX velocity3_finite 0 periods
  have mv := inH velocity3_finite 0 periods
  have shear_zero (l : Mode) : Trace.shear periods partialPatch.axis l (velocity3 l) partialPatch.axis = 0 := by
    change Trace.shear periods 0 l (velocity3 l) 0 = 0
    unfold velocity3
    split_ifs with hx hy hz
    · rcases hx with rfl | rfl <;>
        simp [Trace.shear, kappaC, kappa_periods, Reference.Residual.complexVector, ex]
    · rcases hy with rfl | rfl <;>
        simp [Trace.shear, kappaC, kappa_periods, Reference.Residual.complexVector, ey]
    · rcases hz with rfl | rfl <;>
        simp [Trace.shear, kappaC, kappa_periods, Reference.Residual.complexVector, ez]
    · simp [Trace.shear]
  have visc_zero : viscous nu periods partialPatch velocity3 partialPatch.axis = 0 := by
    rw [viscous, PiLp.smul_apply, smul_eq_mul,
      tsum_coordinate (viscous_summable_moment partialPatch mv velocity3_solenoidal)]
    simp only [PiLp.smul_apply, smul_eq_mul, shear_zero, mul_zero, tsum_zero]
  unfold axialTraction
  rw [traction_eq_physicalTrue partialPatch fv mv (inS_momentum le_rfl fv (by simp [InS]))]
  simp only [traction, PiLp.add_apply, visc_zero, zero_add, add_zero, pressureTraction_apply, if_true]
  rw [velocity_pressure_integral]
  norm_num [partialPatch, patch, Patch.sign]

/-- The very same nonzero signed centre used by the pressure-order control
has actual nonzero physical traction; its pressure is not merely a formal
coefficient whose detector happens to vanish. -/
theorem corrected_velocity_axial (nu : ℝ) :
    axialTraction nu periods partialPatch (centre 1 0 0 0 0 piece3 (zeroPiece periods)) 0 = -4 := by
  rw [correction_diagonal_pressure.2.2]
  exact velocity_induced_axial nu

theorem velocity_orientation_control (nu : ℝ) :
    axialTraction nu periods {partialPatch with positive := false} velocity3 0 = 4 := by
  have reversed := axial_reverse nu periods partialPatch velocity3 0
  rw [velocity_induced_axial] at reversed
  norm_num only [neg_neg] at reversed
  exact reversed

theorem three_dimensional_tail_unbounded (S : Finset Mode) :
    ∃ l ∉ S, (velocity3 + infiniteTail) l ≠ 0 := by
  obtain ⟨l, outside, nonzero⟩ := infiniteTail_unbounded (S ∪ carrier3)
  have off : l ∉ S ∧ l ∉ carrier3 := by simpa only [Finset.mem_union, not_or] using outside
  exact ⟨l, off.1, by simpa only [Pi.add_apply, velocity3_finite l off.2, zero_add] using nonzero⟩

theorem three_dimensional_tail_real_stress :
    (physicalTrue 0 periods patch (velocity3 + infiniteTail)
      (pressure periods (velocity3 + infiniteTail) (velocity3 + infiniteTail) + prescribed) patch.axis).im = 0 :=
  axial_stress_real patch (Local.IsReal.add velocity3_real infiniteTail_class.1) prescribed_real
    ((inX velocity3_finite 0 periods).add infiniteTail_finite.1)
    (HeatBilinear.moment_add (inH velocity3_finite 0 periods) infiniteTail_finite.2).1 prescribed_finite

theorem tail_same_pressure_cancellation :
    axialTraction 0 periods patch (velocity3 + infiniteTail) prescribed - axialTraction 0 periods patch 0 prescribed =
      axialTraction 0 periods patch (velocity3 + infiniteTail) 0 - axialTraction 0 periods patch 0 0 :=
  axial_difference_pressure patch ((inX velocity3_finite 0 periods).add infiniteTail_finite.1)
    (by simp [InX]) (HeatBilinear.moment_add (inH velocity3_finite 0 periods) infiniteTail_finite.2).1
    (by simp [InH]) prescribed_finite (by simp [InS])
    (Local.Solenoidal.add velocity3_solenoidal infiniteTail_class.2.2) (by intro l; simp)

/-- A constant pressure shift leaves the mean-zero gauge only at zero. -/
theorem gauge_shift_control (c : ℝ) :
    ((prescribed + (fun l : Mode => if l = 0 then (c : ℂ) else 0)) : Scalar) 0 = 0 ↔ c = 0 := by
  simp only [Pi.add_apply, prescribed_gauge, zero_add]
  exact Complex.ofReal_eq_zero

end
end Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.pressure_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.pressure_output

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.correction_diagonal_pressure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.correction_diagonal_pressure

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.all_pressure_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.all_pressure_orders

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.strict_seam' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.strict_seam

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.zero_correction_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.zero_correction_reduction

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.prescribed_axial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.prescribed_axial

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.orientation_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.orientation_control

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.infiniteTail_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.infiniteTail_finite

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.infiniteTail_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.infiniteTail_class

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.infiniteTail_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.infiniteTail_unbounded

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.untruncated_physical_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.untruncated_physical_tail

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.integrated_prescribed_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.integrated_prescribed_control

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.prescribed_force_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.prescribed_force_control

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.velocity_induced_axial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.velocity_induced_axial

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.corrected_velocity_axial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.corrected_velocity_axial

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.velocity_orientation_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.velocity_orientation_control

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.three_dimensional_tail_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.three_dimensional_tail_unbounded

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.three_dimensional_tail_real_stress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.three_dimensional_tail_real_stress

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.tail_same_pressure_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.tail_same_pressure_cancellation

/-- info: 'Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.spatial_rank_three' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Stokes3Analytic.Observation.HeatSignedCollarPhysicalRegressions.spatial_rank_three
