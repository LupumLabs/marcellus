import Navier.HangingFaceFlux.RepairContract.FiniteComparison.BudgetEvidence
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0BudgetGeometry
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0WeakWitness.Conformity

/-! Exact energy, load and dual score of the weak witness, rectangle by rectangle.
The coarse cell is split at `y = 1/2` for the scalar only. -/

open MeasureTheory InnerProductSpace Set

namespace Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0WeakWitness

open FrozenTrace (Square dot gradient)
open OldOptimum (Faces)
open Reflection (V square)
open RT0BudgetGeometry (faceField faceField_sub)

noncomputable section

/-! ### Interval integrals of low-degree polynomials -/

private theorem unit_poly (c0 c1 c2 c3 c4 : ℝ) :
    ∫ s in (0:ℝ)..1, (c0 + c1 * s + c2 * s ^ 2 + c3 * s ^ 3 + c4 * s ^ 4) =
      c0 + c1 / 2 + c2 / 3 + c3 / 4 + c4 / 5 := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_add]
  · have h1 : ∫ s in (0:ℝ)..1, c1 * s = c1 / 2 := by
      rw [intervalIntegral.integral_const_mul]
      norm_num
      ring
    rw [h1]
    simp [intervalIntegral.integral_const_mul, integral_pow]
    ring
  all_goals exact (by fun_prop : Continuous fun s : ℝ => _).intervalIntegrable _ _

private theorem integral_affine (f : ℝ → ℝ) (a h : ℝ) (hh : h ≠ 0) :
    ∫ x in a..a + h, f ((x - a) / h) = h * ∫ s in (0:ℝ)..1, f s := by
  have e : (fun x => f ((x - a) / h)) = fun x => f (x / h - a / h) := by
    funext x
    congr 1
    field_simp
  rw [e, intervalIntegral.integral_comp_div_sub (fun s => f s) hh, smul_eq_mul]
  congr 2
  · field_simp
    ring
  · field_simp
    ring

private theorem integral_lin_mul (a h : ℝ) (hh : h ≠ 0) (α β γ δ : ℝ) :
    ∫ x in a..a + h, lin α β ((x - a) / h) * lin γ δ ((x - a) / h) =
      h * (2 * α * γ + α * δ + β * γ + 2 * β * δ) / 6 := by
  have key := integral_affine (fun s => lin α β s * lin γ δ s) a h hh
  rw [key]
  have e : (fun s => lin α β s * lin γ δ s) = fun s => α * γ + (-2 * α * γ + α * δ + β * γ) * s +
      (α * γ - α * δ - β * γ + β * δ) * s ^ 2 + 0 * s ^ 3 + 0 * s ^ 4 := by
    funext s
    simp only [lin]
    ring
  rw [e, unit_poly]
  ring

private theorem integral_quad_mul (a h : ℝ) (hh : h ≠ 0) (p q : Fin 3 → ℝ) :
    ∫ x in a..a + h, quad p ((x - a) / h) * quad q ((x - a) / h) = h * mass p q / 30 := by
  have key := integral_affine (fun s => quad p s * quad q s) a h hh
  rw [key]
  have e : (fun s => quad p s * quad q s) = fun s => p 0 * q 0 +
      (p 0 * d0 q + d0 p * q 0) * s +
      (p 0 * ((d1 q - d0 q) / 2) + d0 p * d0 q + (d1 p - d0 p) / 2 * q 0) * s ^ 2 +
      (d0 p * ((d1 q - d0 q) / 2) + (d1 p - d0 p) / 2 * d0 q) * s ^ 3 +
      (d1 p - d0 p) / 2 * ((d1 q - d0 q) / 2) * s ^ 4 := by
    funext s
    simp only [quad]
    ring
  rw [e, unit_poly]
  simp only [mass, d0, d1]
  ring

private theorem integral_quad (a h : ℝ) (hh : h ≠ 0) (p : Fin 3 → ℝ) :
    ∫ x in a..a + h, quad p ((x - a) / h) = h * (p 0 + 4 * p 1 + p 2) / 6 := by
  have key := integral_affine (fun s => quad p s) a h hh
  rw [key]
  have e : (fun s => quad p s) = fun s => p 0 + d0 p * s + (d1 p - d0 p) / 2 * s ^ 2 +
      0 * s ^ 3 + 0 * s ^ 4 := by
    funext s
    simp only [quad]
    ring
  rw [e, unit_poly]
  simp only [d0, d1]
  ring

/-! ### Rectangles -/

/-- The half-open rectangle `(x0, x0 + h] × (y0, y0 + k]`. -/
def rect (x0 y0 h k : ℝ) : Set ℂ := Ioc x0 (x0 + h) ×ℂ Ioc y0 (y0 + k)

private theorem rect_measurable (x0 y0 h k : ℝ) : MeasurableSet (rect x0 y0 h k) :=
  (measurableSet_Ioc.prod measurableSet_Ioc).preimage Complex.measurableEquivRealProd.measurable

private theorem rect_integrable {x0 y0 h k : ℝ} {F : ℂ → ℝ} (hF : Continuous F) :
    IntegrableOn F (rect x0 y0 h k) :=
  (hF.continuousOn.integrableOn_compact (isCompact_Icc.reProdIm isCompact_Icc)).mono_set
    fun _ hz => ⟨Ioc_subset_Icc_self hz.1, Ioc_subset_Icc_self hz.2⟩

private theorem integral_rect_sum {n : ℕ} (x0 y0 h k : ℝ) (hh : 0 ≤ h) (hk : 0 ≤ k)
    (C : Fin n → ℝ) (f g : Fin n → ℝ → ℝ) (hf : ∀ i, Continuous (f i))
    (hg : ∀ i, Continuous (g i)) :
    ∫ z in rect x0 y0 h k, ∑ i, C i * (f i z.re * g i z.im) =
      ∑ i, C i * ((∫ x in x0..x0 + h, f i x) * ∫ y in y0..y0 + k, g i y) := by
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, rect, RectGrid.integral_reProdIm_eq_prod,
      intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
    exact congrArg _ (setIntegral_prod_mul (f i) (g i) _ _)
  · intro i _
    exact (rect_integrable (((hf i).comp Complex.continuous_re).mul
      ((hg i).comp Complex.continuous_im))).const_mul _

/-- The gradient of the biquadratic with nodal block `p` on `rect x0 y0 h k`, in the local
coordinates `s = (x − x0)/h`, `t = (y − y0)/k`. -/
def rectGrad (x0 y0 h k : ℝ) (p : Fin 3 → Fin 3 → ℝ) (z : ℂ) : ℂ :=
  ⟨(lin 1 0 ((z.re - x0) / h) * quad (fun l => d0 (fun i => p i l)) ((z.im - y0) / k) +
      lin 0 1 ((z.re - x0) / h) * quad (fun l => d1 (fun i => p i l)) ((z.im - y0) / k)) / h,
    (quad (fun i => d0 (p i)) ((z.re - x0) / h) * lin 1 0 ((z.im - y0) / k) +
      quad (fun i => d1 (p i)) ((z.re - x0) / h) * lin 0 1 ((z.im - y0) / k)) / k⟩

/-- The biquadratic on `rect x0 y0 h k` with value `p i l` at the local node `(i/2, l/2)`. -/
def rectScalar (x0 y0 h k : ℝ) (p : Fin 3 → Fin 3 → ℝ) (z : ℂ) : ℝ :=
  ∑ l, quad (fun i => p i l) ((z.re - x0) / h) *
    quad (fun m => if m = l then 1 else 0) ((z.im - y0) / k)

theorem rectScalar_node (x0 y0 : ℝ) {h k : ℝ} (hh : h ≠ 0) (hk : k ≠ 0)
    (p : Fin 3 → Fin 3 → ℝ) (i l : Fin 3) :
    rectScalar x0 y0 h k p ⟨x0 + h * ((i : ℕ) / 2), y0 + k * ((l : ℕ) / 2)⟩ = p i l := by
  have ex : (x0 + h * ((i : ℕ) / 2) - x0) / h = (i : ℕ) / 2 := by field_simp; ring
  have ey : (y0 + k * ((l : ℕ) / 2) - y0) / k = (l : ℕ) / 2 := by field_simp; ring
  simp only [rectScalar, ex, ey]
  fin_cases i <;> fin_cases l <;> simp [Fin.sum_univ_three, quad, d0, d1] <;> ring

/-- `rectGrad` is the classical gradient of `rectScalar`. -/
theorem gradient_rectScalar (x0 y0 h k : ℝ) (p : Fin 3 → Fin 3 → ℝ) (z : ℂ) :
    gradient (rectScalar x0 y0 h k p) z = rectGrad x0 y0 h k p z := by
  let f (l : Fin 3) := fun x => quad (fun i => p i l) ((x - x0) / h)
  let g (l : Fin 3) := fun y => quad (fun m : Fin 3 => if m = l then (1 : ℝ) else 0) ((y - y0) / k)
  have hf (l : Fin 3) : ContDiff ℝ 1 (f l) := quad_affine_smooth _ _ _
  have hg (l : Fin 3) : ContDiff ℝ 1 (g l) := quad_affine_smooth _ _ _
  have ht (l : Fin 3) := PhysicalRT0.tensor_smooth (hf l) (hg l)
  have e : rectScalar x0 y0 h k p = fun z => (PhysicalRT0.tensor (f 0) (g 0) z +
      PhysicalRT0.tensor (f 1) (g 1) z) + PhysicalRT0.tensor (f 2) (g 2) z := by
    funext z
    simp only [rectScalar, Fin.sum_univ_three, PhysicalRT0.tensor, f, g]
  rw [e, gradient_add ((ht 0).add (ht 1)) (ht 2), gradient_add (ht 0) (ht 1),
    PhysicalRT0.tensor_gradient (hf 0) (hg 0), PhysicalRT0.tensor_gradient (hf 1) (hg 1),
    PhysicalRT0.tensor_gradient (hf 2) (hg 2)]
  simp only [f, g, (hasDerivAt_quad_affine _ _ _).deriv]
  apply Complex.ext <;> simp [rectGrad, quad, lin, d0, d1] <;> ring

private theorem rectGrad_continuous (x0 y0 h k : ℝ) (p : Fin 3 → Fin 3 → ℝ) :
    Continuous (rectGrad x0 y0 h k p) := by
  unfold rectGrad quad lin
  change Continuous (fun z => Complex.equivRealProdCLM.symm (_, _))
  fun_prop

/-- One rectangle contributes `((k/h) KM + (h/k) MK) / 90` to the squared gradient norm. -/
theorem rect_energy (x0 y0 h k : ℝ) (hh : 0 < h) (hk : 0 < k) (p : Fin 3 → Fin 3 → ℝ) :
    ∫ z in rect x0 y0 h k, dot (rectGrad x0 y0 h k p z) (rectGrad x0 y0 h k p z) =
      (k / h * km p + h / k * mk p) / 90 := by
  set A := fun l => d0 (fun i => p i l)
  set B := fun l => d1 (fun i => p i l)
  set A' := fun i => d0 (p i)
  set B' := fun i => d1 (p i)
  let sx := fun x : ℝ => (x - x0) / h
  let ty := fun y : ℝ => (y - y0) / k
  have hpt : (fun z => dot (rectGrad x0 y0 h k p z) (rectGrad x0 y0 h k p z)) = fun z =>
      ∑ i, ![1 / h ^ 2, 2 / h ^ 2, 1 / h ^ 2, 1 / k ^ 2, 2 / k ^ 2, 1 / k ^ 2] i *
        (![fun x => lin 1 0 (sx x) * lin 1 0 (sx x), fun x => lin 1 0 (sx x) * lin 0 1 (sx x),
            fun x => lin 0 1 (sx x) * lin 0 1 (sx x), fun x => quad A' (sx x) * quad A' (sx x),
            fun x => quad A' (sx x) * quad B' (sx x), fun x => quad B' (sx x) * quad B' (sx x)] i
            z.re *
          ![fun y => quad A (ty y) * quad A (ty y), fun y => quad A (ty y) * quad B (ty y),
            fun y => quad B (ty y) * quad B (ty y), fun y => lin 1 0 (ty y) * lin 1 0 (ty y),
            fun y => lin 1 0 (ty y) * lin 0 1 (ty y), fun y => lin 0 1 (ty y) * lin 0 1 (ty y)] i
            z.im) := by
    funext z
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      dot, rectGrad, sx, ty]
    ring
  rw [hpt, integral_rect_sum x0 y0 h k hh.le hk.le]
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      sx, ty, integral_lin_mul _ _ hh.ne', integral_lin_mul _ _ hk.ne',
      integral_quad_mul _ _ hh.ne', integral_quad_mul _ _ hk.ne']
    simp only [km, mk]
    field_simp
    ring
  · intro i
    fin_cases i <;> simp [sx, quad, lin] <;> fun_prop
  · intro i
    fin_cases i <;> simp [ty, quad, lin] <;> fun_prop

/-- One rectangle contributes `(k X(w, e; u) + h X(s, n; v)) / 36` to the load against the
affine field with end values `w, e` in x and `s, n` in y. -/
theorem rect_load (x0 y0 h k : ℝ) (hh : 0 < h) (hk : 0 < k) (p : Fin 3 → Fin 3 → ℝ)
    (w e s n : ℝ) :
    ∫ z in rect x0 y0 h k,
        dot ⟨lin w e ((z.re - x0) / h), lin s n ((z.im - y0) / k)⟩ (rectGrad x0 y0 h k p z) =
      (k * cross w e (rowMeans p) + h * cross s n (colMeans p)) / 36 := by
  set A := fun l => d0 (fun i => p i l)
  set B := fun l => d1 (fun i => p i l)
  set A' := fun i => d0 (p i)
  set B' := fun i => d1 (p i)
  let sx := fun x : ℝ => (x - x0) / h
  let ty := fun y : ℝ => (y - y0) / k
  have hpt : (fun z => dot ⟨lin w e ((z.re - x0) / h), lin s n ((z.im - y0) / k)⟩
      (rectGrad x0 y0 h k p z)) = fun z =>
      ∑ i, ![1 / h, 1 / h, 1 / k, 1 / k] i *
        (![fun x => lin w e (sx x) * lin 1 0 (sx x), fun x => lin w e (sx x) * lin 0 1 (sx x),
            fun x => quad A' (sx x), fun x => quad B' (sx x)] i z.re *
          ![fun y => quad A (ty y), fun y => quad B (ty y),
            fun y => lin s n (ty y) * lin 1 0 (ty y), fun y => lin s n (ty y) * lin 0 1 (ty y)] i
            z.im) := by
    funext z
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      dot, rectGrad, sx, ty]
    ring
  rw [hpt, integral_rect_sum x0 y0 h k hh.le hk.le]
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      sx, ty, integral_lin_mul _ _ hh.ne', integral_lin_mul _ _ hk.ne',
      integral_quad _ _ hh.ne', integral_quad _ _ hk.ne']
    simp only [cross, rowMeans, colMeans, A, B, A', B', d0, d1]
    field_simp
    ring
  · intro i
    fin_cases i <;> simp [sx, quad, lin] <;> fun_prop
  · intro i
    fin_cases i <;> simp [ty, quad, lin] <;> fun_prop

/-! ### Assembly on the five flux cells -/

/-- Rectangle `(a, b)` of the scalar grid. -/
def piece (a : Fin 3) (b : Fin 2) : Set ℂ := rect (xLo a) (yLo b) (xWidth a) (1/2)

private theorem xWidth_pos (a : Fin 3) : 0 < xWidth a := by
  fin_cases a <;> norm_num [xWidth]

private theorem xProfile_piece (a : Fin 3) {x : ℝ} (hx : x ∈ Ioc (xLo a) (xLo a + xWidth a))
    (u : Fin 7 → ℝ) : xProfile u x = xPiece u a x := by
  obtain ⟨h0, h1⟩ := hx
  fin_cases a <;> norm_num [xLo, xWidth] at h0 h1 <;> unfold xProfile <;> split_ifs <;>
    first | rfl | (exfalso; linarith)

private theorem xSlope_piece (a : Fin 3) {x : ℝ} (hx : x ∈ Ioc (xLo a) (xLo a + xWidth a))
    (u : Fin 7 → ℝ) : xSlope u x = xPieceSlope u a x := by
  obtain ⟨h0, h1⟩ := hx
  fin_cases a <;> norm_num [xLo, xWidth] at h0 h1 <;> unfold xSlope <;> split_ifs <;>
    first | rfl | (exfalso; linarith)

private theorem yProfile_piece (b : Fin 2) {y : ℝ} (hy : y ∈ Ioc (yLo b) (yLo b + 1/2))
    (w : Fin 5 → ℝ) : yProfile w y = yPiece w b y := by
  obtain ⟨h0, h1⟩ := hy
  fin_cases b <;> norm_num [yLo] at h0 h1 <;> unfold yProfile <;> split_ifs <;>
    first | rfl | (exfalso; linarith)

private theorem ySlope_piece (b : Fin 2) {y : ℝ} (hy : y ∈ Ioc (yLo b) (yLo b + 1/2))
    (w : Fin 5 → ℝ) : ySlope w y = yPieceSlope w b y := by
  obtain ⟨h0, h1⟩ := hy
  fin_cases b <;> norm_num [yLo] at h0 h1 <;> unfold ySlope <;> split_ifs <;>
    first | rfl | (exfalso; linarith)

/-- On each scalar rectangle the witness field is the gradient of the biquadratic with the
rectangle's nodal block. -/
theorem witnessGrad_piece (c : Fin 7 → Fin 5 → ℝ) (a : Fin 3) (b : Fin 2) {z : ℂ}
    (hz : z ∈ piece a b) :
    witnessGrad c z = rectGrad (xLo a) (yLo b) (xWidth a) (1/2) (block c a b) z := by
  obtain ⟨hx, hy⟩ := hz
  simp only [witnessGrad, tensorGrad, xProfile_piece a hx, xSlope_piece a hx,
    yProfile_piece b hy, ySlope_piece b hy]
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [Fin.sum_univ_five, xPieceSlope, xPiece, yPiece, yPieceSlope, xBlock, yBlock, xIdx,
      yIdx, yUnit, col, block, rectGrad, quad, lin, d0, d1, xLo, xWidth, yLo] <;>
    ring

private theorem interpolant_piece (c : Fin 7 → Fin 5 → ℝ) (a : Fin 3) (b : Fin 2) {z : ℂ}
    (hz : z ∈ piece a b) :
    interpolant c z = rectScalar (xLo a) (yLo b) (xWidth a) (1/2) (block c a b) z := by
  obtain ⟨hx, hy⟩ := hz
  simp only [interpolant, xProfile_piece a hx, yProfile_piece b hy]
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_five, Fin.sum_univ_three, xPiece, yPiece, xBlock, yBlock, xIdx, yIdx,
      yUnit, col, block, rectScalar, quad, d0, d1, xLo, xWidth, yLo]

/-- Inside each scalar rectangle `witnessGrad c` is the classical gradient of the scalar
`interpolant c`. -/
theorem gradient_interpolant (c : Fin 7 → Fin 5 → ℝ) (a : Fin 3) (b : Fin 2) {z : ℂ}
    (hz : z ∈ Ioo (xLo a) (xLo a + xWidth a) ×ℂ Ioo (yLo b) (yLo b + 1/2)) :
    gradient (interpolant c) z = witnessGrad c z := by
  have hev : interpolant c =ᶠ[nhds z]
      rectScalar (xLo a) (yLo b) (xWidth a) (1/2) (block c a b) := by
    filter_upwards [(isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hz] with w hw
    exact interpolant_piece c a b ⟨Ioo_subset_Ioc_self hw.1, Ioo_subset_Ioc_self hw.2⟩
  have hg : gradient (interpolant c) z =
      gradient (rectScalar (xLo a) (yLo b) (xWidth a) (1/2) (block c a b)) z := by
    simp only [gradient, hev.fderiv_eq]
  rw [hg, gradient_rectScalar,
    witnessGrad_piece c a b ⟨Ioo_subset_Ioc_self hz.1, Ioo_subset_Ioc_self hz.2⟩]

private theorem piece_measurable (a : Fin 3) (b : Fin 2) : MeasurableSet (piece a b) :=
  rect_measurable _ _ _ _

private theorem piece_disjoint : Disjoint (piece 0 0) (piece 0 1) :=
  Set.disjoint_left.mpr fun z h1 h2 => by
    have a := h1.2.2
    have b := h2.2.1
    norm_num [yLo] at a b
    linarith

/-- The coarse flux cell is the union of the two left scalar rectangles. -/
theorem cell_zero : (square 0).cell = piece 0 0 ∪ piece 0 1 := by
  ext z
  simp only [Square.cell, Square.right, Square.top, piece, rect, xLo, xWidth, yLo, square,
    Set.mem_union, Complex.mem_reProdIm, Set.mem_Ioc]
  norm_num
  constructor
  · rintro ⟨hx, hy0, hy1⟩
    by_cases h : z.im ≤ 1/2
    · exact Or.inl ⟨hx, hy0, h⟩
    · exact Or.inr ⟨hx, lt_of_not_ge h, by linarith⟩
  · rintro (⟨hx, hy0, hy1⟩ | ⟨hx, hy0, hy1⟩)
    · exact ⟨hx, hy0, by linarith⟩
    · exact ⟨hx, by linarith, by linarith⟩

theorem cell_one : (square 1).cell = piece 1 0 := rfl
theorem cell_two : (square 2).cell = piece 2 0 := rfl
theorem cell_three : (square 3).cell = piece 2 1 := rfl
theorem cell_four : (square 4).cell = piece 1 1 := rfl

private theorem sum_cells (f : Cell → ℝ) : ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

theorem brokenField_norm_sq (G : ℂ → ℂ) (hG : ∀ i, MemLp G 2 (volume.restrict (square i).cell)) :
    ‖brokenField G hG‖ ^ 2 = ∑ i, ∫ z in (square i).cell, dot (G z) (G z) := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [brokenField_ae G hG i] with z hz
  rw [hz]
  simp [dot, Complex.sq_norm, Complex.normSq_apply]

theorem faceField_inner_brokenField (p : Cell → Faces) (G : ℂ → ℂ)
    (hG : ∀ i, MemLp G 2 (volume.restrict (square i).cell)) :
    inner ℝ (faceField p) (brokenField G hG) =
      ∑ i, ∫ z in (square i).cell, dot ((p i).onSquare (square i) z) (G z) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [faceField, PiLp.toLp_apply]
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [RT0Representation.faceField_ae i (p i), brokenField_ae G hG i] with z h1 h2
  rw [h1, h2]
  simp [dot, Complex.inner, Complex.mul_re, mul_comm]

private theorem dot_continuous {F G : ℂ → ℂ} (hF : Continuous F) (hG : Continuous G) :
    Continuous fun z => dot (F z) (G z) := by
  unfold dot
  fun_prop

private theorem energy_piece (c : Fin 7 → Fin 5 → ℝ) (a : Fin 3) (b : Fin 2) :
    IntegrableOn (fun z => dot (witnessGrad c z) (witnessGrad c z)) (piece a b) ∧
    ∫ z in piece a b, dot (witnessGrad c z) (witnessGrad c z) =
      (xWeight a * km (block c a b) + yWeight a * mk (block c a b)) / 180 := by
  let g := fun z => dot (rectGrad (xLo a) (yLo b) (xWidth a) (1/2) (block c a b) z)
    (rectGrad (xLo a) (yLo b) (xWidth a) (1/2) (block c a b) z)
  have hg : Continuous g := dot_continuous (rectGrad_continuous _ _ _ _ _)
    (rectGrad_continuous _ _ _ _ _)
  have eq : EqOn (fun z => dot (witnessGrad c z) (witnessGrad c z)) g (piece a b) :=
    fun z hz => by simp only [g, witnessGrad_piece c a b hz]
  refine ⟨(rect_integrable hg).congr_fun eq.symm (piece_measurable a b), ?_⟩
  rw [setIntegral_congr_fun (piece_measurable a b) eq, piece,
    rect_energy _ _ _ _ (xWidth_pos a) (by norm_num)]
  fin_cases a <;> norm_num [xWidth, xWeight, yWeight] <;> ring

/-- The squared broken L² norm of the witness gradient is `E / 180`. -/
theorem witness_norm_sq (c : Fin 7 → Fin 5 → ℝ) : ‖witnessField c‖ ^ 2 = energyForm c / 180 := by
  rw [witnessField, brokenField_norm_sq, sum_cells, cell_zero,
    setIntegral_union piece_disjoint (piece_measurable 0 1) (energy_piece c 0 0).1
      (energy_piece c 0 1).1,
    cell_one, cell_two, cell_three, cell_four]
  simp only [(energy_piece c _ _).2, energyForm, Fin.sum_univ_three, Fin.sum_univ_two]
  ring

/-- On rectangle `(a, b)` the RT₀ field of its cell is affine in each local coordinate, with
y-end values `s′ / 2, n′ / 2` on the coarse halves and `s, n` on the fine cells. -/
private theorem face_piece (a : Fin 3) (b : Fin 2) (q : Faces) (z : ℂ) :
    q.onSquare (square (cellOf a b)) z =
      ⟨lin q.west q.east ((z.re - xLo a) / xWidth a),
        lin (southEnd a b q.south q.north / (2 * xWidth a))
          (northEnd a b q.south q.north / (2 * xWidth a)) ((z.im - yLo b) / (1/2))⟩ := by
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [Faces.onSquare, Faces.parent, PhysicalRT0.ParentRT0.eval, square, cellOf, southEnd,
      northEnd, lin, xLo, xWidth, yLo] <;>
    ring

private theorem load_piece (p : Cell → Faces) (c : Fin 7 → Fin 5 → ℝ) (a : Fin 3) (b : Fin 2)
    (i : Cell) (hi : cellOf a b = i) :
    IntegrableOn (fun z => dot ((p i).onSquare (square i) z) (witnessGrad c z)) (piece a b) ∧
    ∫ z in piece a b, dot ((p i).onSquare (square i) z) (witnessGrad c z) =
      (cross (p i).west (p i).east (rowMeans (block c a b)) +
        cross (southEnd a b (p i).south (p i).north) (northEnd a b (p i).south (p i).north)
          (colMeans (block c a b))) / 72 := by
  subst hi
  set q := p (cellOf a b)
  let g := fun z => dot ⟨lin q.west q.east ((z.re - xLo a) / xWidth a),
      lin (southEnd a b q.south q.north / (2 * xWidth a))
        (northEnd a b q.south q.north / (2 * xWidth a)) ((z.im - yLo b) / (1/2))⟩
    (rectGrad (xLo a) (yLo b) (xWidth a) (1/2) (block c a b) z)
  have hg : Continuous g := by
    refine dot_continuous ?_ (rectGrad_continuous _ _ _ _ _)
    unfold lin
    change Continuous (fun z => Complex.equivRealProdCLM.symm (_, _))
    fun_prop
  have eq : EqOn (fun z => dot (q.onSquare (square (cellOf a b)) z) (witnessGrad c z)) g
      (piece a b) := fun z hz => by
    simp only [g, witnessGrad_piece c a b hz, face_piece a b q z]
  refine ⟨(rect_integrable hg).congr_fun eq.symm (piece_measurable a b), ?_⟩
  rw [setIntegral_congr_fun (piece_measurable a b) eq, piece,
    rect_load _ _ _ _ (xWidth_pos a) (by norm_num)]
  have hw := (xWidth_pos a).ne'
  simp only [cross]
  field_simp
  ring

/-- The load numerator `L` of nodal values `c` against cellwise face values `p`. -/
def load (p : Cell → Faces) (c : Fin 7 → Fin 5 → ℝ) : ℝ :=
  loadForm (fun i => (p i).west) (fun i => (p i).east) (fun i => (p i).south)
    (fun i => (p i).north) c

/-- The pairing of any cellwise RT₀ field with the witness gradient is `L / 72`. -/
theorem witness_inner_eq (p : Cell → Faces) (c : Fin 7 → Fin 5 → ℝ) :
    inner ℝ (faceField p) (witnessField c) = load p c / 72 := by
  rw [witnessField, faceField_inner_brokenField, sum_cells, cell_zero,
    setIntegral_union piece_disjoint (piece_measurable 0 1) (load_piece p c 0 0 0 rfl).1
      (load_piece p c 0 1 0 rfl).1,
    cell_one, cell_two, cell_three, cell_four,
    (load_piece p c 0 0 0 rfl).2, (load_piece p c 0 1 0 rfl).2, (load_piece p c 1 0 1 rfl).2,
    (load_piece p c 2 0 2 rfl).2, (load_piece p c 2 1 3 rfl).2, (load_piece p c 1 1 4 rfl).2]
  simp only [load, loadForm, Fin.sum_univ_three, Fin.sum_univ_two,
    show cellOf 0 0 = 0 from rfl, show cellOf 0 1 = 0 from rfl, show cellOf 1 0 = 1 from rfl,
    show cellOf 2 0 = 2 from rfl, show cellOf 2 1 = 3 from rfl, show cellOf 1 1 = 4 from rfl]
  ring

/-- The same pairing for a difference of two face assignments. -/
theorem witness_inner_sub (p q : Cell → Faces) (c : Fin 7 → Fin 5 → ℝ) :
    inner ℝ (faceField p - faceField q) (witnessField c) =
      load (fun i => RT0Representation.faceSub (p i) (q i)) c / 72 := by
  rw [← faceField_sub, witness_inner_eq]

/-- The completed-square score of the witness is `(5L − E) / 180`. -/
theorem witness_dual_eq (p : Cell → Faces) (c : Fin 7 → Fin 5 → ℝ) :
    FiniteComparison.dualLower (faceField p) (witnessField c) =
      scoreForm (fun i => (p i).west) (fun i => (p i).east) (fun i => (p i).south)
        (fun i => (p i).north) c / 180 := by
  rw [FiniteComparison.dualLower, witness_inner_eq, witness_norm_sq, scoreForm]
  unfold load
  ring

/-- The score in the integer-word normalization: face and nodal words over a common
denominator `D`. -/
theorem witness_dual_words (D : ℝ) (W E S N : Cell → ℤ) (n : Fin 7 → Fin 5 → ℤ) :
    FiniteComparison.dualLower (faceField fun i => ⟨W i / D, E i / D, S i / D, N i / D⟩)
        (witnessField fun i j => n i j / D) =
      ((scoreForm W E S N n : ℤ) : ℝ) / (180 * D ^ 2) := by
  have hm := map_scoreForm (Int.castRingHom ℝ) W E S N n
  simp only [eq_intCast] at hm
  rw [witness_dual_eq, hm]
  dsimp only
  simp only [scoreForm, loadForm_div, energyForm_div]
  ring

end
end Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0WeakWitness
