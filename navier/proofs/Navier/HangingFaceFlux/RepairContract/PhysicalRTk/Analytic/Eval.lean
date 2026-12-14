import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Green
import Navier.HangingFaceFlux.RepairContract.RectangularSweep.RT0Weak.Pairing
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic.CellGreen

/-! Evaluation of padded order-k coefficient vectors into the broken L² space of the five
physical cells. Sweep cell `i` (`C0, K00, K10, K11, K01`) carries the `PhysicalRTk` cell `rk i`;
component `c` is `Σ_{a,b ≤ k+1} fc ξ (rk i) c a b XᵃYᵇ` in the reference coordinates of the cell,
physical values, no Piola map (`cellField`). `evalRTk k ξ` is the family of its L² classes.
Its pairing with the gradient field of a `C¹` scalar is the sum of the cell integrals
(`inner_gradientField_evalRTk`). The classical divergence of `cellField` is the polynomial with the
coefficients `divC` of the divergence rows (`planarDivergence_cellField`), and its side traces are
the trace sums of the coefficients (`fieldPoly_one_X`, `fieldPoly_zero_X`, `fieldPoly_one_Y`,
`fieldPoly_zero_Y`). -/

open MeasureTheory Set Finset

namespace Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic

open RectangularSweep (Cell Broken)
open RectangularSweep.Reflection (V square)
open FrozenTrace (Square gradient dot verticalIntegral horizontalIntegral)

noncomputable section

/-- The `PhysicalRTk` index of each sweep cell: `C0, K00, K10, K11, K01`. -/
def rk : Cell → ℕ := ![0, 1, 3, 4, 2]

theorem rk_lt (i : Cell) : rk i < 5 := by fin_cases i <;> decide

theorem side_hx (i : Cell) : (square i).side = (five.hx (rk i) : ℝ) := by
  fin_cases i <;> norm_num [square, rk, Mesh.hx, five]

theorem side_hy (i : Cell) : (square i).side = (five.hy (rk i) : ℝ) := by
  fin_cases i <;> norm_num [square, rk, Mesh.hy, five]

/-- Reference abscissa of cell `i`. -/
def locX (i : Cell) (z : ℂ) : ℝ := (z.re - (square i).left) / (square i).side

/-- Reference ordinate of cell `i`. -/
def locY (i : Cell) (z : ℂ) : ℝ := (z.im - (square i).bottom) / (square i).side

/-- Component `c` of `PhysicalRTk` cell `r` at reference coordinates `(X, Y)`. -/
def fieldPoly (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (r c : ℕ) (X Y : ℝ) : ℝ :=
  ∑ a ∈ range (k + 2), ∑ b ∈ range (k + 2), (fc ξ r c a b : ℝ) * X ^ a * Y ^ b

/-- Out of range (`r ≥ 5` or `c ≥ 2`) `fieldPoly` is zero. -/
theorem fieldPoly_of_not_lt (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) {r c : ℕ}
    (h : ¬ (r < 5 ∧ c < 2)) (X Y : ℝ) : fieldPoly k ξ r c X Y = 0 := by
  have hz : ∀ a b, fc ξ r c a b = 0 := fun a b =>
    fc_eq_zero ξ r c a b fun h' => h ⟨h'.1, h'.2.1⟩
  simp [fieldPoly, hz]

/-- The polynomial field on sweep cell `i`. -/
def cellField (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (i : Cell) (z : ℂ) : ℂ :=
  ⟨fieldPoly k ξ (rk i) 0 (locX i z) (locY i z), fieldPoly k ξ (rk i) 1 (locX i z) (locY i z)⟩

theorem contDiff_fieldPoly_loc (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (r c : ℕ) (i : Cell) :
    ContDiff ℝ ⊤ (fun z : ℂ => fieldPoly k ξ r c (locX i z) (locY i z)) := by
  have hx : ContDiff ℝ ⊤ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have hy : ContDiff ℝ ⊤ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  unfold fieldPoly locX locY
  fun_prop

theorem contDiff_cellField (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (i : Cell) :
    ContDiff ℝ 1 (cellField k ξ i) := by
  have h0 : ContDiff ℝ 1 (fun z : ℂ => fieldPoly k ξ (rk i) 0 (locX i z) (locY i z)) :=
    (contDiff_fieldPoly_loc k ξ (rk i) 0 i).of_le le_top
  have h1 : ContDiff ℝ 1 (fun z : ℂ => fieldPoly k ξ (rk i) 1 (locX i z) (locY i z)) :=
    (contDiff_fieldPoly_loc k ξ (rk i) 1 i).of_le le_top
  change ContDiff ℝ 1 (fun z => Complex.equivRealProdCLM.symm
    (fieldPoly k ξ (rk i) 0 (locX i z) (locY i z), fieldPoly k ξ (rk i) 1 (locX i z) (locY i z)))
  fun_prop

theorem continuous_cellField (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (i : Cell) :
    Continuous (cellField k ξ i) := (contDiff_cellField k ξ i).continuous

theorem memLp_cellField (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (i : Cell) :
    MemLp (cellField k ξ i) 2 (volume.restrict (square i).cell) :=
  (memLp_two_iff_integrable_sq_norm (continuous_cellField k ξ i).aestronglyMeasurable).2
    ((square i).integrable_cell ((continuous_cellField k ξ i).norm.pow 2).continuousOn)

/-- The L² classes of the five cell fields. -/
def evalRTk (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) : Broken V :=
  WithLp.toLp 2 fun i => (memLp_cellField k ξ i).toLp (cellField k ξ i)

theorem evalRTk_ae (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (i : Cell) :
    (evalRTk k ξ i : ℂ → ℂ) =ᵐ[volume.restrict (square i).cell] cellField k ξ i :=
  (memLp_cellField k ξ i).coeFn_toLp

/-- The pairing with the gradient field of a `C¹` scalar is the sum of the cell integrals. -/
theorem inner_gradientField_evalRTk (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ) :
    inner ℝ (RectangularSweep.RT0Weak.gradientField φ hφ) (evalRTk k ξ) =
      ∑ i, ∫ z in (square i).cell, dot (gradient φ z) (cellField k ξ i z) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [RectangularSweep.RT0Weak.gradientField_ae φ hφ i, evalRTk_ae k ξ i] with z hg hp
  rw [hg, hp]
  simp [dot, Complex.inner, Complex.mul_re, mul_comm]

/-! ### Traces -/

theorem locX_left (i : Cell) (y : ℝ) : locX i ⟨(square i).left, y⟩ = 0 := by
  simp [locX]

theorem locX_right (i : Cell) (y : ℝ) : locX i ⟨(square i).right, y⟩ = 1 := by
  simp [locX, Square.right, (square i).side_pos.ne']

theorem locY_bottom (i : Cell) (x : ℝ) : locY i ⟨x, (square i).bottom⟩ = 0 := by
  simp [locY]

theorem locY_top (i : Cell) (x : ℝ) : locY i ⟨x, (square i).top⟩ = 1 := by
  simp [locY, Square.top, (square i).side_pos.ne']

theorem fieldPoly_one_X (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (r c : ℕ)
    (Y : ℝ) : fieldPoly k ξ r c 1 Y =
      ∑ b ∈ range (k + 2), (∑ a ∈ range (k + 2), (fc ξ r c a b : ℝ)) * Y ^ b := by
  simp only [fieldPoly, one_pow, mul_one]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]

theorem fieldPoly_zero_X (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (r c : ℕ)
    (Y : ℝ) : fieldPoly k ξ r c 0 Y = ∑ b ∈ range (k + 2), (fc ξ r c 0 b : ℝ) * Y ^ b := by
  simp only [fieldPoly]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro a _ ha
    simp [zero_pow ha]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

theorem fieldPoly_one_Y (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (r c : ℕ)
    (X : ℝ) : fieldPoly k ξ r c X 1 =
      ∑ a ∈ range (k + 2), (∑ b ∈ range (k + 2), (fc ξ r c a b : ℝ)) * X ^ a := by
  simp only [fieldPoly, one_pow, mul_one]
  exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]

theorem fieldPoly_zero_Y (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (r c : ℕ)
    (X : ℝ) : fieldPoly k ξ r c X 0 = ∑ a ∈ range (k + 2), (fc ξ r c a 0 : ℝ) * X ^ a := by
  simp only [fieldPoly]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb
    simp [zero_pow hb]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

/-! ### Divergence -/

/-- `∂_X` of `fieldPoly`. -/
private def dXPoly (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (r c : ℕ) (X Y : ℝ) : ℝ :=
  ∑ a ∈ range (k + 2), ∑ b ∈ range (k + 2), (fc ξ r c a b : ℝ) * ((a : ℝ) * X ^ (a - 1)) * Y ^ b

/-- `∂_Y` of `fieldPoly`. -/
private def dYPoly (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (r c : ℕ) (X Y : ℝ) : ℝ :=
  ∑ a ∈ range (k + 2), ∑ b ∈ range (k + 2), (fc ξ r c a b : ℝ) * X ^ a * ((b : ℝ) * Y ^ (b - 1))

/-- The divergence polynomial of cell `r`, with the coefficients `divC` of the divergence rows. -/
def divPoly (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (r : ℕ) (X Y : ℝ) : ℝ :=
  ∑ a ∈ range (k + 2), ∑ b ∈ range (k + 2),
    (divC (five.hx r) (five.hy r) (fun a b => fc ξ r 0 a b) (fun a b => fc ξ r 1 a b) a b : ℝ) *
      X ^ a * Y ^ b

private theorem hasDerivAt_fieldPoly_X (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (r c : ℕ) (X0 Y0 h : ℝ) :
    HasDerivAt (fun t : ℝ => fieldPoly k ξ r c (X0 + t / h) Y0) (dXPoly k ξ r c X0 Y0 / h) 0 := by
  unfold fieldPoly dXPoly
  rw [Finset.sum_div]
  apply HasDerivAt.fun_sum
  intro a _
  rw [Finset.sum_div]
  apply HasDerivAt.fun_sum
  intro b _
  have h1 : HasDerivAt (fun t : ℝ => X0 + t / h) (1 / h) 0 :=
    ((hasDerivAt_id' 0).div_const h).const_add X0
  refine (((h1.fun_pow a).const_mul (fc ξ r c a b : ℝ)).mul_const (Y0 ^ b)).congr_deriv ?_
  simp only [zero_div, add_zero]
  ring

private theorem hasDerivAt_fieldPoly_Y (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (r c : ℕ) (X0 Y0 h : ℝ) :
    HasDerivAt (fun t : ℝ => fieldPoly k ξ r c X0 (Y0 + t / h)) (dYPoly k ξ r c X0 Y0 / h) 0 := by
  unfold fieldPoly dYPoly
  rw [Finset.sum_div]
  apply HasDerivAt.fun_sum
  intro a _
  rw [Finset.sum_div]
  apply HasDerivAt.fun_sum
  intro b _
  have h1 : HasDerivAt (fun t : ℝ => Y0 + t / h) (1 / h) 0 :=
    ((hasDerivAt_id' 0).div_const h).const_add Y0
  refine ((h1.fun_pow b).const_mul ((fc ξ r c a b : ℝ) * X0 ^ a)).congr_deriv ?_
  simp only [zero_div, add_zero]
  ring

private theorem fderiv_cellField_re (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (i : Cell)
    (z : ℂ) : (fderiv ℝ (cellField k ξ i) z 1).re =
      dXPoly k ξ (rk i) 0 (locX i z) (locY i z) / (square i).side := by
  have hF : HasFDerivAt (cellField k ξ i) (fderiv ℝ (cellField k ξ i) z)
      ((fun t : ℝ => z + (t : ℂ)) 0) := by
    simpa using ((contDiff_cellField k ξ i).differentiable one_ne_zero z).hasFDerivAt
  have hγ : HasDerivAt (fun t : ℝ => z + (t : ℂ)) 1 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hF.comp_hasDerivAt (0 : ℝ) hγ)
  have hp := hasDerivAt_fieldPoly_X k ξ (rk i) 0 (locX i z) (locY i z) (square i).side
  have heq : (Complex.reCLM ∘ (cellField k ξ i ∘ fun t : ℝ => z + (t : ℂ))) =
      fun t => fieldPoly k ξ (rk i) 0 (locX i z + t / (square i).side) (locY i z) := by
    funext t
    simp only [Function.comp, Complex.reCLM_apply, cellField, locX, locY, Complex.add_re,
      Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
    congr 1
    ring
  rw [heq] at hre
  simpa using hre.unique hp

private theorem fderiv_cellField_im (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (i : Cell)
    (z : ℂ) : (fderiv ℝ (cellField k ξ i) z Complex.I).im =
      dYPoly k ξ (rk i) 1 (locX i z) (locY i z) / (square i).side := by
  have hF : HasFDerivAt (cellField k ξ i) (fderiv ℝ (cellField k ξ i) z)
      ((fun t : ℝ => z + (t : ℂ) * Complex.I) 0) := by
    simpa using ((contDiff_cellField k ξ i).differentiable one_ne_zero z).hasFDerivAt
  have hγ : HasDerivAt (fun t : ℝ => z + (t : ℂ) * Complex.I) Complex.I 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).const_add z
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hF.comp_hasDerivAt (0 : ℝ) hγ)
  have hp := hasDerivAt_fieldPoly_Y k ξ (rk i) 1 (locX i z) (locY i z) (square i).side
  have heq : (Complex.imCLM ∘ (cellField k ξ i ∘ fun t : ℝ => z + (t : ℂ) * Complex.I)) =
      fun t => fieldPoly k ξ (rk i) 1 (locX i z) (locY i z + t / (square i).side) := by
    funext t
    simp only [Function.comp, Complex.imCLM_apply, cellField, locX, locY, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    congr 1
    ring
  rw [heq] at him
  simpa using him.unique hp

private theorem dX_shift (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (r : ℕ)
    (X Y : ℝ) :
    dXPoly k ξ r 0 X Y = ∑ a ∈ range (k + 2), ∑ b ∈ range (k + 2),
      ((a : ℝ) + 1) * (fc ξ r 0 (a + 1) b : ℝ) * X ^ a * Y ^ b := by
  set T : ℕ → ℝ := fun a => ∑ b ∈ range (k + 2),
    (fc ξ r 0 a b : ℝ) * ((a : ℝ) * X ^ (a - 1)) * Y ^ b with hT
  set S : ℕ → ℝ := fun a => ∑ b ∈ range (k + 2),
    ((a : ℝ) + 1) * (fc ξ r 0 (a + 1) b : ℝ) * X ^ a * Y ^ b with hS
  have hT0 : T 0 = 0 := by simp [hT]
  have hS1 : S (k + 1) = 0 := by
    have htop : ∀ b, fc ξ r 0 (k + 1 + 1) b = 0 := fun b =>
      fc_eq_zero ξ r 0 (k + 1 + 1) b (by omega)
    simp [hS, htop]
  have hTS : ∀ a, T (a + 1) = S a := by
    intro a
    simp only [hT, hS]
    refine Finset.sum_congr rfl fun b _ => ?_
    push_cast
    ring
  calc dXPoly k ξ r 0 X Y = ∑ a ∈ range (k + 1 + 1), T a := rfl
    _ = ∑ a ∈ range (k + 1), T (a + 1) + T 0 := Finset.sum_range_succ' _ _
    _ = ∑ a ∈ range (k + 1), S a + S (k + 1) := by
        rw [hT0, hS1, add_zero, add_zero]
        exact Finset.sum_congr rfl fun a _ => hTS a
    _ = ∑ a ∈ range (k + 2), S a := (Finset.sum_range_succ _ _).symm

private theorem dY_shift (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (r : ℕ)
    (X Y : ℝ) :
    dYPoly k ξ r 1 X Y = ∑ a ∈ range (k + 2), ∑ b ∈ range (k + 2),
      ((b : ℝ) + 1) * (fc ξ r 1 a (b + 1) : ℝ) * X ^ a * Y ^ b := by
  unfold dYPoly
  refine Finset.sum_congr rfl fun a _ => ?_
  set T : ℕ → ℝ := fun b => (fc ξ r 1 a b : ℝ) * X ^ a * ((b : ℝ) * Y ^ (b - 1)) with hT
  set S : ℕ → ℝ := fun b => ((b : ℝ) + 1) * (fc ξ r 1 a (b + 1) : ℝ) * X ^ a * Y ^ b with hS
  have hT0 : T 0 = 0 := by simp [hT]
  have hS1 : S (k + 1) = 0 := by
    have htop : fc ξ r 1 a (k + 1 + 1) = 0 := fc_eq_zero ξ r 1 a (k + 1 + 1) (by omega)
    simp [hS, htop]
  have hTS : ∀ b, T (b + 1) = S b := by
    intro b
    simp only [hT, hS]
    push_cast
    ring
  calc ∑ b ∈ range (k + 2), T b = ∑ b ∈ range (k + 1 + 1), T b := rfl
    _ = ∑ b ∈ range (k + 1), T (b + 1) + T 0 := Finset.sum_range_succ' _ _
    _ = ∑ b ∈ range (k + 1), S b + S (k + 1) := by
        rw [hT0, hS1, add_zero, add_zero]
        exact Finset.sum_congr rfl fun b _ => hTS b
    _ = ∑ b ∈ range (k + 2), S b := (Finset.sum_range_succ _ _).symm

/-- The partial-derivative sum with physical scaling is the divergence polynomial. -/
private theorem dPoly_eq_divPoly (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (r : ℕ)
    (h : ℝ) (hh : h ≠ 0) (hx : h = (five.hx r : ℝ)) (hy : h = (five.hy r : ℝ))
    (X Y : ℝ) : dXPoly k ξ r 0 X Y / h + dYPoly k ξ r 1 X Y / h = divPoly k ξ r X Y := by
  rw [dX_shift k ξ r, dY_shift k ξ r, ← add_div, ← Finset.sum_add_distrib, Finset.sum_div]
  unfold divPoly
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [divC]
  push_cast
  rw [← hx, ← hy]
  field_simp

/-- Out of range (`r ≥ 5`) `divPoly` is zero. -/
theorem divPoly_of_not_lt (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) {r : ℕ}
    (h : ¬ r < 5) (X Y : ℝ) : divPoly k ξ r X Y = 0 := by
  have hz : ∀ c a b, fc ξ r c a b = 0 := fun c a b => fc_eq_zero ξ r c a b fun h' => h h'.1
  simp [divPoly, divC, hz]

/-- The classical divergence of a cell field is its divergence polynomial. -/
theorem planarDivergence_cellField (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (i : Cell) (z : ℂ) :
    planarDivergence (cellField k ξ i) z = divPoly k ξ (rk i) (locX i z) (locY i z) := by
  rw [planarDivergence, fderiv_cellField_re, fderiv_cellField_im]
  exact dPoly_eq_divPoly k ξ (rk i) _ (square i).side_pos.ne' (side_hx i) (side_hy i) _ _

end

end Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic
