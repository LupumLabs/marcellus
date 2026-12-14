import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic.Gradient

/-! The gradient converse on the five-cell patch, at every order `k`.

`orthogonal_iff_gradientKernel`: for every `k` and every `ξ ∈ rtSpace five k`, `evalRTk k ξ` lies
in `RT0Weak.weakKernelᗮ` if and only if `ξ ∈ gradientKernel k`: zero cell curls and zero tangential
jumps, tied on the two hanging halves. `gradientKernel_iff` states the same with `rtSpace five k`
on the right. So the coefficient model `gradientKernel k` is the set of fields of
`rtSpace five k` whose evaluation lies in the orthogonal complement of the weak kernel, which is
the norm closure of the gradient fields of globally `C¹` scalars in `RectangularSweep.Broken V`.

Weak kernel to rows (`gradientKernel_of_orthogonal`). The curl `rotField ψ` of a tensor test
`ψ = f(x) g(y)` with `f 0 = f 2 = 0` and `g 0 = g 1 = 0` lies in the weak kernel, by Fubini and
one-dimensional integration by parts on the patch. Its pairing with `evalRTk k ξ` is the pairing
of the gradient field of `ψ` with `evalRTk k (rot90 k ξ)` (`inner_rotField_evalRTk`). The cell
tests and the six interior segment tests of the flux converse then detect the divergence rows of
`rot90 k ξ`, minus the curl rows of `ξ`, and its interior normal rows, the tangential rows of `ξ`
(`rowValue_curl_rot90`, `rowValue_vtrace_rot90`, `rowValue_htrace_rot90`).

Rows to weak kernel (`orthogonal_of_gradientRowKernel`). For `ξ ∈ gradientRowKernel k`, which has
no padding rows, cell potentials of degree `k + 2` with constant shifts glue to a scalar of
`ker continuityMatrix (k + 2)` whose broken gradient is `evalRTk k ξ`, and gradient conformity
(`six_gradient_mem_orthogonal`) concludes.

Controls: `orthogonal_iff_needs_rtSpace` (`xyField`, the field `(y, x)` in cell coordinates at
`k = 0`, satisfies every gradient row and its evaluation lies in `RT0Weak.weakKernelᗮ`, outside
`rtSpace five 0`); `tangential_rows_per_half`
(the field `(0, ±1)` on the fine cells has zero whole-edge tangential moment of degree `0` on
`x = 1` but fails the tied rows, and its evaluation lies outside `RT0Weak.weakKernelᗮ`). -/

open MeasureTheory Set Finset Matrix Filter
open scoped Topology

namespace Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic

open RectangularSweep (Cell Broken)
open RectangularSweep.Reflection (V square)
open FrozenTrace (Square gradient dot)

noncomputable section

/-! ### The quarter turn of a padded field -/

/-- The quarter turn `(u, w) ↦ (-w, u)` of a padded coefficient vector. -/
def rot90 (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) :
    Fin (fieldSize five.rects.length k) → ℚ :=
  fun j => match decodeField k j.val with
    | (r, c, a, b) => if c = 0 then -fc ξ r 1 a b else fc ξ r 0 a b

variable {k : ℕ} {ξ : Fin (fieldSize five.rects.length k) → ℚ}

theorem fc_rot90_zero (r a b : ℕ) : fc (rot90 k ξ) r 0 a b = -fc ξ r 1 a b := by
  by_cases h : r < 5 ∧ 0 < 2 ∧ a < k + 2 ∧ b < k + 2
  · simp only [fc, dif_pos h, rot90, decodeField_encode k r 0 a b h.2.1 h.2.2.1 h.2.2.2,
      if_true, dif_pos (show r < 5 ∧ 1 < 2 ∧ a < k + 2 ∧ b < k + 2 from
        ⟨h.1, by norm_num, h.2.2⟩)]
  · rw [fc_eq_zero _ _ _ _ _ h, fc_eq_zero _ _ _ _ _ (by omega), neg_zero]

theorem fc_rot90_one (r a b : ℕ) : fc (rot90 k ξ) r 1 a b = fc ξ r 0 a b := by
  by_cases h : r < 5 ∧ 1 < 2 ∧ a < k + 2 ∧ b < k + 2
  · simp only [fc, dif_pos h, rot90, decodeField_encode k r 1 a b h.2.1 h.2.2.1 h.2.2.2,
      one_ne_zero, if_false, dif_pos (show r < 5 ∧ 0 < 2 ∧ a < k + 2 ∧ b < k + 2 from
        ⟨h.1, by norm_num, h.2.2⟩)]
  · rw [fc_eq_zero _ _ _ _ _ h, fc_eq_zero _ _ _ _ _ (by omega)]

theorem cellField_rot90 (i : Cell) (z : ℂ) :
    cellField k (rot90 k ξ) i z = ⟨-(cellField k ξ i z).im, (cellField k ξ i z).re⟩ := by
  simp only [cellField, fieldPoly, fc_rot90_zero, fc_rot90_one, Rat.cast_neg, neg_mul,
    Finset.sum_neg_distrib]

private theorem sum_two (f : ℕ → ℚ) : ∑ c ∈ range 2, f c = f 0 + f 1 := by
  simp [Finset.sum_range_succ]

private theorem rowValue_rot90 (row : Row) : rowValue five k row (rot90 k ξ) =
    ∑ r ∈ range 5, ∑ a ∈ range (k + 2), ∑ b ∈ range (k + 2),
      (row.entry five r 1 a b * fc ξ r 0 a b - row.entry five r 0 a b * fc ξ r 1 a b) := by
  rw [rowValue_eq_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sum_two, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [fc_rot90_zero, fc_rot90_one]
  ring

private theorem rowValue_split (row : Row) : rowValue five k row ξ =
    ∑ r ∈ range 5, ∑ a ∈ range (k + 2), ∑ b ∈ range (k + 2),
      (row.entry five r 0 a b * fc ξ r 0 a b + row.entry five r 1 a b * fc ξ r 1 a b) := by
  rw [rowValue_eq_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sum_two, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]

/-- A curl row of `ξ` is minus the divergence row of `rot90 k ξ`. -/
theorem rowValue_curl_rot90 (r a b : ℕ) :
    rowValue five k (.curl r a b) ξ = -rowValue five k (.div r a b) (rot90 k ξ) := by
  rw [rowValue_split, rowValue_rot90, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b' _ => ?_
  simp only [Row.entry]
  split_ifs <;> simp_all

/-- A tangential row of `ξ` on a vertical face is minus the normal row of `rot90 k ξ`. -/
theorem rowValue_vtrace_rot90 (L R : ℕ) (half : Option ℕ) (m : ℕ) :
    rowValue five k (.vtrace L R half 1 m) ξ =
      -rowValue five k (.vtrace L R half 0 m) (rot90 k ξ) := by
  rw [rowValue_split, rowValue_rot90, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b' _ => ?_
  simp only [Row.entry]
  simp

/-- A tangential row of `ξ` on a horizontal face is the normal row of `rot90 k ξ`. -/
theorem rowValue_htrace_rot90 (B A m : ℕ) :
    rowValue five k (.htrace B A 0 m) ξ = rowValue five k (.htrace B A 1 m) (rot90 k ξ) := by
  rw [rowValue_split, rowValue_rot90]
  refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun a' _ =>
    Finset.sum_congr rfl fun b' _ => ?_
  simp only [Row.entry]
  simp

/-! ### Curls of scalars -/

/-- The curl `(∂_y ψ, -∂_x ψ)` of a scalar, from its gradient. -/
def rotOf (ψ : ℂ → ℝ) (z : ℂ) : ℂ := ⟨(gradient ψ z).im, -(gradient ψ z).re⟩

theorem continuous_rotOf {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 1 ψ) : Continuous (rotOf ψ) := by
  have h := PhysicalRT0.gradient_cont hψ
  change Continuous fun z => Complex.equivRealProdCLM.symm ((gradient ψ z).im, -(gradient ψ z).re)
  fun_prop

theorem memLp_rotOf {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 1 ψ) (i : Cell) :
    MemLp (rotOf ψ) 2 (volume.restrict (square i).cell) :=
  (memLp_two_iff_integrable_sq_norm (continuous_rotOf hψ).aestronglyMeasurable).2
    ((square i).integrable_cell ((continuous_rotOf hψ).norm.pow 2).continuousOn)

/-- The L² classes of the curl of a `C¹` scalar on the five cells. -/
def rotField (ψ : ℂ → ℝ) (hψ : ContDiff ℝ 1 ψ) : Broken V :=
  WithLp.toLp 2 fun i => (memLp_rotOf hψ i).toLp (rotOf ψ)

/-- The pairing of the curl of `ψ` with `evalRTk k ξ` is the pairing of the gradient of `ψ` with
`evalRTk k (rot90 k ξ)`. -/
theorem inner_rotField_evalRTk (ψ : ℂ → ℝ) (hψ : ContDiff ℝ 1 ψ) :
    inner ℝ (rotField ψ hψ) (evalRTk k ξ) =
      inner ℝ (RectangularSweep.RT0Weak.gradientField ψ hψ) (evalRTk k (rot90 k ξ)) := by
  rw [inner_gradientField_evalRTk, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(memLp_rotOf hψ i).coeFn_toLp, evalRTk_ae k ξ i] with z h1 h2
  simp only [rotField, PiLp.toLp_apply]
  rw [h1, h2, cellField_rot90]
  simp only [rotOf, dot, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-! ### Curls of tensor tests are in the weak kernel -/

/-- The open patch `(0, 2] × (0, 1]` as a union of the five half-open cells. -/
private def patchSet : Set ℂ := Ioc (0 : ℝ) 2 ×ℂ Ioc (0 : ℝ) 1

private theorem cells_union : (⋃ i ∈ (Finset.univ : Finset Cell), (square i).cell) = patchSet := by
  ext z
  simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, patchSet, Square.cell,
    Complex.mem_reProdIm, Set.mem_Ioc]
  constructor
  · rintro ⟨i, ⟨hx0, hx1⟩, hy0, hy1⟩
    fin_cases i <;> simp [RectangularSweep.Reflection.square, Square.right, Square.top]
      at hx0 hx1 hy0 hy1 <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨hx0, hx1⟩, hy0, hy1⟩
    by_cases a1 : z.re ≤ 1
    · refine ⟨0, ?_⟩
      simp [RectangularSweep.Reflection.square, Square.right, Square.top]
      exact ⟨⟨hx0, a1⟩, hy0, hy1⟩
    by_cases a2 : z.re ≤ 3 / 2 <;> by_cases b1 : z.im ≤ 1 / 2
    · refine ⟨1, ?_⟩
      simp [RectangularSweep.Reflection.square, Square.right, Square.top]
      exact ⟨⟨lt_of_not_ge a1, by linarith⟩, hy0, by linarith⟩
    · refine ⟨4, ?_⟩
      simp [RectangularSweep.Reflection.square, Square.right, Square.top]
      exact ⟨⟨lt_of_not_ge a1, by linarith⟩, by have := not_le.mp b1; linarith, by linarith⟩
    · refine ⟨2, ?_⟩
      simp [RectangularSweep.Reflection.square, Square.right, Square.top]
      exact ⟨⟨lt_of_not_ge a2, by linarith⟩, hy0, by linarith⟩
    · refine ⟨3, ?_⟩
      simp [RectangularSweep.Reflection.square, Square.right, Square.top]
      exact ⟨⟨lt_of_not_ge a2, by linarith⟩, by have := not_le.mp b1; linarith, by linarith⟩

private theorem cell_disjoint {i j : Cell} (hij : i ≠ j) :
    Disjoint (square i).cell (square j).cell := by
  rw [Set.disjoint_left]
  rintro z ⟨⟨x0, x1⟩, y0, y1⟩ ⟨⟨x0', x1'⟩, y0', y1'⟩
  have h := cellApart_of_ne i j hij
  obtain ⟨hl, hb, hs⟩ := square_data i
  obtain ⟨hl', hb', hs'⟩ := square_data j
  simp only [Square.right, Square.top, hl, hb, hs, hl', hb', hs'] at x0 x1 y0 y1 x0' x1' y0' y1'
  unfold CellApart Disj at h
  rcases h with (h | h) | (h | h)
  · have : ((cellLeft j : ℚ) : ℝ) + cellSide j ≤ cellLeft i := by exact_mod_cast h
    linarith
  · have : ((cellLeft i : ℚ) : ℝ) + cellSide i ≤ cellLeft j := by exact_mod_cast h
    linarith
  · have : ((cellBottom j : ℚ) : ℝ) + cellSide j ≤ cellBottom i := by exact_mod_cast h
    linarith
  · have : ((cellBottom i : ℚ) : ℝ) + cellSide i ≤ cellBottom j := by exact_mod_cast h
    linarith

private theorem cell_measurable' (i : Cell) : MeasurableSet (square i).cell :=
  (measurableSet_Ioc.prod measurableSet_Ioc).preimage Complex.measurableEquivRealProd.measurable

private theorem sum_cells_eq_patch {K : ℂ → ℝ} (hK : Continuous K) :
    ∑ i, ∫ z in (square i).cell, K z = ∫ z in patchSet, K z := by
  rw [← cells_union, MeasureTheory.integral_biUnion_finset _
    (fun i _ => cell_measurable' i) (fun i _ j _ hij => cell_disjoint hij)
    (fun i _ => (square i).integrable_cell hK.continuousOn)]

private theorem integrableOn_patch {K : ℂ → ℝ} (hK : Continuous K) :
    IntegrableOn (fun p : ℝ × ℝ => K ⟨p.1, p.2⟩) (Ioc (0 : ℝ) 2 ×ˢ Ioc (0 : ℝ) 1) := by
  have hc : Continuous fun p : ℝ × ℝ => K ⟨p.1, p.2⟩ :=
    hK.comp (Complex.equivRealProdCLM.symm.continuous)
  exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private theorem integrableOn_patchSet {K : ℂ → ℝ} (hK : Continuous K) :
    IntegrableOn K patchSet :=
  (hK.continuousOn.integrableOn_compact (isCompact_Icc.reProdIm isCompact_Icc)).mono_set
    fun _ hz => ⟨Ioc_subset_Icc_self hz.1, Ioc_subset_Icc_self hz.2⟩

private theorem fubini_patch {K : ℂ → ℝ} (hK : Continuous K) :
    (∫ z in patchSet, K z) = ∫ x in Ioc (0 : ℝ) 2, ∫ y in Ioc (0 : ℝ) 1, K ⟨x, y⟩ ∧
      (∫ z in patchSet, K z) = ∫ y in Ioc (0 : ℝ) 1, ∫ x in Ioc (0 : ℝ) 2, K ⟨x, y⟩ := by
  have h1 : (∫ z in patchSet, K z) = ∫ x in Ioc (0 : ℝ) 2, ∫ y in Ioc (0 : ℝ) 1, K ⟨x, y⟩ := by
    have hi := integrableOn_patch hK
    rw [Measure.volume_eq_prod] at hi
    rw [patchSet, RectGrid.integral_reProdIm_eq_prod, Measure.volume_eq_prod,
      setIntegral_prod _ hi]
  refine ⟨h1, h1.trans ?_⟩
  have hi := integrableOn_patch hK
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  exact MeasureTheory.integral_integral_swap (f := fun x y => K ⟨x, y⟩) hi

private theorem hasDerivAt_line_x {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (x y : ℝ) :
    HasDerivAt (fun s : ℝ => φ ⟨s, y⟩) (gradient φ ⟨x, y⟩).re x := by
  have hp : HasDerivAt (fun s : ℝ => (⟨s, y⟩ : ℂ)) 1 x := by
    have e : (fun s : ℝ => (⟨s, y⟩ : ℂ)) = fun s : ℝ => (s : ℂ) + (y : ℂ) * Complex.I := by
      funext s
      apply Complex.ext <;> simp
    rw [e]
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)
  exact ((hφ.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt x hp

private theorem hasDerivAt_line_y {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (x y : ℝ) :
    HasDerivAt (fun s : ℝ => φ ⟨x, s⟩) (gradient φ ⟨x, y⟩).im y := by
  have hp : HasDerivAt (fun s : ℝ => (⟨x, s⟩ : ℂ)) Complex.I y := by
    have e : (fun s : ℝ => (⟨x, s⟩ : ℂ)) = fun s : ℝ => (x : ℂ) + (s : ℂ) * Complex.I := by
      funext s
      apply Complex.ext <;> simp
    rw [e]
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (x : ℂ)
  exact ((hφ.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt y hp

private theorem continuous_line {K : ℂ → ℝ} (hK : Continuous K) (y : ℝ) :
    Continuous fun x : ℝ => K ⟨x, y⟩ :=
  hK.comp (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const))

private theorem continuous_line' {K : ℂ → ℝ} (hK : Continuous K) (x : ℝ) :
    Continuous fun y : ℝ => K ⟨x, y⟩ :=
  hK.comp (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id))

private theorem ibp_x {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hf0 : f 0 = 0) (hf2 : f 2 = 0) (y : ℝ) :
    ∫ x in Ioc (0 : ℝ) 2, (gradient φ ⟨x, y⟩).re * f x =
      -∫ x in Ioc (0 : ℝ) 2, φ ⟨x, y⟩ * deriv f x := by
  have hg := PhysicalRT0.gradient_cont hφ
  have hd : Continuous (deriv f) := (contDiff_one_iff_deriv.mp hf).2
  rw [← intervalIntegral.integral_of_le (by norm_num), ← intervalIntegral.integral_of_le
    (by norm_num)]
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 2) (u := f)
    (v := fun x => φ ⟨x, y⟩) (u' := deriv f) (v' := fun x => (gradient φ ⟨x, y⟩).re)
    (fun x _ => ((hf.differentiable one_ne_zero) x).hasDerivAt)
    (fun x _ => hasDerivAt_line_x hφ x y) (hd.intervalIntegrable _ _)
    ((continuous_line (Complex.continuous_re.comp hg) y).intervalIntegrable _ _)
  rw [hf0, hf2, zero_mul, zero_mul, sub_zero, zero_sub] at h
  simp only [mul_comm (gradient φ _).re, mul_comm (φ _)]
  exact h

private theorem ibp_y {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) (x : ℝ) :
    ∫ y in Ioc (0 : ℝ) 1, (gradient φ ⟨x, y⟩).im * g y =
      -∫ y in Ioc (0 : ℝ) 1, φ ⟨x, y⟩ * deriv g y := by
  have hgr := PhysicalRT0.gradient_cont hφ
  have hd : Continuous (deriv g) := (contDiff_one_iff_deriv.mp hg).2
  rw [← intervalIntegral.integral_of_le (by norm_num), ← intervalIntegral.integral_of_le
    (by norm_num)]
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1) (u := g)
    (v := fun y => φ ⟨x, y⟩) (u' := deriv g) (v' := fun y => (gradient φ ⟨x, y⟩).im)
    (fun y _ => ((hg.differentiable one_ne_zero) y).hasDerivAt)
    (fun y _ => hasDerivAt_line_y hφ x y) (hd.intervalIntegrable _ _)
    ((continuous_line' (Complex.continuous_im.comp hgr) x).intervalIntegrable _ _)
  rw [hg0, hg1, zero_mul, zero_mul, sub_zero, zero_sub] at h
  simp only [mul_comm (gradient φ _).im, mul_comm (φ _)]
  exact h

private theorem rotField_tensor_mem {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hf0 : f 0 = 0) (hf2 : f 2 = 0) (hg0 : g 0 = 0) (hg1 : g 1 = 0) :
    rotField (PhysicalRT0.tensor f g) (PhysicalRT0.tensor_smooth hf hg) ∈
      RectangularSweep.RT0Weak.weakKernel := by
  rw [RectangularSweep.RT0Weak.weakKernel_iff]
  intro φ hφ
  have hgr := PhysicalRT0.gradient_cont hφ
  have hdf : Continuous (deriv f) := (contDiff_one_iff_deriv.mp hf).2
  have hdg : Continuous (deriv g) := (contDiff_one_iff_deriv.mp hg).2
  have hre : Continuous fun z => (gradient φ z).re := Complex.continuous_re.comp hgr
  have him : Continuous fun z => (gradient φ z).im := Complex.continuous_im.comp hgr
  set H1 : ℂ → ℝ := fun z => (gradient φ z).re * (f z.re * deriv g z.im) with hH1
  set H2 : ℂ → ℝ := fun z => (gradient φ z).im * (deriv f z.re * g z.im) with hH2
  set K : ℂ → ℝ := fun z => φ z * (deriv f z.re * deriv g z.im) with hK
  have c1 : Continuous H1 := by
    simp only [hH1]
    exact hre.mul ((hf.continuous.comp Complex.continuous_re).mul
      (hdg.comp Complex.continuous_im))
  have c2 : Continuous H2 := by
    simp only [hH2]
    exact him.mul ((hdf.comp Complex.continuous_re).mul (hg.continuous.comp Complex.continuous_im))
  have cK : Continuous K := by
    simp only [hK]
    exact hφ.continuous.mul ((hdf.comp Complex.continuous_re).mul
      (hdg.comp Complex.continuous_im))
  have e1 : inner ℝ (RectangularSweep.RT0Weak.gradientField φ hφ)
      (rotField (PhysicalRT0.tensor f g) (PhysicalRT0.tensor_smooth hf hg)) =
      ∑ i, ∫ z in (square i).cell, (H1 z - H2 z) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [RectangularSweep.RT0Weak.gradientField_ae φ hφ i,
      (memLp_rotOf (PhysicalRT0.tensor_smooth hf hg) i).coeFn_toLp] with z h1 h2
    simp only [rotField, PiLp.toLp_apply]
    rw [h1, h2]
    simp only [rotOf, PhysicalRT0.tensor_gradient hf hg, Complex.inner, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, hH1, hH2]
    ring
  have A : ∫ z in patchSet, H1 z = -∫ z in patchSet, K z := by
    rw [(fubini_patch c1).2, (fubini_patch cK).2, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
    have h := ibp_x hφ hf hf0 hf2 y
    simp only [hH1, hK]
    calc ∫ x in Ioc (0 : ℝ) 2, (gradient φ ⟨x, y⟩).re * (f x * deriv g y)
        = (∫ x in Ioc (0 : ℝ) 2, (gradient φ ⟨x, y⟩).re * f x) * deriv g y := by
          rw [← integral_mul_const]
          exact setIntegral_congr_fun measurableSet_Ioc fun x _ => by ring
      _ = -(∫ x in Ioc (0 : ℝ) 2, φ ⟨x, y⟩ * deriv f x) * deriv g y := by rw [h]
      _ = -∫ x in Ioc (0 : ℝ) 2, φ ⟨x, y⟩ * (deriv f x * deriv g y) := by
          rw [neg_mul, ← integral_mul_const]
          congr 1
          exact setIntegral_congr_fun measurableSet_Ioc fun x _ => by ring
  have B : ∫ z in patchSet, H2 z = -∫ z in patchSet, K z := by
    rw [(fubini_patch c2).1, (fubini_patch cK).1, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
    have h := ibp_y hφ hg hg0 hg1 x
    simp only [hH2, hK]
    calc ∫ y in Ioc (0 : ℝ) 1, (gradient φ ⟨x, y⟩).im * (deriv f x * g y)
        = deriv f x * ∫ y in Ioc (0 : ℝ) 1, (gradient φ ⟨x, y⟩).im * g y := by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioc fun y _ => by ring
      _ = deriv f x * -(∫ y in Ioc (0 : ℝ) 1, φ ⟨x, y⟩ * deriv g y) := by rw [h]
      _ = -∫ y in Ioc (0 : ℝ) 1, φ ⟨x, y⟩ * (deriv f x * deriv g y) := by
          rw [mul_neg, ← integral_const_mul]
          congr 1
          exact setIntegral_congr_fun measurableSet_Ioc fun y _ => by ring
  rw [e1, sum_cells_eq_patch (c1.sub c2), MeasureTheory.integral_sub (integrableOn_patchSet c1)
    (integrableOn_patchSet c2), A, B, sub_self]

private theorem rotField_mem_of_eq {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 1 ψ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hf0 : f 0 = 0) (hf2 : f 2 = 0) (hg0 : g 0 = 0)
    (hg1 : g 1 = 0) (e : ψ = PhysicalRT0.tensor f g) :
    rotField ψ hψ ∈ RectangularSweep.RT0Weak.weakKernel := by
  subst e
  exact rotField_tensor_mem hf hg hf0 hf2 hg0 hg1

private theorem rotField_cellTest_mem (i : Cell) (a b : ℕ) :
    rotField (cellTest i a b) (cellTest_contDiff i a b) ∈ RectangularSweep.RT0Weak.weakKernel := by
  refine rotField_mem_of_eq _ (bubble_contDiff _ _ _) (bubble_contDiff _ _ _)
    (bubble_eq_zero _ (Or.inl ?_)) (bubble_eq_zero _ (Or.inr ?_))
    (bubble_eq_zero _ (Or.inl ?_)) (bubble_eq_zero _ (Or.inr ?_)) rfl <;>
    fin_cases i <;> norm_num [RectangularSweep.Reflection.square, Square.right, Square.top]

private theorem rotField_segTest_vert (s : Fin 15) (m : ℕ) (hv : segVert s = true)
    (h1 : (1 : ℚ) / 4 ≤ segLine s) (h2 : segLine s + 1 / 4 ≤ 2) (h3 : 0 ≤ segLo s)
    (h4 : segLo s + segLen s ≤ 1) :
    rotField (segTest s m) (segTest_contDiff s m) ∈ RectangularSweep.RT0Weak.weakKernel := by
  have c1 := (Rat.cast_le (K := ℝ)).mpr h1
  have c2 := (Rat.cast_le (K := ℝ)).mpr h2
  have c3 := (Rat.cast_le (K := ℝ)).mpr h3
  have c4 := (Rat.cast_le (K := ℝ)).mpr h4
  push_cast at c1 c2 c3 c4
  refine rotField_mem_of_eq _ (f := bubble ((segLine s : ℝ) - 1 / 4) ((segLine s : ℝ) + 1 / 4) 1)
    (g := bubble (segLo s) ((segLo s : ℝ) + segLen s) (testPoly (segLo s) (segLen s) m))
    (bubble_contDiff _ _ _) (bubble_contDiff _ _ _)
    (bubble_eq_zero _ (Or.inl (by linarith))) (bubble_eq_zero _ (Or.inr (by linarith)))
    (bubble_eq_zero _ (Or.inl c3)) (bubble_eq_zero _ (Or.inr c4)) ?_
  simp [segTest, hv, bump]

private theorem rotField_segTest_horiz (s : Fin 15) (m : ℕ) (hv : segVert s = false)
    (h1 : (1 : ℚ) / 4 ≤ segLine s) (h2 : segLine s + 1 / 4 ≤ 1) (h3 : 0 ≤ segLo s)
    (h4 : segLo s + segLen s ≤ 2) :
    rotField (segTest s m) (segTest_contDiff s m) ∈ RectangularSweep.RT0Weak.weakKernel := by
  have c1 := (Rat.cast_le (K := ℝ)).mpr h1
  have c2 := (Rat.cast_le (K := ℝ)).mpr h2
  have c3 := (Rat.cast_le (K := ℝ)).mpr h3
  have c4 := (Rat.cast_le (K := ℝ)).mpr h4
  push_cast at c1 c2 c3 c4
  refine rotField_mem_of_eq _
    (f := bubble (segLo s) ((segLo s : ℝ) + segLen s) (testPoly (segLo s) (segLen s) m))
    (g := bubble ((segLine s : ℝ) - 1 / 4) ((segLine s : ℝ) + 1 / 4) 1)
    (bubble_contDiff _ _ _) (bubble_contDiff _ _ _)
    (bubble_eq_zero _ (Or.inl c3)) (bubble_eq_zero _ (Or.inr c4))
    (bubble_eq_zero _ (Or.inl (by linarith))) (bubble_eq_zero _ (Or.inr (by linarith))) ?_
  simp [segTest, hv, bump]

private theorem rotField_segTest_mem (s : Fin 15) (hs : s.val < 6) (m : ℕ) :
    rotField (segTest s m) (segTest_contDiff s m) ∈ RectangularSweep.RT0Weak.weakKernel := by
  fin_cases s <;> simp at hs
  · exact rotField_segTest_vert _ m rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · exact rotField_segTest_vert _ m rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · exact rotField_segTest_vert _ m rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · exact rotField_segTest_vert _ m rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · exact rotField_segTest_horiz _ m rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · exact rotField_segTest_horiz _ m rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

/-! ### Weak kernel orthogonality to gradient rows -/

private theorem sum_sum_ite (n p q : ℕ) (c : ℚ) (F : ℕ → ℕ → ℚ)
    (hF : ¬ (p < n ∧ q < n) → F p q = 0) :
    ∑ x ∈ range n, ∑ y ∈ range n, (if x = p ∧ y = q then c else 0) * F x y = c * F p q := by
  by_cases h : p < n ∧ q < n
  · rw [Finset.sum_eq_single p (fun x _ hx => Finset.sum_eq_zero fun y _ => by simp [hx])
      (fun hp => absurd (mem_range.mpr h.1) hp),
      Finset.sum_eq_single q (fun y _ hy => by simp [hy]) (fun hq => absurd (mem_range.mpr h.2) hq)]
    simp
  · rw [hF h, mul_zero]
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
    by_cases e : x = p ∧ y = q
    · obtain ⟨rfl, rfl⟩ := e
      exact absurd ⟨mem_range.mp hx, mem_range.mp hy⟩ h
    · simp [e]

private theorem rowValue_div_all (η : Fin (fieldSize five.rects.length k) → ℚ) (r a b : ℕ)
    (hr : r < 5) : rowValue five k (.div r a b) η =
      divC (five.hx r) (five.hy r) (fun a b => fc η r 0 a b) (fun a b => fc η r 1 a b) a b := by
  rw [rowValue_split]
  simp only [Row.entry, divC]
  rw [Finset.sum_eq_single r (fun r' _ h => by simp [Ne.symm h])
    (fun h => absurd (mem_range.mpr hr) h)]
  simp only [if_true, one_ne_zero, zero_ne_one, false_and, if_false, add_zero, zero_add,
    true_and, Finset.sum_add_distrib]
  rw [sum_sum_ite _ _ _ _ _ fun h => fc_eq_zero _ _ _ _ _ fun h' => h ⟨h'.2.2.1, h'.2.2.2⟩,
    sum_sum_ite _ _ _ _ _ fun h => fc_eq_zero _ _ _ _ _ fun h' => h ⟨h'.2.2.1, h'.2.2.2⟩]

private theorem gradientRows_cases (row : Row) (h : row ∈ gradientRows five k) :
    (∃ r < 5, ∃ a < k + 2, ∃ b < k + 2, row = .curl r a b) ∨
      (∃ (s : Fin 15), s.val < 4 ∧ ∃ m < k + 2, ∃ L R half,
        row = .vtrace L R half 1 m ∧ segRow s m = .vtrace L R half 0 m) ∨
      ∃ (s : Fin 15), 4 ≤ s.val ∧ s.val < 6 ∧ ∃ m < k + 2, ∃ B A,
        row = .htrace B A 0 m ∧ segRow s m = .htrace B A 1 m := by
  simp only [gradientRows, curlRows, vtraceRows, htraceRows, List.mem_append,
    List.mem_flatMap, List.mem_map, List.mem_range] at h
  rcases h with (⟨r, hr, a, ha, b, hb, e⟩ | ⟨f, hf, m, hm, e⟩) | ⟨f, hf, m, hm, e⟩
  · exact Or.inl ⟨r, by simpa [five] using hr, a, ha, b, hb, e.symm⟩
  · simp only [five, List.mem_cons, List.not_mem_nil, or_false] at hf
    right; left
    rcases hf with rfl | rfl | rfl | rfl
    exacts [⟨0, by decide, m, hm, _, _, _, e.symm, rfl⟩,
      ⟨1, by decide, m, hm, _, _, _, e.symm, rfl⟩, ⟨2, by decide, m, hm, _, _, _, e.symm, rfl⟩,
      ⟨3, by decide, m, hm, _, _, _, e.symm, rfl⟩]
  · simp only [five, List.mem_cons, List.not_mem_nil, or_false] at hf
    right; right
    rcases hf with rfl | rfl
    exacts [⟨4, by decide, by decide, m, hm, _, _, e.symm, rfl⟩,
      ⟨5, by decide, by decide, m, hm, _, _, e.symm, rfl⟩]

/-- Gradient converse, weak kernel to rows: for every `k` and every `ξ ∈ rtSpace five k`, if
`evalRTk k ξ` lies in `RT0Weak.weakKernelᗮ`, then `ξ ∈ gradientKernel k`: zero cell curls and zero
tangential jumps, tied on the two hanging halves. The detecting elements of the weak kernel are
the curls of the cell tests and of the six interior segment tests. -/
theorem gradientKernel_of_orthogonal (hξ : ξ ∈ rtSpace five k)
    (hw : evalRTk k ξ ∈ RectangularSweep.RT0Weak.weakKernelᗮ) : ξ ∈ gradientKernel k := by
  have hrot : ∀ (ψ : ℂ → ℝ) (hψ : ContDiff ℝ 1 ψ),
      rotField ψ hψ ∈ RectangularSweep.RT0Weak.weakKernel →
      inner ℝ (RectangularSweep.RT0Weak.gradientField ψ hψ) (evalRTk k (rot90 k ξ)) = 0 := by
    intro ψ hψ hm
    rw [← inner_rotField_evalRTk]
    exact (Submodule.mem_orthogonal _ _).mp hw _ hm
  have hD : ∀ r < 5, ∀ a < k + 2, ∀ b < k + 2, divC (five.hx r) (five.hy r)
      (fun a b => fc (rot90 k ξ) r 0 a b) (fun a b => fc (rot90 k ξ) r 1 a b) a b = 0 := by
    intro r hr a ha b hb
    obtain ⟨i, rfl⟩ := rk_surj r hr
    have hside : (square i).side ^ 10 ≠ 0 := pow_ne_zero _ (square i).side_pos.ne'
    have h2 := bubbleMoment_injective₂ (k + 2) (fun a b => (divC (five.hx (rk i)) (five.hy (rk i))
        (fun a b => fc (rot90 k ξ) (rk i) 0 a b) (fun a b => fc (rot90 k ξ) (rk i) 1 a b) a b : ℝ))
      fun a' _ b' _ => by
        have h := hrot _ (cellTest_contDiff i a' b') (rotField_cellTest_mem i a' b')
        rw [pairing_cellTest, neg_eq_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hside
    exact_mod_cast h2 a ha b hb
  have hdiv : ∀ (i : Cell) (X Y : ℝ), divPoly k (rot90 k ξ) (rk i) X Y = 0 := fun i X Y =>
    Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => by
      rw [hD (rk i) (rk_lt i) a (mem_range.mp ha) b (mem_range.mp hb), Rat.cast_zero, zero_mul,
        zero_mul]
  have hS : ∀ s : Fin 15, s.val < 6 → ∀ n < k + 2,
      rowValue five k (segRow s n) (rot90 k ξ) = 0 := fun s hs n hn =>
    segRow_eq_zero_of_pairing k (rot90 k ξ) hdiv s
      (fun m => hrot _ _ (rotField_segTest_mem s hs m)) n hn
  rw [show gradientKernel k = _ from ker_padded five k (gradientRows five k)]
  refine (mem_ker_listMatrix_iff _ _ _ _).mpr fun row hrow => ?_
  change rowValue five k row ξ = 0
  rcases List.mem_append.mp hrow with hp | hg
  · exact rowValue_eq_zero_of_mem five k _ ξ hξ row hp
  · rcases gradientRows_cases row hg with ⟨r, hr, a, ha, b, hb, rfl⟩ |
      ⟨s, hs, m, hm, L, R, half, rfl, e⟩ | ⟨s, hs4, hs, m, hm, B, A, rfl, e⟩
    · rw [rowValue_curl_rot90, rowValue_div_all _ r a b hr, hD r hr a ha b hb, neg_zero]
    · rw [rowValue_vtrace_rot90, ← e, hS s (by omega) m hm, neg_zero]
    · rw [rowValue_htrace_rot90, ← e, hS s hs m hm]

/-! ### Potentials of gradient fields -/

/-- The coefficient vectors with zero cell curls and zero tangential jumps, tied on the two hanging
halves, and no padding rows: the kernel of `gradientRows five k` alone. -/
abbrev gradientRowKernel (k : ℕ) :=
  LinearMap.ker (rowMatrix five k (gradientRows five k)).mulVecLin

theorem gradientKernel_le_gradientRowKernel (k : ℕ) : gradientKernel k ≤ gradientRowKernel k := by
  rw [gradientKernel, padded, ker_fromRows]
  exact inf_le_right

/-- `∂_X` of `coeffPoly`. -/
private def partialX (n : ℕ) (A : ℕ → ℕ → ℝ) (X Y : ℝ) : ℝ :=
  ∑ a ∈ range n, ∑ b ∈ range n, A a b * ((a : ℝ) * X ^ (a - 1)) * Y ^ b

/-- `∂_Y` of `coeffPoly`. -/
private def partialY (n : ℕ) (A : ℕ → ℕ → ℝ) (X Y : ℝ) : ℝ :=
  ∑ a ∈ range n, ∑ b ∈ range n, A a b * X ^ a * ((b : ℝ) * Y ^ (b - 1))

private theorem hasDerivAt_coeffPoly_X' (n : ℕ) (A : ℕ → ℕ → ℝ) (X0 Y0 h : ℝ) :
    HasDerivAt (fun t : ℝ => coeffPoly n A (X0 + t / h) Y0) (partialX n A X0 Y0 / h) 0 := by
  unfold coeffPoly partialX
  rw [Finset.sum_div]
  apply HasDerivAt.fun_sum
  intro a _
  rw [Finset.sum_div]
  apply HasDerivAt.fun_sum
  intro b _
  have h1 : HasDerivAt (fun t : ℝ => X0 + t / h) (1 / h) 0 :=
    ((hasDerivAt_id' 0).div_const h).const_add X0
  refine (((h1.fun_pow a).const_mul (A a b)).mul_const (Y0 ^ b)).congr_deriv ?_
  simp only [zero_div, add_zero]
  ring

private theorem hasDerivAt_coeffPoly_Y' (n : ℕ) (A : ℕ → ℕ → ℝ) (X0 Y0 h : ℝ) :
    HasDerivAt (fun t : ℝ => coeffPoly n A X0 (Y0 + t / h)) (partialY n A X0 Y0 / h) 0 := by
  unfold coeffPoly partialY
  rw [Finset.sum_div]
  apply HasDerivAt.fun_sum
  intro a _
  rw [Finset.sum_div]
  apply HasDerivAt.fun_sum
  intro b _
  have h1 : HasDerivAt (fun t : ℝ => Y0 + t / h) (1 / h) 0 :=
    ((hasDerivAt_id' 0).div_const h).const_add Y0
  refine ((h1.fun_pow b).const_mul (A a b * X0 ^ a)).congr_deriv ?_
  simp only [zero_div, add_zero]
  ring

private theorem gradient_rectScalar' (n : ℕ) (S : ℕ → ℕ → ℝ) (l b hx hy : ℝ) (z : ℂ) :
    gradient (rectScalar n S l b hx hy) z =
      ⟨partialX n S ((z.re - l) / hx) ((z.im - b) / hy) / hx,
        partialY n S ((z.re - l) / hx) ((z.im - b) / hy) / hy⟩ := by
  have hd := ((contDiff_rectScalar n S l b hx hy).differentiable one_ne_zero z).hasFDerivAt
  have h1 : HasFDerivAt (rectScalar n S l b hx hy) (fderiv ℝ (rectScalar n S l b hx hy) z)
      ((fun t : ℝ => z + (t : ℂ)) 0) := by simpa using hd
  have hI : HasFDerivAt (rectScalar n S l b hx hy) (fderiv ℝ (rectScalar n S l b hx hy) z)
      ((fun t : ℝ => z + (t : ℂ) * Complex.I) 0) := by simpa using hd
  have g1 : HasDerivAt (fun t : ℝ => z + (t : ℂ)) 1 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z
  have gI : HasDerivAt (fun t : ℝ => z + (t : ℂ) * Complex.I) Complex.I 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).const_add z
  have c1 := h1.comp_hasDerivAt (0 : ℝ) g1
  have cI := hI.comp_hasDerivAt (0 : ℝ) gI
  have e1 : (rectScalar n S l b hx hy ∘ fun t : ℝ => z + (t : ℂ)) =
      fun t => coeffPoly n S ((z.re - l) / hx + t / hx) ((z.im - b) / hy) := by
    funext t
    simp only [Function.comp, rectScalar, Complex.add_re, Complex.ofReal_re, Complex.add_im,
      Complex.ofReal_im, add_zero]
    congr 1
    ring
  have eI : (rectScalar n S l b hx hy ∘ fun t : ℝ => z + (t : ℂ) * Complex.I) =
      fun t => coeffPoly n S ((z.re - l) / hx) ((z.im - b) / hy + t / hy) := by
    funext t
    simp only [Function.comp, rectScalar, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, sub_zero, add_zero]
    congr 1
    ring
  rw [e1] at c1
  rw [eI] at cI
  have u1 := c1.unique (hasDerivAt_coeffPoly_X' n S _ _ hx)
  have uI := cI.unique (hasDerivAt_coeffPoly_Y' n S _ _ hy)
  apply Complex.ext
  · simpa [gradient] using u1
  · simpa [gradient] using uI

/-- Potential coefficients of cell `r`, before the shift: `X^{e+1}Yᵈ` carries
`h fc ξ r 0 e d / (e+1)` and `Y^{d+1}` carries `h fc ξ r 1 0 d / (d+1)`. -/
private def potBase (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (r e d : ℕ) : ℚ :=
  if e = 0 then (if d = 0 then 0 else five.hx r * fc ξ r 1 0 (d - 1) / d)
  else five.hx r * fc ξ r 0 (e - 1) d / e

/-- The shift of cell `r`, matching the potentials at `(1, 0)`, `(1, 1/2)`, `(3/2, 0)` and
`(3/2, 1/2)`. -/
private def shift (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (r : ℕ) : ℚ :=
  if r = 1 then ∑ e ∈ range (k + 3), potBase k ξ 0 e 0
  else if r = 2 then ∑ e ∈ range (k + 3), ∑ d ∈ range (k + 3), potBase k ξ 0 e d / 2 ^ d
  else if r = 3 then ∑ e ∈ range (k + 3), potBase k ξ 1 e 0 + ∑ e ∈ range (k + 3), potBase k ξ 0 e 0
  else if r = 4 then ∑ e ∈ range (k + 3), potBase k ξ 2 e 0 +
    ∑ e ∈ range (k + 3), ∑ d ∈ range (k + 3), potBase k ξ 0 e d / 2 ^ d
  else 0

/-- Potential coefficients of cell `r`. -/
private def pot (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (r e d : ℕ) : ℚ :=
  potBase k ξ r e d + if e = 0 ∧ d = 0 then shift k ξ r else 0

/-- The potential of sweep cell `i`, a polynomial on all of `ℂ`. -/
private def potential (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (i : Cell) :
    ℂ → ℝ :=
  rectScalar (k + 3) (fun e d => (pot k ξ (rk i) e d : ℝ)) (square i).left (square i).bottom
    (square i).side (square i).side

private theorem curl_coeff (hg : ξ ∈ gradientRowKernel k) (r : ℕ) (hr : r < 5) (a b : ℕ)
    (ha : a < k + 2) (hb : b < k + 2) :
    ((a : ℚ) + 1) * fc ξ r 1 (a + 1) b = ((b : ℚ) + 1) * fc ξ r 0 a (b + 1) := by
  have h : rowValue five k (.curl r a b) ξ = 0 := by
    refine rowValue_eq_zero_of_mem five k _ ξ hg _ ?_
    simp only [gradientRows, curlRows, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range]
    exact Or.inl (Or.inl ⟨r, by simpa [five] using hr, a, ha, b, hb, rfl⟩)
  rw [rowValue_curl_rot90, rowValue_div_all _ r a b hr, neg_eq_zero] at h
  simp only [divC, fc_rot90_zero, fc_rot90_one] at h
  have hx : five.hx r = five.hy r := by interval_cases r <;> rfl
  have hpos := hx_pos r hr
  rw [← hx] at h
  field_simp at h
  linarith

private theorem partialX_pot (r : ℕ) (X Y : ℝ) :
    partialX (k + 3) (fun e d => (pot k ξ r e d : ℝ)) X Y =
      (five.hx r : ℝ) * fieldPoly k ξ r 0 X Y := by
  unfold partialX fieldPoly
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.cast_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_range_succ, Finset.mul_sum]
  have hz : fc ξ r 0 e (k + 2) = 0 := fc_eq_zero _ _ _ _ _ (by omega)
  have hlast : (pot k ξ r (e + 1) (k + 2) : ℝ) * (((e + 1 : ℕ) : ℝ) * X ^ (e + 1 - 1)) *
      Y ^ (k + 2) = 0 := by
    simp [pot, potBase, hz]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [pot, potBase, Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    false_and, if_false, add_zero]
  push_cast
  field_simp

private theorem partialY_pot (hg : ξ ∈ gradientRowKernel k) (r : ℕ) (hr : r < 5) (X Y : ℝ) :
    partialY (k + 3) (fun e d => (pot k ξ r e d : ℝ)) X Y =
      (five.hx r : ℝ) * fieldPoly k ξ r 1 X Y := by
  have hpos := hx_pos r hr
  have ext : fieldPoly k ξ r 1 X Y = ∑ a ∈ range (k + 3), ∑ b ∈ range (k + 2),
      (fc ξ r 1 a b : ℝ) * X ^ a * Y ^ b := by
    unfold fieldPoly
    rw [Finset.sum_range_succ _ (k + 2)]
    have : ∀ b, fc ξ r 1 (k + 2) b = 0 := fun b => fc_eq_zero _ _ _ _ _ (by omega)
    simp [this]
  rw [ext]
  unfold partialY
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs => rw [Finset.sum_range_succ']
  rw [mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hc := curl_coeff hg r hr e d (mem_range.mp he) (mem_range.mp hd)
    have hc' : ((e : ℝ) + 1) * fc ξ r 1 (e + 1) d = ((d : ℝ) + 1) * fc ξ r 0 e (d + 1) := by
      exact_mod_cast hc
    simp only [pot, potBase, Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      if_false, add_zero]
    push_cast
    have he1 : (e : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    rw [show (fc ξ r 1 (e + 1) d : ℝ) = ((d : ℝ) + 1) * fc ξ r 0 e (d + 1) / ((e : ℝ) + 1) by
      field_simp; linarith]
    field_simp
  · rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, pow_zero, mul_one]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [pot, potBase, if_true, Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, if_false, add_zero]
    push_cast
    field_simp

private theorem gradient_potential (hg : ξ ∈ gradientRowKernel k) (i : Cell) (z : ℂ) :
    gradient (potential k ξ i) z = cellField k ξ i z := by
  have hs : (square i).side = (five.hx (rk i) : ℝ) := side_hx i
  have hne : (five.hx (rk i) : ℝ) ≠ 0 := by
    have := hx_pos (rk i) (rk_lt i)
    positivity
  rw [potential, gradient_rectScalar', partialX_pot (rk i), partialY_pot hg (rk i) (rk_lt i)]
  simp only [cellField, locX, locY]
  rw [hs]
  apply Complex.ext <;> simp only [mul_div_cancel_left₀ _ hne]

/-- The six-rectangle coefficients of the potential: `R00, R01` restrict the `C0` potential to
its halves through the tie, and `K00, K01, K10, K11` copy the potentials of their cells. -/
private def potCoeff (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (ρ e d : ℕ) : ℚ :=
  if ρ ≤ 1 then ∑ b ∈ range (k + 3), pot k ξ 0 e b * tieCoeff (some ρ) b d
  else pot k ξ (ρ - 1) e d

/-- The broken six-rectangle scalar of degree `k + 2` with the coefficients `potCoeff`. -/
private def potScalar (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) :
    Fin (scalarSize 6 (k + 2)) → ℚ :=
  fun j => match decodeScalar (k + 2) j.val with | (ρ, e, d) => potCoeff k ξ ρ e d

private theorem sc_potScalar (ρ e d : ℕ) (hρ : ρ < 6) (he : e < k + 3) (hd : d < k + 3) :
    sc (potScalar k ξ) ρ e d = potCoeff k ξ ρ e d := by
  simp only [sc, dif_pos (show ρ < 6 ∧ e < k + 2 + 1 ∧ d < k + 2 + 1 from ⟨hρ, he, hd⟩),
    potScalar, decodeScalar_encode (k + 2) ρ e d he hd]

private theorem coeffPoly_tie (n j : ℕ) (A : ℕ → ℕ → ℝ) (X t : ℝ) :
    coeffPoly n (fun e d => ∑ b ∈ range n, A e b * (tieCoeff (some j) b d : ℝ)) X t =
      coeffPoly n A X (((j : ℝ) + t) / 2) := by
  unfold coeffPoly
  refine Finset.sum_congr rfl fun e _ => ?_
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [← tie_sum j b n (mem_range.mp hb) t, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by ring

private theorem coeffPoly_congr {n : ℕ} {A B : ℕ → ℕ → ℝ}
    (h : ∀ e < n, ∀ d < n, A e d = B e d) (X Y : ℝ) : coeffPoly n A X Y = coeffPoly n B X Y :=
  Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun d hd => by
    rw [h e (mem_range.mp he) d (mem_range.mp hd)]

/-- Every piece of `potScalar k ξ` is the potential of its cell, on all of `ℂ`. -/
private theorem scalar6_potScalar (ρ : Fin 6) :
    scalar6 (k + 2) (potScalar k ξ) ρ = potential k ξ (cellOf6 ρ) := by
  funext z
  fin_cases ρ
  · have h := coeffPoly_tie (k + 3) 0 (fun e d => (pot k ξ 0 e d : ℝ)) z.re (2 * z.im)
    simp only [scalar6, rectScalar, potential]
    rw [coeffPoly_congr (B := fun e d => ∑ b ∈ range (k + 3), (pot k ξ 0 e b : ℝ) *
      (tieCoeff (some 0) b d : ℝ)) fun e he d hd => by
        rw [sc_potScalar _ _ _ (by norm_num) he hd]; simp [potCoeff]]
    convert h using 2 <;> simp [rectL, rectX, rectB, rectY, cellOf6, rk,
      RectangularSweep.Reflection.square]
    ring
  · have h := coeffPoly_tie (k + 3) 1 (fun e d => (pot k ξ 0 e d : ℝ)) z.re (2 * z.im - 1)
    simp only [scalar6, rectScalar, potential]
    rw [coeffPoly_congr (B := fun e d => ∑ b ∈ range (k + 3), (pot k ξ 0 e b : ℝ) *
      (tieCoeff (some 1) b d : ℝ)) fun e he d hd => by
        rw [sc_potScalar _ _ _ (by norm_num) he hd]; simp [potCoeff]]
    convert h using 2 <;> simp [rectL, rectX, rectB, rectY, cellOf6, rk,
      RectangularSweep.Reflection.square]
    ring
  · simp only [scalar6, rectScalar, potential]
    rw [coeffPoly_congr (B := fun e d => (pot k ξ 1 e d : ℝ)) fun e he d hd => by
      rw [sc_potScalar _ _ _ (by norm_num) he hd]; simp [potCoeff]]
    simp [rectL, rectX, rectB, rectY, cellOf6, rk, RectangularSweep.Reflection.square]
  · simp only [scalar6, rectScalar, potential]
    rw [coeffPoly_congr (B := fun e d => (pot k ξ 2 e d : ℝ)) fun e he d hd => by
      rw [sc_potScalar _ _ _ (by norm_num) he hd]; simp [potCoeff]]
    simp [rectL, rectX, rectB, rectY, cellOf6, rk, RectangularSweep.Reflection.square]
  · simp only [scalar6, rectScalar, potential]
    rw [coeffPoly_congr (B := fun e d => (pot k ξ 3 e d : ℝ)) fun e he d hd => by
      rw [sc_potScalar _ _ _ (by norm_num) he hd]; simp [potCoeff]]
    simp [rectL, rectX, rectB, rectY, cellOf6, rk, RectangularSweep.Reflection.square]
  · simp only [scalar6, rectScalar, potential]
    rw [coeffPoly_congr (B := fun e d => (pot k ξ 4 e d : ℝ)) fun e he d hd => by
      rw [sc_potScalar _ _ _ (by norm_num) he hd]; simp [potCoeff]]
    simp [rectL, rectX, rectB, rectY, cellOf6, rk, RectangularSweep.Reflection.square]

private theorem grad6_potScalar (hg : ξ ∈ gradientRowKernel k) (i : Cell) (z : ℂ) :
    grad6 (k + 2) (potScalar k ξ) i z = cellField k ξ i z := by
  have hp : ∀ ρ : Fin 6, gradient (scalar6 (k + 2) (potScalar k ξ) ρ) z =
      cellField k ξ (cellOf6 ρ) z := fun ρ => by
    rw [scalar6_potScalar, gradient_potential hg]
  fin_cases i
  · show belowSeam.indicator (gradient (scalar6 (k + 2) (potScalar k ξ) 0)) z +
      belowSeamᶜ.indicator (gradient (scalar6 (k + 2) (potScalar k ξ) 1)) z = _
    by_cases h : z ∈ belowSeam
    · rw [Set.indicator_of_mem h,
        Set.indicator_of_notMem (show z ∉ belowSeamᶜ from fun h' => h' h), add_zero, hp 0]
      rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_mem h, zero_add, hp 1]
      rfl
  · exact hp 2
  · exact hp 4
  · exact hp 5
  · exact hp 3

private theorem scalarGradient6_potScalar (hg : ξ ∈ gradientRowKernel k) :
    scalarGradient6 (k + 2) (potScalar k ξ) = evalRTk k ξ := by
  refine PiLp.ext fun i => ?_
  apply Lp.ext
  filter_upwards [(memLp_grad6 (k + 2) (potScalar k ξ) i).coeFn_toLp, evalRTk_ae k ξ i]
    with z h1 h2
  simp only [scalarGradient6, PiLp.toLp_apply]
  rw [h1, h2, grad6_potScalar hg]

/-! ### Continuity of the potential -/

private theorem gradRow_zero (hg : ξ ∈ gradientRowKernel k) (row : Row)
    (hrow : row ∈ gradientRows five k) : rowValue five k row ξ = 0 :=
  rowValue_eq_zero_of_mem five k _ ξ hg row hrow

private theorem fieldPoly_rot90_zero (r : ℕ) (X Y : ℝ) :
    fieldPoly k (rot90 k ξ) r 0 X Y = -fieldPoly k ξ r 1 X Y := by
  simp only [fieldPoly, fc_rot90_zero, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]

private theorem fieldPoly_rot90_one (r : ℕ) (X Y : ℝ) :
    fieldPoly k (rot90 k ξ) r 1 X Y = fieldPoly k ξ r 0 X Y := by
  simp only [fieldPoly, fc_rot90_one]

private theorem tan_tie (hg : ξ ∈ gradientRowKernel k) (j R : ℕ) (hf : (0, R, some j) ∈ five.vfaces)
    (hR : R < 5) (hR0 : R ≠ 0) (t : ℝ) :
    fieldPoly k ξ 0 1 1 (((j : ℝ) + t) / 2) = fieldPoly k ξ R 1 0 t := by
  have h := vface_tie k (rot90 k ξ) j R hR hR0 t
  rw [Finset.sum_eq_zero fun m hm => by
    rw [← neg_neg (rowValue five k _ _), ← rowValue_vtrace_rot90, gradRow_zero hg _ (by
      simp only [gradientRows, vtraceRows, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_range]
      exact Or.inl (Or.inr ⟨_, hf, m, by have := mem_range.mp hm; omega, rfl⟩)),
      neg_zero, Rat.cast_zero, zero_mul], fieldPoly_rot90_zero, fieldPoly_rot90_zero] at h
  linarith

private theorem tan_none (hg : ξ ∈ gradientRowKernel k) (L R : ℕ) (hf : (L, R, none) ∈ five.vfaces)
    (hL : L < 5) (hR : R < 5) (hLR : L ≠ R) (t : ℝ) :
    fieldPoly k ξ L 1 1 t = fieldPoly k ξ R 1 0 t := by
  have h := vface_none k (rot90 k ξ) L R hL hR hLR t
  rw [Finset.sum_eq_zero fun m hm => by
    rw [← neg_neg (rowValue five k _ _), ← rowValue_vtrace_rot90, gradRow_zero hg _ (by
      simp only [gradientRows, vtraceRows, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_range]
      exact Or.inl (Or.inr ⟨_, hf, m, by have := mem_range.mp hm; omega, rfl⟩)),
      neg_zero, Rat.cast_zero, zero_mul], fieldPoly_rot90_zero, fieldPoly_rot90_zero] at h
  linarith

private theorem tan_h (hg : ξ ∈ gradientRowKernel k) (B A : ℕ) (hf : (B, A) ∈ five.hfaces)
    (hB : B < 5) (hA : A < 5) (hBA : B ≠ A) (t : ℝ) :
    fieldPoly k ξ B 0 t 1 = fieldPoly k ξ A 0 t 0 := by
  have h := hface k (rot90 k ξ) B A hB hA hBA t
  rw [Finset.sum_eq_zero fun m hm => by
    rw [← rowValue_htrace_rot90, gradRow_zero hg _ (by
      simp only [gradientRows, htraceRows, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_range]
      exact Or.inr ⟨_, hf, m, by have := mem_range.mp hm; omega, rfl⟩), Rat.cast_zero,
      zero_mul], fieldPoly_rot90_one, fieldPoly_rot90_one] at h
  linarith

private theorem eq_on_vline {u w : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 1 w) (x y0 : ℝ)
    (hd : ∀ y, (gradient u ⟨x, y⟩).im = (gradient w ⟨x, y⟩).im) (h0 : u ⟨x, y0⟩ = w ⟨x, y0⟩)
    (y : ℝ) : u ⟨x, y⟩ = w ⟨x, y⟩ := by
  have hD : ∀ s, HasDerivAt (fun s => u ⟨x, s⟩ - w ⟨x, s⟩) 0 s := fun s => by
    have h := (hasDerivAt_line_y hu x s).sub (hasDerivAt_line_y hw x s)
    rwa [hd s, sub_self] at h
  have hc := is_const_of_deriv_eq_zero (fun s => (hD s).differentiableAt)
    (fun s => (hD s).deriv) y y0
  linarith

private theorem eq_on_hline {u w : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 1 w) (y x0 : ℝ)
    (hd : ∀ x, (gradient u ⟨x, y⟩).re = (gradient w ⟨x, y⟩).re) (h0 : u ⟨x0, y⟩ = w ⟨x0, y⟩)
    (x : ℝ) : u ⟨x, y⟩ = w ⟨x, y⟩ := by
  have hD : ∀ s, HasDerivAt (fun s => u ⟨s, y⟩ - w ⟨s, y⟩) 0 s := fun s => by
    have h := (hasDerivAt_line_x hu s y).sub (hasDerivAt_line_x hw s y)
    rwa [hd s, sub_self] at h
  have hc := is_const_of_deriv_eq_zero (fun s => (hD s).differentiableAt)
    (fun s => (hD s).deriv) x x0
  linarith

private theorem contDiff_potential (i : Cell) : ContDiff ℝ 1 (potential k ξ i) :=
  contDiff_rectScalar _ _ _ _ _ _

private theorem potential_at (i : Cell) (X Y : ℝ) :
    potential k ξ i ⟨(square i).left + (square i).side * X,
      (square i).bottom + (square i).side * Y⟩ =
      coeffPoly (k + 3) (fun e d => (pot k ξ (rk i) e d : ℝ)) X Y := by
  have hs := (square i).side_pos.ne'
  simp only [potential, rectScalar, add_sub_cancel_left, mul_div_cancel_left₀ _ hs]

private theorem coeffPoly_rows' (n : ℕ) (A : ℕ → ℕ → ℝ) (X Y : ℝ) :
    coeffPoly n A X Y = ∑ d ∈ range n, (∑ e ∈ range n, A e d * X ^ e) * Y ^ d := by
  unfold coeffPoly
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => by rw [Finset.sum_mul]

private theorem coeffPoly_one_left (n : ℕ) (A : ℕ → ℕ → ℝ) (Y : ℝ) :
    coeffPoly n A 1 Y = ∑ d ∈ range n, (∑ e ∈ range n, A e d) * Y ^ d := by
  simp [coeffPoly_rows']

private theorem coeffPoly_zero_left (n : ℕ) (A : ℕ → ℕ → ℝ) (Y : ℝ) :
    coeffPoly (n + 1) A 0 Y = ∑ d ∈ range (n + 1), A 0 d * Y ^ d := by
  rw [coeffPoly_rows']
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_eq_single 0 (fun e _ he => by rw [zero_pow he, mul_zero])
    (fun h => absurd (mem_range.mpr (Nat.succ_pos n)) h)]
  simp

private theorem coeffPoly_one_bottom (n : ℕ) (A : ℕ → ℕ → ℝ) (X : ℝ) :
    coeffPoly n A X 1 = ∑ e ∈ range n, (∑ d ∈ range n, A e d) * X ^ e := by
  unfold coeffPoly
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [Finset.sum_mul]

private theorem coeffPoly_zero_bottom (n : ℕ) (A : ℕ → ℕ → ℝ) (X : ℝ) :
    coeffPoly (n + 1) A X 0 = ∑ e ∈ range (n + 1), A e 0 * X ^ e := by
  unfold coeffPoly
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_eq_single 0 (fun d _ hd => by rw [zero_pow hd, mul_zero])
    (fun h => absurd (mem_range.mpr (Nat.succ_pos n)) h)]
  simp

private theorem coeff_eq_zero_of_eval (n : ℕ) (c : ℕ → ℝ)
    (h : ∀ Y : ℝ, ∑ d ∈ range n, c d * Y ^ d = 0) : ∀ d < n, c d = 0 := by
  set p : Polynomial ℝ := ∑ d ∈ range n, Polynomial.C (c d) * Polynomial.X ^ d with hp
  have h0 : p = 0 := Polynomial.funext fun Y => by
    simp [hp, Polynomial.eval_finsetSum, h Y]
  intro d hd
  have := congrArg (fun q => Polynomial.coeff q d) h0
  simpa [hp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hd] using this

private theorem scalar6_at (t : ℕ) (v : Fin (scalarSize 6 t) → ℚ) (ρ : Fin 6) (X Y : ℝ) :
    scalar6 t v ρ ⟨rectL ρ + rectX ρ * X, rectB ρ + rectY ρ * Y⟩ =
      coeffPoly (t + 1) (fun e d => (sc v ρ e d : ℝ)) X Y := by
  have hX : (rectX ρ : ℝ) ≠ 0 := by fin_cases ρ <;> simp [rectX]
  have hY : (rectY ρ : ℝ) ≠ 0 := by fin_cases ρ <;> simp [rectY]
  simp only [scalar6, rectScalar, add_sub_cancel_left, mul_div_cancel_left₀ _ hX,
    mul_div_cancel_left₀ _ hY]

private theorem vcont_of_line (t : ℕ) (v : Fin (scalarSize 6 t) → ℚ) (L R : Fin 6)
    (hx : (rectL L : ℝ) + rectX L = rectL R) (hb : rectB L = rectB R) (hy : rectY L = rectY R)
    (h : ∀ y : ℝ, scalar6 t v L ⟨rectL R, y⟩ = scalar6 t v R ⟨rectL R, y⟩) (m : ℕ)
    (hm : m < t + 1) : ∑ e ∈ range (t + 1), sc v L e m = sc v R 0 m := by
  have hY : ∀ Y : ℝ, ∑ d ∈ range (t + 1),
      ((∑ e ∈ range (t + 1), (sc v L e d : ℝ)) - sc v R 0 d) * Y ^ d = 0 := by
    intro Y
    have h1 := h (rectB R + rectY R * Y)
    have e1 : (⟨rectL R, rectB R + rectY R * Y⟩ : ℂ) =
        ⟨rectL L + rectX L * 1, rectB L + rectY L * Y⟩ := by rw [hb, hy, mul_one, hx]
    have e2 : (⟨rectL R, rectB R + rectY R * Y⟩ : ℂ) =
        ⟨rectL R + rectX R * 0, rectB R + rectY R * Y⟩ := by rw [mul_zero, add_zero]
    rw [e1, scalar6_at, ← e1, e2, scalar6_at, coeffPoly_one_left, coeffPoly_zero_left] at h1
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
    simpa only [sub_mul] using h1
  have := coeff_eq_zero_of_eval (t + 1) _ hY m hm
  rw [sub_eq_zero] at this
  exact_mod_cast this

private theorem hcont_of_line (t : ℕ) (v : Fin (scalarSize 6 t) → ℚ) (B A : Fin 6)
    (hy : (rectB B : ℝ) + rectY B = rectB A) (hl : rectL B = rectL A) (hx : rectX B = rectX A)
    (h : ∀ x : ℝ, scalar6 t v B ⟨x, rectB A⟩ = scalar6 t v A ⟨x, rectB A⟩) (m : ℕ)
    (hm : m < t + 1) : ∑ d ∈ range (t + 1), sc v B m d = sc v A m 0 := by
  have hX : ∀ X : ℝ, ∑ e ∈ range (t + 1),
      ((∑ d ∈ range (t + 1), (sc v B e d : ℝ)) - sc v A e 0) * X ^ e = 0 := by
    intro X
    have h1 := h (rectL A + rectX A * X)
    have e1 : (⟨rectL A + rectX A * X, rectB A⟩ : ℂ) =
        ⟨rectL B + rectX B * X, rectB B + rectY B * 1⟩ := by rw [hl, hx, mul_one, hy]
    have e2 : (⟨rectL A + rectX A * X, rectB A⟩ : ℂ) =
        ⟨rectL A + rectX A * X, rectB A + rectY A * 0⟩ := by rw [mul_zero, add_zero]
    rw [e1, scalar6_at, ← e1, e2, scalar6_at, coeffPoly_one_bottom, coeffPoly_zero_bottom] at h1
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
    simpa only [sub_mul] using h1
  have := coeff_eq_zero_of_eval (t + 1) _ hX m hm
  rw [sub_eq_zero] at this
  exact_mod_cast this

private theorem pot_corner (i : Cell) (X : ℝ) :
    potential k ξ i ⟨(square i).left + (square i).side * X, (square i).bottom⟩ =
      ∑ e ∈ range (k + 3), (pot k ξ (rk i) e 0 : ℝ) * X ^ e := by
  have h := potential_at (k := k) (ξ := ξ) i X 0
  rw [mul_zero, add_zero] at h
  rw [h, show k + 3 = (k + 2) + 1 from rfl, coeffPoly_zero_bottom]

private theorem sum_zero_pow (n : ℕ) (f : ℕ → ℝ) : ∑ x ∈ range (n + 1), f x * 0 ^ x = f 0 := by
  rw [Finset.sum_range_succ']
  simp

private theorem sum_pot_zero (r : ℕ) :
    ∑ e ∈ range (k + 3), pot k ξ r e 0 = ∑ e ∈ range (k + 3), potBase k ξ r e 0 + shift k ξ r := by
  simp only [pot, Finset.sum_add_distrib, and_true]
  rw [Finset.sum_ite_eq' (range (k + 3)) 0 (fun _ => shift k ξ r), if_pos (by simp)]

@[local simp] private theorem sqL0 : (square 0).left = 0 := rfl
@[local simp] private theorem sqB0 : (square 0).bottom = 0 := rfl
@[local simp] private theorem sqS0 : (square 0).side = 1 := rfl
@[local simp] private theorem rk0 : rk 0 = 0 := rfl
@[local simp] private theorem sqL1 : (square 1).left = 1 := rfl
@[local simp] private theorem sqB1 : (square 1).bottom = 0 := rfl
@[local simp] private theorem sqS1 : (square 1).side = 1 / 2 := rfl
@[local simp] private theorem rk1 : rk 1 = 1 := rfl
@[local simp] private theorem sqL2 : (square 2).left = 3 / 2 := rfl
@[local simp] private theorem sqB2 : (square 2).bottom = 0 := rfl
@[local simp] private theorem sqS2 : (square 2).side = 1 / 2 := rfl
@[local simp] private theorem rk2 : rk 2 = 3 := rfl
@[local simp] private theorem sqL3 : (square 3).left = 3 / 2 := rfl
@[local simp] private theorem sqB3 : (square 3).bottom = 1 / 2 := rfl
@[local simp] private theorem sqS3 : (square 3).side = 1 / 2 := rfl
@[local simp] private theorem rk3 : rk 3 = 4 := rfl
@[local simp] private theorem sqL4 : (square 4).left = 1 := rfl
@[local simp] private theorem sqB4 : (square 4).bottom = 1 / 2 := rfl
@[local simp] private theorem sqS4 : (square 4).side = 1 / 2 := rfl
@[local simp] private theorem rk4 : rk 4 = 2 := rfl

private theorem face_a (hg : ξ ∈ gradientRowKernel k) (y : ℝ) :
    potential k ξ 0 ⟨1, y⟩ = potential k ξ 1 ⟨1, y⟩ := by
  refine eq_on_vline (contDiff_potential 0) (contDiff_potential 1) 1 0 (fun y => ?_) ?_ y
  · rw [gradient_potential hg, gradient_potential hg]
    have h := tan_tie hg 0 1 (by simp [five]) (by norm_num) (by norm_num) (2 * y)
    simp only [cellField, locX, locY]
    norm_num at h ⊢
    convert h using 2
    ring
  · have e0 := pot_corner (k := k) (ξ := ξ) 0 1
    have e1 := pot_corner (k := k) (ξ := ξ) 1 0
    norm_num at e0 e1
    rw [e0, e1, show k + 3 = (k + 2) + 1 from rfl, sum_zero_pow]
    have hq : ∑ e ∈ range (k + 3), pot k ξ 0 e 0 = pot k ξ 1 0 0 := by
      rw [sum_pot_zero]
      simp [pot, potBase, shift]
    exact_mod_cast hq

private theorem face_b (hg : ξ ∈ gradientRowKernel k) (y : ℝ) :
    potential k ξ 0 ⟨1, y⟩ = potential k ξ 4 ⟨1, y⟩ := by
  refine eq_on_vline (contDiff_potential 0) (contDiff_potential 4) 1 (1 / 2) (fun y => ?_) ?_ y
  · rw [gradient_potential hg, gradient_potential hg]
    have h := tan_tie hg 1 2 (by simp [five]) (by norm_num) (by norm_num) (2 * y - 1)
    simp only [cellField, locX, locY]
    norm_num at h ⊢
    convert h using 2
    ring
  · have e0 := potential_at (k := k) (ξ := ξ) 0 1 (1 / 2)
    have e1 := pot_corner (k := k) (ξ := ξ) 4 0
    norm_num at e0 e1
    rw [e0, e1, show k + 3 = (k + 2) + 1 from rfl, sum_zero_pow, coeffPoly_one_left]
    have hp0 : ∀ e d, pot k ξ 0 e d = potBase k ξ 0 e d := fun e d => by simp [pot, shift]
    have hq : ∑ d ∈ range (k + 3), (∑ e ∈ range (k + 3), pot k ξ 0 e d) * (1 / 2) ^ d =
        pot k ξ 2 0 0 := by
      simp only [hp0]
      rw [show pot k ξ 2 0 0 = ∑ e ∈ range (k + 3), ∑ d ∈ range (k + 3), potBase k ξ 0 e d / 2 ^ d
        by simp [pot, potBase, shift], Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ => by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun d _ => by rw [one_div, div_eq_mul_inv, inv_pow]
    have hq' := congrArg (fun q : ℚ => (q : ℝ)) hq
    push_cast at hq'
    convert hq' using 2

private theorem face_c (hg : ξ ∈ gradientRowKernel k) (y : ℝ) :
    potential k ξ 1 ⟨3 / 2, y⟩ = potential k ξ 2 ⟨3 / 2, y⟩ := by
  refine eq_on_vline (contDiff_potential 1) (contDiff_potential 2) (3 / 2) 0 (fun y => ?_) ?_ y
  · rw [gradient_potential hg, gradient_potential hg]
    have h := tan_none hg 1 3 (by simp [five]) (by norm_num) (by norm_num) (by norm_num) (2 * y)
    simp only [cellField, locX, locY]
    norm_num at h ⊢
    convert h using 2 <;> ring
  · have e0 := pot_corner (k := k) (ξ := ξ) 1 1
    have e1 := pot_corner (k := k) (ξ := ξ) 2 0
    norm_num at e0 e1
    rw [e0, e1, show k + 3 = (k + 2) + 1 from rfl, sum_zero_pow]
    have hq : ∑ e ∈ range (k + 3), pot k ξ 1 e 0 = pot k ξ 3 0 0 := by
      rw [sum_pot_zero]
      simp [pot, potBase, shift]
    exact_mod_cast hq

private theorem face_d (hg : ξ ∈ gradientRowKernel k) (y : ℝ) :
    potential k ξ 4 ⟨3 / 2, y⟩ = potential k ξ 3 ⟨3 / 2, y⟩ := by
  refine eq_on_vline (contDiff_potential 4) (contDiff_potential 3) (3 / 2) (1 / 2)
    (fun y => ?_) ?_ y
  · rw [gradient_potential hg, gradient_potential hg]
    have h := tan_none hg 2 4 (by simp [five]) (by norm_num) (by norm_num) (by norm_num)
      (2 * y - 1)
    simp only [cellField, locX, locY]
    norm_num at h ⊢
    convert h using 2 <;> ring
  · have e0 := pot_corner (k := k) (ξ := ξ) 4 1
    have e1 := pot_corner (k := k) (ξ := ξ) 3 0
    norm_num at e0 e1
    rw [e0, e1, show k + 3 = (k + 2) + 1 from rfl, sum_zero_pow]
    have hq : ∑ e ∈ range (k + 3), pot k ξ 2 e 0 = pot k ξ 4 0 0 := by
      rw [sum_pot_zero]
      simp [pot, potBase, shift]
    exact_mod_cast hq

private theorem face_e (hg : ξ ∈ gradientRowKernel k) (x : ℝ) :
    potential k ξ 1 ⟨x, 1 / 2⟩ = potential k ξ 4 ⟨x, 1 / 2⟩ := by
  refine eq_on_hline (contDiff_potential 1) (contDiff_potential 4) (1 / 2) 1 (fun x => ?_) ?_ x
  · rw [gradient_potential hg, gradient_potential hg]
    have h := tan_h hg 1 2 (by simp [five]) (by norm_num) (by norm_num) (by norm_num)
      (2 * (x - 1))
    simp only [cellField, locX, locY]
    norm_num at h ⊢
    convert h using 2 <;> ring
  · rw [← face_a hg, face_b hg]

private theorem face_f (hg : ξ ∈ gradientRowKernel k) (x : ℝ) :
    potential k ξ 2 ⟨x, 1 / 2⟩ = potential k ξ 3 ⟨x, 1 / 2⟩ := by
  refine eq_on_hline (contDiff_potential 2) (contDiff_potential 3) (1 / 2) (3 / 2)
    (fun x => ?_) ?_ x
  · rw [gradient_potential hg, gradient_potential hg]
    have h := tan_h hg 3 4 (by simp [five]) (by norm_num) (by norm_num) (by norm_num)
      (2 * (x - 3 / 2))
    simp only [cellField, locX, locY]
    norm_num at h ⊢
    convert h using 2 <;> ring
  · rw [← face_c hg, face_e hg, face_d hg]

private theorem potScalar_mem (hg : ξ ∈ gradientRowKernel k) :
    potScalar k ξ ∈ LinearMap.ker (continuityMatrix (k + 2)).mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  funext i
  rw [Pi.zero_apply]
  have hs : (continuityMatrix (k + 2) *ᵥ potScalar k ξ) i =
      ∑ ρ ∈ range 6, ∑ e ∈ range (k + 2 + 1), ∑ d ∈ range (k + 2 + 1),
        ((continuityRows (k + 2)).get i).entry ρ e d * sc (potScalar k ξ) ρ e d :=
    sum_scalar 6 (k + 2) ((continuityRows (k + 2)).get i).entry (potScalar k ξ)
  rw [hs]
  have hrow := List.get_mem (continuityRows (k + 2)) i
  generalize (continuityRows (k + 2)).get i = row at hrow ⊢
  simp only [continuityRows, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    six, List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with ⟨f, hf, m, hm, rfl⟩ | ⟨f, hf, m, hm, rfl⟩
  · rcases hf with rfl | rfl | rfl | rfl <;> simp only [ScalarRow.entry] <;>
      rw [scalar_cslice _ _ _ _ (by norm_num) (by norm_num) (by norm_num) hm, sub_eq_zero]
    · refine vcont_of_line _ _ 0 2 (by simp [rectL, rectX]) rfl rfl (fun y => ?_) m hm
      rw [scalar6_potScalar, scalar6_potScalar, show ((rectL 2 : ℚ) : ℝ) = 1 by simp [rectL]]
      exact face_a hg y
    · refine vcont_of_line _ _ 1 3 (by simp [rectL, rectX]) rfl rfl (fun y => ?_) m hm
      rw [scalar6_potScalar, scalar6_potScalar, show ((rectL 3 : ℚ) : ℝ) = 1 by simp [rectL]]
      exact face_b hg y
    · refine vcont_of_line _ _ 2 4 (by simp [rectL, rectX]; norm_num) rfl rfl (fun y => ?_) m hm
      rw [scalar6_potScalar, scalar6_potScalar,
        show ((rectL 4 : ℚ) : ℝ) = 3 / 2 by simp [rectL]]
      exact face_c hg y
    · refine vcont_of_line _ _ 3 5 (by simp [rectL, rectX]; norm_num) rfl rfl (fun y => ?_) m hm
      rw [scalar6_potScalar, scalar6_potScalar,
        show ((rectL 5 : ℚ) : ℝ) = 3 / 2 by simp [rectL]]
      exact face_d hg y
  · rcases hf with rfl | rfl | rfl <;> simp only [ScalarRow.entry] <;>
      rw [scalar_hslice _ _ _ _ (by norm_num) (by norm_num) (by norm_num) hm, sub_eq_zero]
    · refine hcont_of_line _ _ 0 1 (by simp [rectB, rectY]) rfl rfl (fun x => ?_) m hm
      rw [scalar6_potScalar, scalar6_potScalar]
      rfl
    · refine hcont_of_line _ _ 2 3 (by simp [rectB, rectY]) rfl rfl (fun x => ?_) m hm
      rw [scalar6_potScalar, scalar6_potScalar,
        show ((rectB 3 : ℚ) : ℝ) = 1 / 2 by simp [rectB]]
      exact face_e hg x
    · refine hcont_of_line _ _ 4 5 (by simp [rectB, rectY]) rfl rfl (fun x => ?_) m hm
      rw [scalar6_potScalar, scalar6_potScalar,
        show ((rectB 5 : ℚ) : ℝ) = 1 / 2 by simp [rectB]]
      exact face_f hg x

/-! ### The gradient converse -/

/-- Gradient converse, rows to weak kernel: for every `k` and every `ξ ∈ gradientRowKernel k`,
`evalRTk k ξ` lies in `RT0Weak.weakKernelᗮ`. It is the broken gradient of a scalar of
`ker continuityMatrix (k + 2)`, the cell potentials glued by constant shifts. -/
theorem orthogonal_of_gradientRowKernel (hg : ξ ∈ gradientRowKernel k) :
    evalRTk k ξ ∈ RectangularSweep.RT0Weak.weakKernelᗮ := by
  rw [← scalarGradient6_potScalar hg]
  exact six_gradient_mem_orthogonal (k + 2) (potScalar_mem hg)

/-- Gradient characterization: for every `k` and every `ξ ∈ rtSpace five k`, `evalRTk k ξ` lies in
`RT0Weak.weakKernelᗮ` if and only if `ξ ∈ gradientKernel k`. -/
theorem orthogonal_iff_gradientKernel (hξ : ξ ∈ rtSpace five k) :
    evalRTk k ξ ∈ RectangularSweep.RT0Weak.weakKernelᗮ ↔ ξ ∈ gradientKernel k :=
  ⟨gradientKernel_of_orthogonal hξ, fun hg =>
    orthogonal_of_gradientRowKernel (gradientKernel_le_gradientRowKernel k hg)⟩

/-- For every `k`, `gradientKernel k` is the set of fields of `rtSpace five k` whose evaluation
lies in `RT0Weak.weakKernelᗮ`. -/
theorem gradientKernel_iff :
    ξ ∈ gradientKernel k ↔
      ξ ∈ rtSpace five k ∧ evalRTk k ξ ∈ RectangularSweep.RT0Weak.weakKernelᗮ :=
  ⟨fun hg => ⟨padded_le_rtSpace five k _ hg,
    orthogonal_of_gradientRowKernel (gradientKernel_le_gradientRowKernel k hg)⟩,
    fun h => gradientKernel_of_orthogonal h.1 h.2⟩

/-! ### Controls -/

/-- The coefficients at `k = 0` of the field `(y, x)` written in the reference coordinates of each
cell: `(B + hY, L + hX)` on the cell with lower left corner `(L, B)` and side `h`. The coefficient
of `Y` in the first component is a padding coefficient. -/
def xyField : Fin (fieldSize five.rects.length 0) → ℚ :=
  toVec _ [(1, 1), (6, 1), (9, 1 / 2), (12, 1), (14, 1 / 2), (16, 1 / 2), (17, 1 / 2), (20, 1),
    (22, 1 / 2), (25, 1 / 2), (28, 3 / 2), (30, 1 / 2), (32, 1 / 2), (33, 1 / 2), (36, 3 / 2),
    (38, 1 / 2)]

/-- Control for `orthogonal_iff_gradientKernel`: `ξ ∈ rtSpace five k` is needed. At `k = 0`,
`xyField` satisfies every row of `gradientRows five 0`, lies outside `rtSpace five 0`, and its
evaluation lies in `RT0Weak.weakKernelᗮ`, while it is outside `gradientKernel 0`. -/
theorem orthogonal_iff_needs_rtSpace :
    xyField ∈ gradientRowKernel 0 ∧ xyField ∉ rtSpace five 0 ∧
      evalRTk 0 xyField ∈ RectangularSweep.RT0Weak.weakKernelᗮ ∧ xyField ∉ gradientKernel 0 := by
  have hg : xyField ∈ gradientRowKernel 0 := by
    rw [gradientRowKernel, rowMatrix_eq_listMatrix]
    exact toVec_mem_ker (fieldEnt five 0) _ _ _ (by decide +kernel)
  have hrt : xyField ∉ rtSpace five 0 := by
    intro h
    have := fc_padA 0 xyField h 0 0 (by norm_num) (by norm_num)
    revert this
    decide +kernel
  exact ⟨hg, hrt, orthogonal_of_gradientRowKernel hg,
    fun h => hrt (padded_le_rtSpace five 0 _ h)⟩

/-- The field `0` on `C0`, `(0, 1)` on `K00, K10` and `(0, -1)` on `K01, K11`, at `k = 0`. -/
def tieTanControl : Fin (fieldSize five.rects.length 0) → ℚ :=
  toVec _ [(12, 1), (28, 1), (20, -1), (36, -1)]

/-- The tangential rows of the two hanging halves of `x = 1` at `k = 0`. -/
def tiedTangentialRows : List Row :=
  [.vtrace 0 1 (some 0) 1 0, .vtrace 0 1 (some 0) 1 1, .vtrace 0 2 (some 1) 1 0,
    .vtrace 0 2 (some 1) 1 1]

/-- Control for `orthogonal_iff_gradientKernel`: the tangential rows are needed on each hanging
half. At `k = 0`, `tieTanControl` lies in `rtSpace five 0` and satisfies every row of
`gradientRows five 0` outside `tiedTangentialRows`. Its two tied rows of degree `0` are `-1` and
`1`, while its whole-edge tangential moment of degree `0` on `x = 1`, the whole-edge row
`.mortar 0 1 2 0` on `rot90 0 tieTanControl`, is `0`. Its evaluation is not in
`RT0Weak.weakKernelᗮ`. -/
theorem tangential_rows_per_half :
    tieTanControl ∈ rtSpace five 0 ∧
      (∀ row ∈ gradientRows five 0, row ∉ tiedTangentialRows →
        rowValue five 0 row tieTanControl = 0) ∧
      rowValue five 0 (.vtrace 0 1 (some 0) 1 0) tieTanControl = -1 ∧
      rowValue five 0 (.vtrace 0 2 (some 1) 1 0) tieTanControl = 1 ∧
      rowValue five 0 (.mortar 0 1 2 0) (rot90 0 tieTanControl) = 0 ∧
      tieTanControl ∉ gradientKernel 0 ∧
      evalRTk 0 tieTanControl ∉ RectangularSweep.RT0Weak.weakKernelᗮ := by
  have hrt : tieTanControl ∈ rtSpace five 0 :=
    toVec_mem_ker (fieldEnt five 0) (padRows five.rects.length 0) _ _ (by decide +kernel)
  have hlow : rowValue five 0 (.vtrace 0 1 (some 0) 1 0) tieTanControl = -1 := by
    decide +kernel
  have hng : tieTanControl ∉ gradientKernel 0 := by
    intro h
    have h0 := rowValue_eq_zero_of_mem five 0 _ _ (gradientKernel_le_gradientRowKernel 0 h)
      (.vtrace 0 1 (some 0) 1 0) (by decide)
    rw [hlow] at h0
    norm_num at h0
  exact ⟨hrt, by decide +kernel, hlow, by decide +kernel, by decide +kernel, hng,
    fun h => hng ((orthogonal_iff_gradientKernel hrt).mp h)⟩

end

end Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic
