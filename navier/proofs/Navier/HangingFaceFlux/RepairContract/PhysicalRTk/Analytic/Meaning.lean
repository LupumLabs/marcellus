import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic.Faces
import Navier.HangingFaceFlux.RepairContract.PhysicalRTk.GreenSix

/-! The analytic meaning of the exact order-k patch work.

`pairMatrix5_meaning`: for every `k, p`, every padded `ξ` and every coefficient vector `v` of a
broken five-cell scalar, the work `v ⬝ᵥ (pairMatrix5 k p *ᵥ ξ)` is the L² pairing in
`RectangularSweep.Broken V` of `scalarGradient5 p v`, the cell gradients of the polynomial scalar
`scalar5 p v`, with `evalRTk k ξ`. `pairMatrix_meaning`: the same for `pairMatrix k t` and the six
rectangles `R00, R01, K00, K01, K10, K11`, with `scalarGradient6 t v` the broken gradient
`grad6 t v`, split on `C0` at the seam `y = 1/2`. Both rest on `integral_rect_pair`, the monomial
moment formula on a rectangle with positive sides, and the second on `cellField_eq_piece`, the
field of `C0` on `R00` and `R01` with the tie coefficients `pieceField`.

`patch_green_meaning` and `six_green_meaning` transport `patch_green_identity` and
`six_green_identity` through these equalities, with the same hypotheses: `ξ ∈ rtSpace five k`, and
`v ∈ ker tiedMatrix p`, or `v ∈ ker continuityMatrix t`.

Controls: `integral_rect_pair_needs_pos` (a side of length `0` breaks the moment formula);
`pairMatrix5_meaning_needs_hy` (the work with the reference-cell entries `pairEntry5Ref`, which
omit the side lengths, is not the physical pairing at `k = 0`, `p = 1`);
`patch_green_meaning_needs_rtSpace`, `patch_green_meaning_needs_tie`,
`six_green_meaning_needs_rtSpace` and `six_green_meaning_needs_continuity` (without either
hypothesis the identity fails at `k = 0` against a scalar of degree `0`). -/

open MeasureTheory Set Finset Matrix

namespace Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic

open RectangularSweep (Cell Broken)
open RectangularSweep.Reflection (V square)
open FrozenTrace (Square gradient dot)

noncomputable section

/-! ### Polynomials on a rectangle -/

/-- The polynomial `Σ_{a, b < n} A a b XᵃYᵇ`. -/
def coeffPoly (n : ℕ) (A : ℕ → ℕ → ℝ) (X Y : ℝ) : ℝ :=
  ∑ a ∈ range n, ∑ b ∈ range n, A a b * X ^ a * Y ^ b

/-- The half-open rectangle `(l, l + hx] × (b, b + hy]`. -/
def rect (l b hx hy : ℝ) : Set ℂ := Ioc l (l + hx) ×ℂ Ioc b (b + hy)

/-- The scalar with coefficients `S` in the reference coordinates of `rect l b hx hy`. -/
def rectScalar (n : ℕ) (S : ℕ → ℕ → ℝ) (l b hx hy : ℝ) (z : ℂ) : ℝ :=
  coeffPoly n S ((z.re - l) / hx) ((z.im - b) / hy)

/-- The field with coefficients `A0, A1` in the reference coordinates of `rect l b hx hy`. -/
def rectField (n : ℕ) (A0 A1 : ℕ → ℕ → ℝ) (l b hx hy : ℝ) (z : ℂ) : ℂ :=
  ⟨coeffPoly n A0 ((z.re - l) / hx) ((z.im - b) / hy),
    coeffPoly n A1 ((z.re - l) / hx) ((z.im - b) / hy)⟩

theorem contDiff_rectScalar (n : ℕ) (S : ℕ → ℕ → ℝ) (l b hx hy : ℝ) :
    ContDiff ℝ 1 (rectScalar n S l b hx hy) := by
  have hre : ContDiff ℝ 1 (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ 1 (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  unfold rectScalar coeffPoly
  fun_prop

theorem continuous_rectField (n : ℕ) (A0 A1 : ℕ → ℕ → ℝ) (l b hx hy : ℝ) :
    Continuous (rectField n A0 A1 l b hx hy) := by
  have hre : Continuous (fun z : ℂ => z.re) := Complex.continuous_re
  have him : Continuous (fun z : ℂ => z.im) := Complex.continuous_im
  change Continuous fun z : ℂ => Complex.equivRealProdCLM.symm
    (coeffPoly n A0 ((z.re - l) / hx) ((z.im - b) / hy),
      coeffPoly n A1 ((z.re - l) / hx) ((z.im - b) / hy))
  unfold coeffPoly
  fun_prop

/-- `∂_X` of `coeffPoly`. -/
private def dXc (n : ℕ) (A : ℕ → ℕ → ℝ) (X Y : ℝ) : ℝ :=
  ∑ a ∈ range n, ∑ b ∈ range n, A a b * ((a : ℝ) * X ^ (a - 1)) * Y ^ b

/-- `∂_Y` of `coeffPoly`. -/
private def dYc (n : ℕ) (A : ℕ → ℕ → ℝ) (X Y : ℝ) : ℝ :=
  ∑ a ∈ range n, ∑ b ∈ range n, A a b * X ^ a * ((b : ℝ) * Y ^ (b - 1))

private theorem hasDerivAt_coeffPoly_X (n : ℕ) (A : ℕ → ℕ → ℝ) (X0 Y0 h : ℝ) :
    HasDerivAt (fun t : ℝ => coeffPoly n A (X0 + t / h) Y0) (dXc n A X0 Y0 / h) 0 := by
  unfold coeffPoly dXc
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

private theorem hasDerivAt_coeffPoly_Y (n : ℕ) (A : ℕ → ℕ → ℝ) (X0 Y0 h : ℝ) :
    HasDerivAt (fun t : ℝ => coeffPoly n A X0 (Y0 + t / h)) (dYc n A X0 Y0 / h) 0 := by
  unfold coeffPoly dYc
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

private theorem gradient_rectScalar (n : ℕ) (S : ℕ → ℕ → ℝ) (l b hx hy : ℝ) (z : ℂ) :
    gradient (rectScalar n S l b hx hy) z =
      ⟨dXc n S ((z.re - l) / hx) ((z.im - b) / hy) / hx,
        dYc n S ((z.re - l) / hx) ((z.im - b) / hy) / hy⟩ := by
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
  have u1 := c1.unique (hasDerivAt_coeffPoly_X n S _ _ hx)
  have uI := cI.unique (hasDerivAt_coeffPoly_Y n S _ _ hy)
  apply Complex.ext
  · simpa [gradient] using u1
  · simpa [gradient] using uI

/-! ### Integrals on a rectangle -/

theorem integrableOn_rect {f : ℂ → ℝ} (hf : Continuous f) (l b hx hy : ℝ) :
    IntegrableOn f (rect l b hx hy) := by
  have hc : IsCompact (Icc l (l + hx) ×ℂ Icc b (b + hy)) := isCompact_Icc.reProdIm isCompact_Icc
  exact (hf.continuousOn.integrableOn_compact hc).mono_set
    fun z hz => ⟨Ioc_subset_Icc_self hz.1, Ioc_subset_Icc_self hz.2⟩

/-- `∫ₗ^{l+h} ((x-l)/h)ⁿ dx = h/(n+1)`, for every real `h`. -/
theorem integral_ref_pow (l h : ℝ) (n : ℕ) :
    ∫ x in l..l + h, ((x - l) / h) ^ n = h / (n + 1) := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have e : (fun x : ℝ => ((x - l) / h) ^ n) = fun x => (fun t : ℝ => t ^ n) (x / h - l / h) :=
    funext fun x => by simp only [sub_div]
  rw [e, intervalIntegral.integral_comp_div_sub (fun t : ℝ => t ^ n) hh (l / h)]
  have hb0 : l / h - l / h = 0 := sub_self _
  have hb1 : (l + h) / h - l / h = 1 := by field_simp; ring
  rw [hb0, hb1, integral_pow, smul_eq_mul]
  simp [div_eq_mul_inv]

private theorem integral_rect_separated (l b hx hy : ℝ) (hx0 : 0 ≤ hx) (hy0 : 0 ≤ hy)
    (g h : ℝ → ℝ) :
    ∫ z in rect l b hx hy, g z.re * h z.im =
      (∫ x in l..l + hx, g x) * ∫ y in b..b + hy, h y := by
  rw [rect, RectGrid.integral_reProdIm_eq_prod, intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_of_le (by linarith)]
  exact setIntegral_prod_mul g h _ _

private theorem integral_rect_monomial {l b hx hy : ℝ} (hx0 : 0 < hx) (hy0 : 0 < hy) (p r : ℕ) :
    ∫ z in rect l b hx hy, ((z.re - l) / hx) ^ p * ((z.im - b) / hy) ^ r =
      hx * hy / ((p + 1) * (r + 1)) := by
  rw [integral_rect_separated l b hx hy hx0.le hy0.le (fun x => ((x - l) / hx) ^ p)
    (fun y => ((y - b) / hy) ^ r), integral_ref_pow, integral_ref_pow]
  field_simp

private theorem quad_mul (q n : ℕ) (f g : ℕ → ℕ → ℝ) (c : ℝ) :
    (∑ e ∈ range q, ∑ d ∈ range q, f e d) / c * ∑ a ∈ range n, ∑ m ∈ range n, g a m =
      ∑ e ∈ range q, ∑ d ∈ range q, ∑ a ∈ range n, ∑ m ∈ range n, f e d / c * g a m := by
  rw [Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]

/-- The pairing on a rectangle with positive sides `hx, hy` of the gradient of a polynomial scalar
with a polynomial field, as the monomial moment formula in the coefficients. -/
theorem integral_rect_pair {l b hx hy : ℝ} (hx0 : 0 < hx) (hy0 : 0 < hy) (n q : ℕ)
    (A0 A1 S : ℕ → ℕ → ℝ) :
    ∫ z in rect l b hx hy, dot (gradient (rectScalar q S l b hx hy) z)
        (rectField n A0 A1 l b hx hy z) =
      ∑ e ∈ range q, ∑ d ∈ range q, S e d * ∑ a ∈ range n, ∑ m ∈ range n,
        (A0 a m * (hy * e / ((a + e) * (m + d + 1))) +
          A1 a m * (hx * d / ((a + e + 1) * (m + d)))) := by
  set X : ℂ → ℝ := fun z => (z.re - l) / hx with hX
  set Y : ℂ → ℝ := fun z => (z.im - b) / hy with hY
  have cX : Continuous X := (Complex.continuous_re.sub continuous_const).div_const _
  have cY : Continuous Y := (Complex.continuous_im.sub continuous_const).div_const _
  set T : ℕ → ℕ → ℕ → ℕ → ℂ → ℝ := fun e d a m z =>
    S e d * A0 a m * ((e : ℝ) / hx) * (X z ^ (a + (e - 1)) * Y z ^ (m + d)) +
      S e d * A1 a m * ((d : ℝ) / hy) * (X z ^ (a + e) * Y z ^ (m + (d - 1))) with hT
  have hpt : ∀ z, dot (gradient (rectScalar q S l b hx hy) z) (rectField n A0 A1 l b hx hy z) =
      ∑ e ∈ range q, ∑ d ∈ range q, ∑ a ∈ range n, ∑ m ∈ range n, T e d a m z := by
    intro z
    rw [gradient_rectScalar]
    simp only [dot, rectField]
    unfold dXc dYc coeffPoly
    rw [quad_mul, quad_mul]
    simp only [hT, Finset.sum_add_distrib]
    congr 1 <;>
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ =>
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_ <;>
      simp only [hX, hY] <;> ring
  have cT : ∀ e d a m, Continuous (T e d a m) := fun e d a m => by
    simp only [hT]
    fun_prop
  simp_rw [hpt]
  rw [integral_finsetSum _ fun e _ => integrable_finsetSum _ fun d _ =>
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun m _ =>
      integrableOn_rect (cT e d a m) l b hx hy]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [integral_finsetSum _ fun d _ => integrable_finsetSum _ fun a _ =>
    integrable_finsetSum _ fun m _ => integrableOn_rect (cT e d a m) l b hx hy]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun m _ =>
    integrableOn_rect (cT e d a m) l b hx hy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun m _ => integrableOn_rect (cT e d a m) l b hx hy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [hT]
  rw [MeasureTheory.integral_add (integrableOn_rect (by fun_prop) l b hx hy)
    (integrableOn_rect (by fun_prop) l b hx hy), integral_const_mul, integral_const_mul,
    integral_rect_monomial hx0 hy0, integral_rect_monomial hx0 hy0]
  rcases Nat.eq_zero_or_pos e with he | he <;> rcases Nat.eq_zero_or_pos d with hd | hd
  · subst he; subst hd; simp
  · subst he
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  · subst hd
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  · obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

/-- Control for `integral_rect_pair`: positivity of both sides is needed. With `hx = 0`, or with
`hy = 0`, the rectangle is empty and the pairing is `0`, while the formula gives `1`: for the
scalar `X` against the field `(1, 0)`, and for the scalar `Y` against the field `(0, 1)`. -/
theorem integral_rect_pair_needs_pos :
    (∫ z in rect 0 0 0 1, dot (gradient (rectScalar 2 (fun e d => if e = 1 ∧ d = 0 then 1 else 0)
        0 0 0 1) z) (rectField 1 (fun _ _ => 1) (fun _ _ => 0) 0 0 0 1 z)) = 0 ∧
      (∑ e ∈ range 2, ∑ d ∈ range 2, (if e = 1 ∧ d = 0 then (1 : ℝ) else 0) *
        ∑ a ∈ range 1, ∑ m ∈ range 1, ((1 : ℝ) * (1 * e / ((a + e) * (m + d + 1))) +
          0 * (0 * d / ((a + e + 1) * (m + d))))) = 1 ∧
      (∫ z in rect 0 0 1 0, dot (gradient (rectScalar 2 (fun e d => if e = 0 ∧ d = 1 then 1 else 0)
        0 0 1 0) z) (rectField 1 (fun _ _ => 0) (fun _ _ => 1) 0 0 1 0 z)) = 0 ∧
      (∑ e ∈ range 2, ∑ d ∈ range 2, (if e = 0 ∧ d = 1 then (1 : ℝ) else 0) *
        ∑ a ∈ range 1, ∑ m ∈ range 1, ((0 : ℝ) * (0 * e / ((a + e) * (m + d + 1))) +
          1 * (1 * d / ((a + e + 1) * (m + d))))) = 1 := by
  refine ⟨?_, by norm_num [Finset.sum_range_succ], ?_, by norm_num [Finset.sum_range_succ]⟩
  · have : rect 0 0 0 1 = ∅ := by simp [rect]
    rw [this, Measure.restrict_empty, integral_zero_measure]
  · have : rect 0 0 1 0 = ∅ := by simp [rect]
    rw [this, Measure.restrict_empty, integral_zero_measure]

/-! ### The five cells -/

theorem cellField_eq_rectField (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (i : Cell) : cellField k ξ i = rectField (k + 2) (fun a b => (fc ξ (rk i) 0 a b : ℝ))
      (fun a b => (fc ξ (rk i) 1 a b : ℝ)) (square i).left (square i).bottom (square i).side
      (square i).side := rfl

theorem cell_eq_rect (i : Cell) :
    (square i).cell = rect (square i).left (square i).bottom (square i).side (square i).side := rfl

theorem memLp_gradient {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (i : Cell) :
    MemLp (gradient u) 2 (volume.restrict (square i).cell) :=
  (memLp_two_iff_integrable_sq_norm (continuous_gradient hu).aestronglyMeasurable).2
    ((square i).integrable_cell ((continuous_gradient hu).norm.pow 2).continuousOn)

/-- The polynomial scalar of sweep cell `i` of a broken five-cell coefficient vector, in the
reference coordinates of the cell, as a function on all of `ℂ`. -/
def scalar5 (p : ℕ) (v : Fin (scalarSize 5 p) → ℚ) (i : Cell) : ℂ → ℝ :=
  rectScalar (p + 1) (fun e d => (sc v (rk i) e d : ℝ)) (square i).left (square i).bottom
    (square i).side (square i).side

theorem contDiff_scalar5 (p : ℕ) (v : Fin (scalarSize 5 p) → ℚ) (i : Cell) :
    ContDiff ℝ 1 (scalar5 p v i) := contDiff_rectScalar _ _ _ _ _ _

/-- The L² classes of the cell gradients of a broken five-cell scalar. -/
def scalarGradient5 (p : ℕ) (v : Fin (scalarSize 5 p) → ℚ) : Broken V :=
  WithLp.toLp 2 fun i => (memLp_gradient (contDiff_scalar5 p v i) i).toLp
    (gradient (scalar5 p v i))

theorem inner_scalarGradient5 (p : ℕ) (v : Fin (scalarSize 5 p) → ℚ) (k : ℕ)
    (ξ : Fin (fieldSize five.rects.length k) → ℚ) :
    inner ℝ (scalarGradient5 p v) (evalRTk k ξ) =
      ∑ i, ∫ z in (square i).cell, dot (gradient (scalar5 p v i) z) (cellField k ξ i z) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(memLp_gradient (contDiff_scalar5 p v i) i).coeFn_toLp,
    evalRTk_ae k ξ i] with z hg hp
  simp only [scalarGradient5, PiLp.toLp_apply]
  rw [hg, hp]
  simp [dot, Complex.inner, Complex.mul_re, mul_comm]

/-- Analytic meaning of the five-cell work: for every `k, p`, every padded `ξ` and every broken
five-cell scalar `v`, the `pairMatrix5` work is the physical L² pairing of the cell gradients of
`v` with `evalRTk k ξ`. -/
theorem pairMatrix5_meaning (k p : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (v : Fin (scalarSize 5 p) → ℚ) :
    ((v ⬝ᵥ (pairMatrix5 k p *ᵥ ξ) : ℚ) : ℝ) = inner ℝ (scalarGradient5 p v) (evalRTk k ξ) := by
  rw [inner_scalarGradient5, work_eq_sum pairEntry5 (pairMatrix5 k p) (fun _ _ => rfl) ξ v]
  have hcell : ∀ i : Cell, ∫ z in (square i).cell,
      dot (gradient (scalar5 p v i) z) (cellField k ξ i z) =
      ((∑ e ∈ range (p + 1), ∑ d ∈ range (p + 1),
        (∑ r ∈ range 5, ∑ c ∈ range 2, ∑ a ∈ range (k + 2), ∑ b ∈ range (k + 2),
          pairEntry5 r c a b (rk i) e d * fc ξ r c a b) * sc v (rk i) e d : ℚ) : ℝ) := by
    intro i
    rw [cellField_eq_rectField, cell_eq_rect]
    unfold scalar5
    rw [integral_rect_pair (square i).side_pos (square i).side_pos]
    simp only [pairEntry5_sum k (rk i) (rk_lt i) ξ]
    push_cast
    simp only [← side_hx i, ← side_hy i]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => mul_comm _ _
  rw [Fin.sum_univ_five]
  simp only [hcell]
  rw [sum_range_five]
  push_cast
  simp only [rk, Matrix.cons_val]
  ring

/-! ### The six rectangles -/

/-- Left ends of the six rectangles `R00, R01, K00, K01, K10, K11`. -/
def rectL : Fin 6 → ℚ := ![0, 0, 1, 1, 3/2, 3/2]

/-- Bottom ends of the six rectangles. -/
def rectB : Fin 6 → ℚ := ![0, 1/2, 0, 1/2, 0, 1/2]

/-- Widths of the six rectangles. -/
def rectX : Fin 6 → ℚ := ![1, 1, 1/2, 1/2, 1/2, 1/2]

/-- Heights of the six rectangles. -/
def rectY : Fin 6 → ℚ := ![1/2, 1/2, 1/2, 1/2, 1/2, 1/2]

/-- The sweep cell holding each rectangle. -/
def cellOf6 : Fin 6 → Cell := ![0, 0, 1, 4, 2, 3]

theorem rectX_eq (ρ : Fin 6) : rectX ρ = six.hx ρ := by
  fin_cases ρ <;> simp [rectX, Mesh.hx, six]

theorem rectY_eq (ρ : Fin 6) : rectY ρ = six.hy ρ := by
  fin_cases ρ <;> simp [rectY, Mesh.hy, six]

theorem rectX_pos (ρ : Fin 6) : (0 : ℝ) < rectX ρ := by
  fin_cases ρ <;> simp [rectX]

theorem rectY_pos (ρ : Fin 6) : (0 : ℝ) < rectY ρ := by
  fin_cases ρ <;> simp [rectY]

/-- The polynomial scalar of rectangle `ρ` of a broken six-rectangle coefficient vector, in the
reference coordinates of the rectangle, as a function on all of `ℂ`. -/
def scalar6 (t : ℕ) (v : Fin (scalarSize 6 t) → ℚ) (ρ : Fin 6) : ℂ → ℝ :=
  rectScalar (t + 1) (fun e d => (sc v ρ e d : ℝ)) (rectL ρ) (rectB ρ) (rectX ρ) (rectY ρ)

theorem contDiff_scalar6 (t : ℕ) (v : Fin (scalarSize 6 t) → ℚ) (ρ : Fin 6) :
    ContDiff ℝ 1 (scalar6 t v ρ) := contDiff_rectScalar _ _ _ _ _ _

private theorem fieldPoly_tie (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (j c : ℕ)
    (hj : j ≤ 1) (X Y : ℝ) : fieldPoly k ξ 0 c X (((j : ℝ) + Y) / 2) =
      coeffPoly (k + 2) (fun a m => (pieceField k ξ c j a m : ℝ)) X Y := by
  unfold fieldPoly coeffPoly
  simp only [pieceField, if_pos hj]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ∀ b ∈ range (k + 2), (fc ξ 0 c a b : ℝ) * X ^ a * (((j : ℝ) + Y) / 2) ^ b =
      ∑ m ∈ range (k + 2), (fc ξ 0 c a b : ℝ) * (tieCoeff (some j) b m : ℝ) * X ^ a * Y ^ m := by
    intro b hb
    rw [← tie_sum j b (k + 2) (Finset.mem_range.mp hb) Y, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]

/-- For each of the six rectangles, the polynomial field of its cell is, on all of `ℂ`, the
polynomial field with the coefficients `pieceField` in the reference coordinates of the
rectangle. -/
theorem cellField_eq_piece (k : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ) (ρ : Fin 6)
    (z : ℂ) : cellField k ξ (cellOf6 ρ) z = rectField (k + 2)
      (fun a m => (pieceField k ξ 0 ρ a m : ℝ)) (fun a m => (pieceField k ξ 1 ρ a m : ℝ))
      (rectL ρ) (rectB ρ) (rectX ρ) (rectY ρ) z := by
  have half : ∀ j : ℕ, j ≤ 1 → ∀ c, fieldPoly k ξ 0 c z.re z.im =
      coeffPoly (k + 2) (fun a m => (pieceField k ξ c j a m : ℝ)) z.re
        ((z.im - (j : ℝ) / 2) / (1 / 2)) := by
    intro j hj c
    rw [← fieldPoly_tie k ξ j c hj]
    congr 1
    ring
  fin_cases ρ
  · apply Complex.ext
    · simpa [cellField, rectField, cellOf6, rk, locX, locY, square, rectL, rectB, rectX, rectY]
        using half 0 (by norm_num) 0
    · simpa [cellField, rectField, cellOf6, rk, locX, locY, square, rectL, rectB, rectX, rectY]
        using half 0 (by norm_num) 1
  · apply Complex.ext
    · simpa [cellField, rectField, cellOf6, rk, locX, locY, square, rectL, rectB, rectX, rectY]
        using half 1 (by norm_num) 0
    · simpa [cellField, rectField, cellOf6, rk, locX, locY, square, rectL, rectB, rectX, rectY]
        using half 1 (by norm_num) 1
  all_goals apply Complex.ext <;>
    simp [cellField, rectField, cellOf6, rk, locX, locY, square, rectL, rectB, rectX, rectY,
      pieceField, fieldPoly, coeffPoly]

/-- The points of the plane at or below the seam `y = 1/2`. -/
def belowSeam : Set ℂ := {z | z.im ≤ 1 / 2}

theorem measurableSet_belowSeam : MeasurableSet belowSeam :=
  measurableSet_le Complex.measurable_im measurable_const

/-- The broken gradient of a six-rectangle scalar on sweep cell `i`. On `C0` it is the gradient
of the `R00` piece at or below the seam `y = 1/2` and of the `R01` piece above it. -/
def grad6 (t : ℕ) (v : Fin (scalarSize 6 t) → ℚ) : Cell → ℂ → ℂ :=
  ![fun z => belowSeam.indicator (gradient (scalar6 t v 0)) z +
      belowSeamᶜ.indicator (gradient (scalar6 t v 1)) z,
    gradient (scalar6 t v 2), gradient (scalar6 t v 4), gradient (scalar6 t v 5),
    gradient (scalar6 t v 3)]

theorem memLp_grad6 (t : ℕ) (v : Fin (scalarSize 6 t) → ℚ) (i : Cell) :
    MemLp (grad6 t v i) 2 (volume.restrict (square i).cell) := by
  fin_cases i
  · exact ((memLp_gradient (contDiff_scalar6 t v 0) 0).indicator measurableSet_belowSeam).add
      ((memLp_gradient (contDiff_scalar6 t v 1) 0).indicator measurableSet_belowSeam.compl)
  · exact memLp_gradient (contDiff_scalar6 t v 2) _
  · exact memLp_gradient (contDiff_scalar6 t v 4) _
  · exact memLp_gradient (contDiff_scalar6 t v 5) _
  · exact memLp_gradient (contDiff_scalar6 t v 3) _

/-- The L² classes of the broken gradient of a six-rectangle scalar on the five cells. -/
def scalarGradient6 (t : ℕ) (v : Fin (scalarSize 6 t) → ℚ) : Broken V :=
  WithLp.toLp 2 fun i => (memLp_grad6 t v i).toLp (grad6 t v i)

theorem inner_scalarGradient6 (t : ℕ) (v : Fin (scalarSize 6 t) → ℚ) (k : ℕ)
    (ξ : Fin (fieldSize five.rects.length k) → ℚ) :
    inner ℝ (scalarGradient6 t v) (evalRTk k ξ) =
      ∑ i, ∫ z in (square i).cell, dot (grad6 t v i z) (cellField k ξ i z) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(memLp_grad6 t v i).coeFn_toLp, evalRTk_ae k ξ i] with z hg hp
  simp only [scalarGradient6, PiLp.toLp_apply]
  rw [hg, hp]
  simp [dot, Complex.inner, Complex.mul_re, mul_comm]

private theorem cell0_split {G0 G1 F : ℂ → ℂ} (hG0 : Continuous G0) (hG1 : Continuous G1)
    (hF : Continuous F) :
    ∫ z in (square 0).cell, dot (belowSeam.indicator G0 z + belowSeamᶜ.indicator G1 z) (F z) =
      (∫ z in rect 0 0 1 (1 / 2), dot (G0 z) (F z)) +
        ∫ z in rect 0 (1 / 2) 1 (1 / 2), dot (G1 z) (F z) := by
  have hd0 : Continuous fun z => dot (G0 z) (F z) := by unfold dot; fun_prop
  have hd1 : Continuous fun z => dot (G1 z) (F z) := by unfold dot; fun_prop
  have hpt : ∀ z, dot (belowSeam.indicator G0 z + belowSeamᶜ.indicator G1 z) (F z) =
      belowSeam.indicator (fun z => dot (G0 z) (F z)) z +
        belowSeamᶜ.indicator (fun z => dot (G1 z) (F z)) z := by
    intro z
    by_cases hz : z ∈ belowSeam
    · simp [Set.indicator, hz, dot]
    · simp [Set.indicator, hz, dot]
  simp_rw [hpt]
  rw [MeasureTheory.integral_add ((square 0).integrable_cell (hd0.continuousOn) |>.indicator
      measurableSet_belowSeam)
    ((square 0).integrable_cell (hd1.continuousOn) |>.indicator measurableSet_belowSeam.compl),
    setIntegral_indicator measurableSet_belowSeam,
    setIntegral_indicator measurableSet_belowSeam.compl]
  have e0 : (square 0).cell ∩ belowSeam = rect 0 0 1 (1 / 2) := by
    ext z
    simp only [Square.cell, belowSeam, rect, Set.mem_inter_iff, Set.mem_setOf_eq,
      Complex.mem_reProdIm, Set.mem_Ioc, RectangularSweep.Reflection.square, Square.right,
      Square.top]
    simp only [Matrix.cons_val_zero]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩; exact ⟨⟨h1, by linarith⟩, h3, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨⟨h1, by linarith⟩, h3, by linarith⟩, by linarith⟩
  have e1 : (square 0).cell ∩ belowSeamᶜ = rect 0 (1 / 2) 1 (1 / 2) := by
    ext z
    simp only [Square.cell, belowSeam, rect, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_setOf_eq, Complex.mem_reProdIm, Set.mem_Ioc, RectangularSweep.Reflection.square,
      Square.right, Square.top, not_le]
    simp only [Matrix.cons_val_zero]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩; exact ⟨⟨h1, by linarith⟩, h5, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨⟨h1, by linarith⟩, by linarith, by linarith⟩, h3⟩
  rw [e0, e1]

/-- Analytic meaning of the six-rectangle work: for every `k, t`, every padded `ξ` and every
broken six-rectangle scalar `v`, the `pairMatrix` work is the physical L² pairing of the broken
gradient of `v` with `evalRTk k ξ`. -/
theorem pairMatrix_meaning (k t : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (v : Fin (scalarSize 6 t) → ℚ) :
    ((v ⬝ᵥ (pairMatrix k t *ᵥ ξ) : ℚ) : ℝ) = inner ℝ (scalarGradient6 t v) (evalRTk k ξ) := by
  rw [inner_scalarGradient6, work_eq_sum pairEntry (pairMatrix k t) (fun _ _ => rfl) ξ v,
    Finset.sum_range, Fin.sum_univ_six]
  have hrect : ∀ ρ : Fin 6, ∫ z in rect (rectL ρ) (rectB ρ) (rectX ρ) (rectY ρ),
      dot (gradient (scalar6 t v ρ) z) (cellField k ξ (cellOf6 ρ) z) =
      ((∑ e ∈ range (t + 1), ∑ d ∈ range (t + 1),
        (∑ r ∈ range 5, ∑ c ∈ range 2, ∑ a ∈ range (k + 2), ∑ b ∈ range (k + 2),
          pairEntry r c a b ρ e d * fc ξ r c a b) * sc v ρ e d : ℚ) : ℝ) := by
    intro ρ
    simp_rw [cellField_eq_piece]
    unfold scalar6
    rw [integral_rect_pair (rectX_pos ρ) (rectY_pos ρ)]
    simp only [pairEntry_sum k ρ ρ.isLt ξ]
    push_cast
    simp only [← rectX_eq ρ, ← rectY_eq ρ]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => mul_comm _ _
  have c0 : ∫ z in (square 0).cell, dot (grad6 t v 0 z) (cellField k ξ 0 z) =
      (∫ z in rect (rectL 0) (rectB 0) (rectX 0) (rectY 0),
        dot (gradient (scalar6 t v 0) z) (cellField k ξ (cellOf6 0) z)) +
      ∫ z in rect (rectL 1) (rectB 1) (rectX 1) (rectY 1),
        dot (gradient (scalar6 t v 1) z) (cellField k ξ (cellOf6 1) z) := by
    have h := cell0_split (contDiff_scalar6 t v 0 |> continuous_gradient)
      (contDiff_scalar6 t v 1 |> continuous_gradient) (continuous_cellField k ξ 0)
    simp only [rectL, rectB, rectX, rectY, cellOf6, Matrix.cons_val]
    norm_num
    exact h
  have cj : ∀ (i : Cell) (ρ : Fin 6), grad6 t v i = gradient (scalar6 t v ρ) →
      cellOf6 ρ = i → (square i).cell = rect (rectL ρ) (rectB ρ) (rectX ρ) (rectY ρ) →
      ∫ z in (square i).cell, dot (grad6 t v i z) (cellField k ξ i z) =
        ∫ z in rect (rectL ρ) (rectB ρ) (rectX ρ) (rectY ρ),
          dot (gradient (scalar6 t v ρ) z) (cellField k ξ (cellOf6 ρ) z) := by
    intro i ρ hg hc hs
    rw [hs, hg, hc]
  have s1 : (square 1).cell = rect (rectL 2) (rectB 2) (rectX 2) (rectY 2) := by
    simp only [Square.cell, rect, RectangularSweep.Reflection.square, Square.right, Square.top,
      rectL, rectB, rectX, rectY, Matrix.cons_val]
    norm_num
  have s2 : (square 2).cell = rect (rectL 4) (rectB 4) (rectX 4) (rectY 4) := by
    simp only [Square.cell, rect, RectangularSweep.Reflection.square, Square.right, Square.top,
      rectL, rectB, rectX, rectY, Matrix.cons_val]
    norm_num
  have s3 : (square 3).cell = rect (rectL 5) (rectB 5) (rectX 5) (rectY 5) := by
    simp only [Square.cell, rect, RectangularSweep.Reflection.square, Square.right, Square.top,
      rectL, rectB, rectX, rectY, Matrix.cons_val]
    norm_num
  have s4 : (square 4).cell = rect (rectL 3) (rectB 3) (rectX 3) (rectY 3) := by
    simp only [Square.cell, rect, RectangularSweep.Reflection.square, Square.right, Square.top,
      rectL, rectB, rectX, rectY, Matrix.cons_val]
    norm_num
  rw [Fin.sum_univ_five, c0, cj 1 2 rfl rfl s1, cj 2 4 rfl rfl s2, cj 3 5 rfl rfl s3,
    cj 4 3 rfl rfl s4, hrect 0, hrect 1, hrect 2, hrect 3, hrect 4, hrect 5]
  simp only [Rat.cast_add]
  ring

/-! ### The patch Green identities in the broken L² space -/

/-- `patch_green_identity` in the broken L² space: for every `k, p`, every field of
`rtSpace five k` and every `v ∈ ker tiedMatrix p`, the pairing of the cell gradients of `v` with
`evalRTk k ξ` is the sum over `nativeRows five k` of `rowValue five k row ξ * rowTest p v row`. -/
theorem patch_green_meaning (k p : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (hξ : ξ ∈ rtSpace five k) (v : Fin (scalarSize 5 p) → ℚ)
    (hv : v ∈ LinearMap.ker (tiedMatrix p).mulVecLin) :
    inner ℝ (scalarGradient5 p v) (evalRTk k ξ) =
      ((((nativeRows five k).map fun row => rowValue five k row ξ * rowTest p v row).sum : ℚ) :
        ℝ) := by
  rw [← pairMatrix5_meaning, patch_green_identity k p ξ hξ v hv]

/-- `six_green_identity` in the broken L² space: for every `k, t`, every field of `rtSpace five k`
and every `v ∈ ker continuityMatrix t`, the pairing of the broken gradient of `v` with
`evalRTk k ξ` is the sum over `nativeRows five k` of `rowValue five k row ξ * rowTest6 t v row`. -/
theorem six_green_meaning (k t : ℕ) (ξ : Fin (fieldSize five.rects.length k) → ℚ)
    (hξ : ξ ∈ rtSpace five k) (v : Fin (scalarSize 6 t) → ℚ)
    (hv : v ∈ LinearMap.ker (continuityMatrix t).mulVecLin) :
    inner ℝ (scalarGradient6 t v) (evalRTk k ξ) =
      ((((nativeRows five k).map fun row => rowValue five k row ξ * rowTest6 t v row).sum : ℚ) :
        ℝ) := by
  rw [← pairMatrix_meaning, six_green_identity k t ξ hξ v hv]

/-! ### Control: the side length factor -/

/-- `pairEntry5` without the side length factors, `h_y` on component `0` and `h_x` on component
`1`: the monomial moment formula of the reference cell `[0,1]²`. -/
def pairEntry5Ref (r c a b r' e d : ℕ) : ℚ :=
  if r = r' then
    (if c = 0 then (if 1 ≤ e then (e : ℚ) / ((a + e : ℚ) * (b + d + 1)) else 0)
      else (if 1 ≤ d then (d : ℚ) / ((a + e + 1 : ℚ) * (b + d)) else 0))
  else 0

/-- `pairMatrix5` with the reference-cell entries `pairEntry5Ref`. -/
def pairMatrix5Ref (k p : ℕ) :
    Matrix (Fin (scalarSize 5 p)) (Fin (fieldSize five.rects.length k)) ℚ :=
  fun s j => match decodeField k j.val, decodeScalar p s.val with
    | (r, c, a, b), (ρ, e, d) => pairEntry5Ref r c a b ρ e d

/-- The field `(1, 0)` on `K00` and `0` on the other cells at `k = 0`: coefficient
`(r, c, a, b) = (1, 0, 0, 0)`. -/
def hyControlField : Fin (fieldSize five.rects.length 0) → ℚ := toVec _ [(8, 1)]

/-- The scalar `X = 2(x - 1)` on `K00` and `0` on the other cells at `p = 1`: coefficient
`(ρ, e, d) = (1, 1, 0)`. -/
def hyControlScalar : Fin (scalarSize 5 1) → ℚ := toVec _ [(6, 1)]

/-- Instance `k = 0`, `p = 1`: the `pairMatrix5` work of the control is `1/2`. -/
theorem hyControl_work : hyControlScalar ⬝ᵥ (pairMatrix5 0 1 *ᵥ hyControlField) = 1 / 2 := by
  decide +kernel

/-- Control for `pairMatrix5_meaning`: the side length factor `h_y` of `pairEntry5` is needed. At
`k = 0`, `p = 1`, for the field `(1, 0)` on `K00` and the scalar `X = 2(x - 1)` on `K00`, the
physical L² pairing is `1/2`, while the work with the reference-cell entries `pairEntry5Ref`,
which omit the side lengths, is `1`. -/
theorem pairMatrix5_meaning_needs_hy :
    inner ℝ (scalarGradient5 1 hyControlScalar) (evalRTk 0 hyControlField) = 1 / 2 ∧
      hyControlScalar ⬝ᵥ (pairMatrix5Ref 0 1 *ᵥ hyControlField) = 1 := by
  refine ⟨?_, by decide +kernel⟩
  rw [← pairMatrix5_meaning, hyControl_work]
  norm_num


/-! ### Controls: the hypotheses of the Green identities -/

/-- The field `(Y, 0)` on `C0` and `0` on the other cells at `k = 0`: coefficient
`(r, c, a, b) = (0, 0, 0, 1)`, a padding entry. -/
def padControlField : Fin (fieldSize five.rects.length 0) → ℚ := toVec _ [(1, 1)]

/-- The constant scalar `1` on the five cells at `p = 0`. -/
def oneScalar5 : Fin (scalarSize 5 0) → ℚ := toVec _ [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1)]

/-- The constant scalar `1` on the six rectangles at `t = 0`. -/
def oneScalar6 : Fin (scalarSize 6 0) → ℚ :=
  toVec _ [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)]

/-- The scalar of degree `0` equal to `1` on `R00` and `0` on the other five rectangles. -/
def seamControlScalar : Fin (scalarSize 6 0) → ℚ := toVec _ [(0, 1)]

theorem padControlField_not_mem : padControlField ∉ rtSpace five 0 := by
  intro h
  have := fc_padA 0 padControlField h 0 0 (by norm_num) (by norm_num)
  revert this
  decide +kernel

theorem oneScalar5_mem : oneScalar5 ∈ LinearMap.ker (tiedMatrix 0).mulVecLin :=
  toVec_mem_ker (tiedEnt 0) (tiedRows 0) _ _ (by decide +kernel)

theorem oneScalar6_mem : oneScalar6 ∈ LinearMap.ker (continuityMatrix 0).mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  funext i
  revert i
  decide +kernel

theorem seamControlScalar_not_mem :
    seamControlScalar ∉ LinearMap.ker (continuityMatrix 0).mulVecLin := by
  intro h
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h
  have := congrFun h ⟨0, by decide⟩
  revert this
  decide +kernel

/-- Control for `patch_green_meaning`: `ξ ∈ rtSpace five k` is needed. At `k = 0`, `p = 0`, the
field `(Y, 0)` on `C0`, outside `rtSpace five 0`, and the constant scalar `1`, in
`ker tiedMatrix 0`, have physical pairing `0` and native row sum `1/4`. -/
theorem patch_green_meaning_needs_rtSpace :
    padControlField ∉ rtSpace five 0 ∧ oneScalar5 ∈ LinearMap.ker (tiedMatrix 0).mulVecLin ∧
      inner ℝ (scalarGradient5 0 oneScalar5) (evalRTk 0 padControlField) = 0 ∧
      ((nativeRows five 0).map fun row =>
        rowValue five 0 row padControlField * rowTest 0 oneScalar5 row).sum = 1 / 4 := by
  have hw : oneScalar5 ⬝ᵥ (pairMatrix5 0 0 *ᵥ padControlField) = 0 := by decide +kernel
  refine ⟨padControlField_not_mem, oneScalar5_mem, ?_, by decide +kernel⟩
  rw [← pairMatrix5_meaning, hw, Rat.cast_zero]

/-- Control for `patch_green_meaning`: `v ∈ ker tiedMatrix p` is needed. At `k = 0`, `p = 0`, the
field `tieControlField` of `rtSpace five 0` and the indicator `tieControlTest` of `K00`, outside
`ker tiedMatrix 0`, have physical pairing `0` and native row sum `1/2`. -/
theorem patch_green_meaning_needs_tie :
    tieControlField ∈ rtSpace five 0 ∧ tieControlTest ∉ LinearMap.ker (tiedMatrix 0).mulVecLin ∧
      inner ℝ (scalarGradient5 0 tieControlTest) (evalRTk 0 tieControlField) = 0 ∧
      ((nativeRows five 0).map fun row =>
        rowValue five 0 row tieControlField * rowTest 0 tieControlTest row).sum = 1 / 2 := by
  refine ⟨tieControlField_mem, tieControlTest_not_tied, ?_, tieControl_rows⟩
  rw [← pairMatrix5_meaning, tieControl_work, Rat.cast_zero]

/-- Control for `six_green_meaning`: `ξ ∈ rtSpace five k` is needed. At `k = 0`, `t = 0`, the
field `(Y, 0)` on `C0`, outside `rtSpace five 0`, and the constant scalar `1`, in
`ker continuityMatrix 0`, have physical pairing `0` and native row sum `1/4`. -/
theorem six_green_meaning_needs_rtSpace :
    padControlField ∉ rtSpace five 0 ∧ oneScalar6 ∈ LinearMap.ker (continuityMatrix 0).mulVecLin ∧
      inner ℝ (scalarGradient6 0 oneScalar6) (evalRTk 0 padControlField) = 0 ∧
      ((nativeRows five 0).map fun row =>
        rowValue five 0 row padControlField * rowTest6 0 oneScalar6 row).sum = 1 / 4 := by
  have hw : oneScalar6 ⬝ᵥ (pairMatrix 0 0 *ᵥ padControlField) = 0 := by decide +kernel
  refine ⟨padControlField_not_mem, oneScalar6_mem, ?_, by decide +kernel⟩
  rw [← pairMatrix_meaning, hw, Rat.cast_zero]

/-- Control for `six_green_meaning`: `v ∈ ker continuityMatrix t` is needed. At `k = 0`, `t = 0`,
the field `tieControlField` of `rtSpace five 0` and the indicator `seamControlScalar` of `R00`,
outside `ker continuityMatrix 0`, have physical pairing `0` and native row sum `-1/2`. -/
theorem six_green_meaning_needs_continuity :
    tieControlField ∈ rtSpace five 0 ∧
      seamControlScalar ∉ LinearMap.ker (continuityMatrix 0).mulVecLin ∧
      inner ℝ (scalarGradient6 0 seamControlScalar) (evalRTk 0 tieControlField) = 0 ∧
      ((nativeRows five 0).map fun row =>
        rowValue five 0 row tieControlField * rowTest6 0 seamControlScalar row).sum = -1 / 2 := by
  have hw : seamControlScalar ⬝ᵥ (pairMatrix 0 0 *ᵥ tieControlField) = 0 := by decide +kernel
  refine ⟨tieControlField_mem, seamControlScalar_not_mem, ?_, by decide +kernel⟩
  rw [← pairMatrix_meaning, hw, Rat.cast_zero]

end

end Navier.HangingFaceFlux.RepairContract.PhysicalRTk.Analytic
