import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import Navier.RegisteredSchur.RegisteredTrace

/-! Supported polynomial gradients and curls in the actual rectangular L² metric.
All tensors on one cell use the same measure, so intact-cell and quarter fields
pair on their common support. Separate cells are orthogonal. -/

namespace Navier.RegisteredSchur.RectangularField

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Polynomial Set
open scoped BigOperators ENNReal RealInnerProductSpace

noncomputable section

/-- The support is the product of the two half-open intervals. -/
structure Rectangle where
  xlo : ℝ
  xhi : ℝ
  ylo : ℝ
  yhi : ℝ

def unitSquare : Rectangle := ⟨0, 1, 0, 1⟩

def Rectangle.support (R : Rectangle) : Set (ℝ × ℝ) :=
  Ioc R.xlo R.xhi ×ˢ Ioc R.ylo R.yhi

theorem Rectangle.measurableSet_support (R : Rectangle) : MeasurableSet R.support :=
  measurableSet_Ioc.prod measurableSet_Ioc

def Rectangle.inter (R S : Rectangle) : Rectangle :=
  ⟨max R.xlo S.xlo, min R.xhi S.xhi, max R.ylo S.ylo, min R.yhi S.yhi⟩

theorem Rectangle.support_inter (R S : Rectangle) : (R.inter S).support = R.support ∩ S.support := by
  ext z
  simp [Rectangle.support, Rectangle.inter, and_assoc, and_comm, and_left_comm]

/-- The rectangular endpoints are in increasing order. Empty rectangles are allowed. -/
def Rectangle.Ordered (R : Rectangle) : Prop :=
  R.xlo ≤ R.xhi ∧ R.ylo ≤ R.yhi

/-- The endpoints of the smaller chart piece lie in the larger piece. -/
def Rectangle.Within (R S : Rectangle) : Prop :=
  S.xlo ≤ R.xlo ∧ R.xhi ≤ S.xhi ∧ S.ylo ≤ R.ylo ∧ R.yhi ≤ S.yhi

theorem Rectangle.inter_eq_left {R S : Rectangle} (h : R.Within S) : R.inter S = R := by
  rcases R with ⟨xl, xh, yl, yh⟩
  rcases h with ⟨hxl, hxh, hyl, hyh⟩
  simp [Rectangle.inter, max_eq_left hxl, min_eq_left hxh, max_eq_left hyl, min_eq_left hyh]

theorem Rectangle.inter_self (R : Rectangle) : R.inter R = R := by
  cases R
  simp [Rectangle.inter]

theorem unitSquare_ordered : unitSquare.Ordered := by
  norm_num [Rectangle.Ordered, unitSquare]

theorem Rectangle.within_self (R : Rectangle) : R.Within R :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

abbrev plane : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume

theorem plane_eq_volume : plane = volume := rfl

abbrev ScalarField := Lp ℝ 2 plane
abbrev Field := WithLp 2 (ScalarField × ScalarField)
abbrev PatchField := PiLp 2 (fun _ : Fin 5 => Field)

def tensorFun (R : Rectangle) (a b : ℝ[X]) : ℝ × ℝ → ℝ :=
  R.support.indicator (fun z => a.eval z.1 * b.eval z.2)

private theorem tensorFun_memLp (R : Rectangle) (a b : ℝ[X]) :
    MemLp (tensorFun R a b) 2 plane := by
  rw [tensorFun, memLp_indicator_iff_restrict R.measurableSet_support]
  have hc : Continuous (fun z : ℝ × ℝ => a.eval z.1 * b.eval z.2) :=
    (a.continuous.comp continuous_fst).mul (b.continuous.comp continuous_snd)
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  simp only [mul_pow, Rectangle.support, plane, ← Measure.prod_restrict]
  exact (a.continuous.pow 2).integrableOn_Ioc.mul_prod ((b.continuous.pow 2).integrableOn_Ioc)

def tensor (R : Rectangle) (a b : ℝ[X]) : ScalarField :=
  (tensorFun_memLp R a b).toLp (tensorFun R a b)

theorem tensor_ae (R : Rectangle) (a b : ℝ[X]) :
    (tensor R a b : ℝ × ℝ → ℝ) =ᵐ[plane] tensorFun R a b :=
  (tensorFun_memLp R a b).coeFn_toLp

private theorem tensor_add_left (R : Rectangle) (a c b : ℝ[X]) :
    tensor R (a + c) b = tensor R a b + tensor R c b := by
  apply Lp.ext
  filter_upwards [tensor_ae R (a + c) b, tensor_ae R a b, tensor_ae R c b,
    Lp.coeFn_add (tensor R a b) (tensor R c b)] with z h ha hc hsum
  rw [h, hsum, Pi.add_apply, ha, hc]
  by_cases hz : z ∈ R.support <;> simp [tensorFun, hz, add_mul]

private theorem tensor_add_right (R : Rectangle) (a b d : ℝ[X]) :
    tensor R a (b + d) = tensor R a b + tensor R a d := by
  apply Lp.ext
  filter_upwards [tensor_ae R a (b + d), tensor_ae R a b, tensor_ae R a d,
    Lp.coeFn_add (tensor R a b) (tensor R a d)] with z h hb hd hsum
  rw [h, hsum, Pi.add_apply, hb, hd]
  by_cases hz : z ∈ R.support <;> simp [tensorFun, hz, mul_add]

private theorem tensor_smul_left (R : Rectangle) (α : ℝ) (a b : ℝ[X]) :
    tensor R (α • a) b = α • tensor R a b := by
  apply Lp.ext
  filter_upwards [tensor_ae R (α • a) b, tensor_ae R a b,
    Lp.coeFn_smul α (tensor R a b)] with z h hab hsmul
  rw [h, hsmul, Pi.smul_apply, hab]
  by_cases hz : z ∈ R.support <;> simp [tensorFun, hz, smul_eq_mul, mul_assoc]

private theorem tensor_smul_right (R : Rectangle) (α : ℝ) (a b : ℝ[X]) :
    tensor R a (α • b) = α • tensor R a b := by
  apply Lp.ext
  filter_upwards [tensor_ae R a (α • b), tensor_ae R a b,
    Lp.coeFn_smul α (tensor R a b)] with z h hab hsmul
  rw [h, hsmul, Pi.smul_apply, hab]
  by_cases hz : z ∈ R.support <;> simp [tensorFun, hz, smul_eq_mul, mul_left_comm]

/-- The gradient of `a(x)b(y)` extended by zero outside its support. -/
def gradient (R : Rectangle) (a b : ℝ[X]) : Field :=
  WithLp.toLp 2 (tensor R a.derivative b, tensor R a b.derivative)

/-- The oriented scalar curl `(∂y, -∂x)` in globally increasing coordinates. -/
def curl (R : Rectangle) (a b : ℝ[X]) : Field :=
  WithLp.toLp 2 (tensor R a b.derivative, -tensor R a.derivative b)

/-- The two scalar L² representatives evaluated at a point. -/
def fieldValue (u : Field) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((WithLp.ofLp u).1 z, (WithLp.ofLp u).2 z)

/-- The tensor differential gives the two components used in the supported gradient. -/
theorem hasFDerivAt_tensor (a b : ℝ[X]) (z : ℝ × ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ => a.eval w.1 * b.eval w.2)
      ((a.derivative.eval z.1 * b.eval z.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (a.eval z.1 * b.derivative.eval z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have hx : HasFDerivAt (fun w : ℝ × ℝ => a.eval w.1)
      (a.derivative.eval z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    (a.hasDerivAt z.1).comp_hasFDerivAt z hasFDerivAt_fst
  have hy : HasFDerivAt (fun w : ℝ × ℝ => b.eval w.2)
      (b.derivative.eval z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    (b.hasDerivAt z.2).comp_hasFDerivAt z hasFDerivAt_snd
  have hd := hx.mul hy
  have hmap :
      a.eval z.1 • (b.derivative.eval z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        b.eval z.2 • (a.derivative.eval z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) =
      (a.derivative.eval z.1 * b.eval z.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (a.eval z.1 * b.derivative.eval z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro w
    simp [smul_eq_mul]
    ring
  rw [hmap] at hd
  exact hd

theorem gradient_ae (R : Rectangle) (a b : ℝ[X]) :
    fieldValue (gradient R a b) =ᵐ[plane]
      R.support.indicator (fun z => (a.derivative.eval z.1 * b.eval z.2,
        a.eval z.1 * b.derivative.eval z.2)) := by
  filter_upwards [tensor_ae R a.derivative b, tensor_ae R a b.derivative] with z hx hy
  change (tensor R a.derivative b z, tensor R a b.derivative z) = _
  rw [hx, hy]
  by_cases hz : z ∈ R.support <;> simp [tensorFun, hz]

theorem curl_ae (R : Rectangle) (a b : ℝ[X]) :
    fieldValue (curl R a b) =ᵐ[plane]
      R.support.indicator (fun z => (a.eval z.1 * b.derivative.eval z.2,
        -(a.derivative.eval z.1 * b.eval z.2))) := by
  filter_upwards [tensor_ae R a b.derivative, tensor_ae R a.derivative b,
    Lp.coeFn_neg (tensor R a.derivative b)] with z hx hy hneg
  change (tensor R a b.derivative z, (-tensor R a.derivative b) z) = _
  rw [hx, hneg, Pi.neg_apply, hy]
  by_cases hz : z ∈ R.support <;> simp [tensorFun, hz]

theorem gradient_add_left (R : Rectangle) (a c b : ℝ[X]) :
    gradient R (a + c) b = gradient R a b + gradient R c b := by
  simp [gradient, derivative_add, tensor_add_left, ← WithLp.toLp_add]

theorem gradient_add_right (R : Rectangle) (a b d : ℝ[X]) :
    gradient R a (b + d) = gradient R a b + gradient R a d := by
  simp [gradient, derivative_add, tensor_add_right, ← WithLp.toLp_add]

theorem gradient_smul_left (R : Rectangle) (α : ℝ) (a b : ℝ[X]) :
    gradient R (α • a) b = α • gradient R a b := by
  simp [gradient, tensor_smul_left, ← WithLp.toLp_smul]

theorem gradient_smul_right (R : Rectangle) (α : ℝ) (a b : ℝ[X]) :
    gradient R a (α • b) = α • gradient R a b := by
  simp [gradient, tensor_smul_right, ← WithLp.toLp_smul]

@[simp]
theorem gradient_zero_left (R : Rectangle) (b : ℝ[X]) : gradient R 0 b = 0 := by
  simpa only [zero_smul] using gradient_smul_left R 0 0 b

@[simp]
theorem gradient_zero_right (R : Rectangle) (a : ℝ[X]) : gradient R a 0 = 0 := by
  simpa only [zero_smul] using gradient_smul_right R 0 a 0

/-- Pair on the shared half-open interval, including an empty overlap. -/
def axisPair (lo hi : ℝ) (a b : ℝ[X]) : ℝ :=
  ∫ x in Ioc lo hi, a.eval x * b.eval x

theorem axisPair_eq_pairOn {lo hi : ℝ} (h : lo ≤ hi) (a b : ℝ[X]) :
    axisPair lo hi a b = TraceSchur.pairOn lo hi a b :=
  (intervalIntegral.integral_of_le h).symm

def tensorPair (R : Rectangle) (a b c d : ℝ[X]) : ℝ :=
  axisPair R.xlo R.xhi a c * axisPair R.ylo R.yhi b d

theorem inner_tensor (R S : Rectangle) (a b c d : ℝ[X]) :
    ⟪tensor R a b, tensor S c d⟫ = tensorPair (R.inter S) a b c d := by
  rw [L2.inner_def]
  calc
    _ = ∫ z, tensorFun R a b z * tensorFun S c d z ∂plane := by
      apply integral_congr_ae
      filter_upwards [tensor_ae R a b, tensor_ae S c d] with z hz₁ hz₂
      rw [hz₁, hz₂]
      simp [mul_comm]
    _ = ∫ z in (R.inter S).support,
        (a.eval z.1 * c.eval z.1) * (b.eval z.2 * d.eval z.2) ∂plane := by
      rw [← integral_indicator (R.inter S).measurableSet_support]
      apply integral_congr_ae
      filter_upwards with z
      by_cases hR : z ∈ R.support <;> by_cases hS : z ∈ S.support <;>
        simp [tensorFun, Rectangle.support_inter, hR, hS, mul_assoc, mul_comm, mul_left_comm]
    _ = _ := by
      unfold Rectangle.support tensorPair axisPair
      exact setIntegral_prod_mul (fun x => a.eval x * c.eval x)
        (fun y => b.eval y * d.eval y) _ _

/-- Fubini computes the gradient Gram on the true common support. -/
theorem inner_gradient_gradient (R S : Rectangle) (a b c d : ℝ[X]) :
    ⟪gradient R a b, gradient S c d⟫ =
      tensorPair (R.inter S) a.derivative b c.derivative d +
      tensorPair (R.inter S) a b.derivative c d.derivative := by
  simp only [gradient, WithLp.prod_inner_apply, inner_tensor]

/-- Fubini computes both signed terms in the gradient work against a physical curl. -/
theorem inner_gradient_curl (R S : Rectangle) (a b n t : ℝ[X]) :
    ⟪gradient R a b, curl S n t⟫ =
      tensorPair (R.inter S) a.derivative b n t.derivative -
      tensorPair (R.inter S) a b.derivative n.derivative t := by
  simp only [gradient, curl, WithLp.prod_inner_apply, inner_neg_right,
    inner_tensor, sub_eq_add_neg]

theorem inner_gradient_curl_of_subset (R S : Rectangle) (hR : R.Ordered) (hRS : R.Within S)
    (a b n t : ℝ[X]) :
    ⟪gradient R a b, curl S n t⟫ =
      TraceSchur.pairOn R.xlo R.xhi a.derivative n * TraceSchur.pairOn R.ylo R.yhi b t.derivative -
      TraceSchur.pairOn R.xlo R.xhi a n.derivative * TraceSchur.pairOn R.ylo R.yhi b.derivative t := by
  rw [inner_gradient_curl, Rectangle.inter_eq_left hRS]
  simp only [tensorPair, axisPair_eq_pairOn hR.1, axisPair_eq_pairOn hR.2]

theorem inner_gradient_curl_unit (a b n t : ℝ[X]) :
    ⟪gradient unitSquare a b, curl unitSquare n t⟫ = TraceSchur.curlWork a b n t := by
  rw [inner_gradient_curl_of_subset _ _ unitSquare_ordered (Rectangle.within_self _)]
  rfl

theorem inner_curl_curl (R S : Rectangle) (a b c d : ℝ[X]) :
    ⟪curl R a b, curl S c d⟫ =
      tensorPair (R.inter S) a b.derivative c d.derivative +
      tensorPair (R.inter S) a.derivative b c.derivative d := by
  simp only [curl, WithLp.prod_inner_apply, inner_neg_neg, inner_tensor]

theorem normSq_curl_unit (n t : ℝ[X]) :
    ‖curl unitSquare n t‖ ^ 2 = RegisteredTrace.squareCurlEnergy n t := by
  rw [← real_inner_self_eq_norm_sq, inner_curl_curl, Rectangle.inter_self]
  simp only [tensorPair, axisPair_eq_pairOn unitSquare_ordered.1,
    axisPair_eq_pairOn unitSquare_ordered.2]
  rfl

/-- The physical support of a reference rectangle under the increasing chart
`(s,t) ↦ (x₀ + h*s, y₀ + h*t)`. -/
def Rectangle.affine (R : Rectangle) (x₀ y₀ h : ℝ) : Rectangle :=
  ⟨x₀ + h * R.xlo, x₀ + h * R.xhi, y₀ + h * R.ylo, y₀ + h * R.yhi⟩

theorem Rectangle.inter_affine (R S : Rectangle) (x₀ y₀ : ℝ) {h : ℝ} (hh : 0 < h) :
    (R.affine x₀ y₀ h).inter (S.affine x₀ y₀ h) = (R.inter S).affine x₀ y₀ h := by
  have affineMono (o : ℝ) : Monotone (fun x : ℝ => o + h * x) :=
    fun _ _ hxy => add_le_add_right (mul_le_mul_of_nonneg_left hxy hh.le) o
  simp only [Rectangle.affine, Rectangle.inter]
  rw [(affineMono x₀).map_max, (affineMono x₀).map_min,
    (affineMono y₀).map_max, (affineMono y₀).map_min]

/-- A reference polynomial pulled into physical coordinates. -/
def chartPolynomial (o h : ℝ) (a : ℝ[X]) : ℝ[X] :=
  a.comp (C (h⁻¹) * (X - C o))

theorem chartPolynomial_eval (o h : ℝ) (a : ℝ[X]) (x : ℝ) :
    (chartPolynomial o h a).eval x = a.eval ((x - o) / h) := by
  simp [chartPolynomial, eval_comp, div_eq_mul_inv, mul_comm]

/-- Each physical derivative carries the inverse side length. -/
theorem chartPolynomial_derivative (o h : ℝ) (a : ℝ[X]) :
    (chartPolynomial o h a).derivative = h⁻¹ • chartPolynomial o h a.derivative := by
  simp [chartPolynomial, derivative_comp, derivative_mul, smul_eq_C_mul]

private theorem axisPair_smul_left (lo hi α : ℝ) (a b : ℝ[X]) :
    axisPair lo hi (α • a) b = α * axisPair lo hi a b := by
  simp [axisPair, smul_eq_mul, mul_assoc, integral_const_mul]

private theorem axisPair_smul_right (lo hi α : ℝ) (a b : ℝ[X]) :
    axisPair lo hi a (α • b) = α * axisPair lo hi a b := by
  simp [axisPair, smul_eq_mul, mul_left_comm, integral_const_mul]

/-- Each physical coordinate integral contributes one factor of the side length. -/
theorem axisPair_affine {lo hi h : ℝ} (o : ℝ) (hh : 0 < h) (a b : ℝ[X]) :
    axisPair (o + h * lo) (o + h * hi) (chartPolynomial o h a) (chartPolynomial o h b) =
      h * axisPair lo hi a b := by
  by_cases hlo : lo ≤ hi
  · have hphys := add_le_add_right (mul_le_mul_of_nonneg_left hlo hh.le) o
    rw [axisPair_eq_pairOn hphys, axisPair_eq_pairOn hlo]
    simp only [TraceSchur.pairOn, chartPolynomial_eval]
    let f := fun x : ℝ => a.eval ((x - o) / h) * b.eval ((x - o) / h)
    change (∫ x in o + h * lo..o + h * hi, f x) = h * ∫ x in lo..hi, a.eval x * b.eval x
    rw [← intervalIntegral.smul_integral_comp_add_mul f h o]
    have hcoord (s : ℝ) : (o + h * s - o) / h = s := by
      field_simp [hh.ne']
      ring
    simp only [f, hcoord, smul_eq_mul]
  · have hphys : o + h * hi ≤ o + h * lo :=
      add_le_add_right (mul_le_mul_of_nonneg_left (le_of_not_ge hlo) hh.le) o
    simp [axisPair, Set.Ioc_eq_empty (not_lt.mpr hphys),
      Set.Ioc_eq_empty (not_lt.mpr (le_of_not_ge hlo))]

/-- Physical gradient of a tensor in the translated square cell. -/
def physicalGradient (R : Rectangle) (x₀ y₀ h : ℝ) (a b : ℝ[X]) : Field :=
  gradient (R.affine x₀ y₀ h) (chartPolynomial x₀ h a) (chartPolynomial y₀ h b)

/-- Physical curl of a tensor in the translated square cell. -/
def physicalCurl (R : Rectangle) (x₀ y₀ h : ℝ) (a b : ℝ[X]) : Field :=
  curl (R.affine x₀ y₀ h) (chartPolynomial x₀ h a) (chartPolynomial y₀ h b)

/-- The exact gradient pairing is unchanged by normalizing the chart of a square cell. -/
theorem inner_physicalGradient (R S : Rectangle) (x₀ y₀ : ℝ) {h : ℝ} (hh : 0 < h)
    (a b c d : ℝ[X]) :
    ⟪physicalGradient R x₀ y₀ h a b, physicalGradient S x₀ y₀ h c d⟫ =
      ⟪gradient R a b, gradient S c d⟫ := by
  rw [physicalGradient, physicalGradient, inner_gradient_gradient, inner_gradient_gradient,
    Rectangle.inter_affine R S x₀ y₀ hh]
  simp only [chartPolynomial_derivative, tensorPair, axisPair_smul_left, axisPair_smul_right,
    Rectangle.affine, axisPair_affine x₀ hh, axisPair_affine y₀ hh]
  field_simp [hh.ne']

/-- The area Jacobian cancels the two chain factors in the signed gradient work. -/
theorem inner_physicalGradient_physicalCurl (R S : Rectangle) (x₀ y₀ : ℝ)
    {h : ℝ} (hh : 0 < h) (a b n t : ℝ[X]) :
    ⟪physicalGradient R x₀ y₀ h a b, physicalCurl S x₀ y₀ h n t⟫ =
      ⟪gradient R a b, curl S n t⟫ := by
  rw [physicalGradient, physicalCurl, inner_gradient_curl, inner_gradient_curl,
    Rectangle.inter_affine R S x₀ y₀ hh]
  simp only [chartPolynomial_derivative, tensorPair, axisPair_smul_left, axisPair_smul_right,
    Rectangle.affine, axisPair_affine x₀ hh, axisPair_affine y₀ hh]
  field_simp [hh.ne']

/-- The same affine cancellation gives the physical curl metric, including its norm. -/
theorem inner_physicalCurl (R S : Rectangle) (x₀ y₀ : ℝ) {h : ℝ} (hh : 0 < h)
    (a b c d : ℝ[X]) :
    ⟪physicalCurl R x₀ y₀ h a b, physicalCurl S x₀ y₀ h c d⟫ =
      ⟪curl R a b, curl S c d⟫ := by
  rw [physicalCurl, physicalCurl, inner_curl_curl, inner_curl_curl,
    Rectangle.inter_affine R S x₀ y₀ hh]
  simp only [chartPolynomial_derivative, tensorPair, axisPair_smul_left, axisPair_smul_right,
    Rectangle.affine, axisPair_affine x₀ hh, axisPair_affine y₀ hh]
  field_simp [hh.ne']

theorem normSq_physicalCurl_unit (x₀ y₀ : ℝ) {h : ℝ} (hh : 0 < h) (n t : ℝ[X]) :
    ‖physicalCurl unitSquare x₀ y₀ h n t‖ ^ 2 = RegisteredTrace.squareCurlEnergy n t := by
  rw [← real_inner_self_eq_norm_sq, inner_physicalCurl _ _ x₀ y₀ hh,
    real_inner_self_eq_norm_sq, normSq_curl_unit]

/-- Insert a field in its cell of the common broken L² space. -/
def onCell (cell : Fin 5) : Field →ₗ[ℝ] PatchField where
  toFun v := PiLp.single (β := fun _ : Fin 5 => Field) 2 cell v
  map_add' v w := PiLp.single_add (β := fun _ : Fin 5 => Field) 2 cell (a := v) (b := w)
  map_smul' a v := by
    apply PiLp.ext
    intro c
    rw [PiLp.smul_apply]
    by_cases h : c = cell
    · subst c
      simp
    · simp [h]

@[simp]
theorem onCell_same (cell : Fin 5) (v : Field) : onCell cell v cell = v :=
  PiLp.single_eq_same (β := fun _ : Fin 5 => Field) 2 cell v

@[simp]
theorem onCell_ne {cell c : Fin 5} (h : c ≠ cell) (v : Field) : onCell cell v c = 0 :=
  PiLp.single_eq_of_ne (β := fun _ : Fin 5 => Field) 2 h v

theorem inner_patch (u v : PatchField) : ⟪u, v⟫ = ∑ c, ⟪u c, v c⟫ :=
  PiLp.inner_apply u v

theorem inner_onCell (c d : Fin 5) (u v : Field) :
    ⟪onCell c u, onCell d v⟫ = if c = d then ⟪u, v⟫ else 0 := by
  rw [inner_patch, Finset.sum_eq_single c]
  · by_cases h : c = d
    · subst d
      simp
    · simp [h]
  · intro k _ hk
    rw [onCell_ne hk, inner_zero_left]
  · intro hc
    exact (hc (Finset.mem_univ c)).elim

theorem normSq_onCell (c : Fin 5) (u : Field) : ‖onCell c u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_onCell, if_pos rfl]

end
end Navier.RegisteredSchur.RectangularField

/-- info: 'Navier.RegisteredSchur.RectangularField.inner_gradient_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.RectangularField.inner_gradient_gradient

/-- info: 'Navier.RegisteredSchur.RectangularField.inner_gradient_curl_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.RectangularField.inner_gradient_curl_of_subset

/-- info: 'Navier.RegisteredSchur.RectangularField.normSq_curl_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.RectangularField.normSq_curl_unit

/-- info: 'Navier.RegisteredSchur.RectangularField.inner_physicalGradient_physicalCurl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.RectangularField.inner_physicalGradient_physicalCurl

/-- info: 'Navier.RegisteredSchur.RectangularField.inner_onCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.RegisteredSchur.RectangularField.inner_onCell
