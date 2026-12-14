import Navier.FreeSurface.PiecewisePolynomial

/-! Real affine-coordinate and interface meaning of the exact local algebra.
The variable r is normalized slab depth; physical z-derivatives need additional
depth factors. No source-return or continuum approximation theorem is asserted.
-/

namespace Navier.FreeSurface.PiecewisePolynomial

open Polynomial Set
open Navier.Semantics.FreeSurfacePolynomial
open Navier.Semantics.FreeSurfacePolynomialDenotation

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

def realPolynomial (p : Polynomial ℚ) : Polynomial ℝ := p.map (algebraMap ℚ ℝ)

def chart (left width : ℚ) (r : ℝ) : ℝ := (r - (left : ℝ)) / (width : ℝ)

def value (left width : ℚ) (p : Polynomial ℚ) (r : ℝ) : ℝ :=
  (realPolynomial p).eval (chart left width r)

theorem chart_inverse (left width : ℚ) (nonzero : width ≠ 0) (s : ℝ) :
    chart left width ((left : ℝ) + (width : ℝ) * s) = s := by
  have hw : (width : ℝ) ≠ 0 := by exact_mod_cast nonzero
  simp [chart, hw]

@[simp] theorem chart_left (left width : ℚ) : chart left width (left : ℝ) = 0 := by
  simp [chart]

theorem chart_right (left width : ℚ) (nonzero : width ≠ 0) :
    chart left width ((left : ℝ) + (width : ℝ)) = 1 := by
  simpa using chart_inverse left width nonzero 1

theorem coordinate_inverse (left width : ℚ) (nonzero : width ≠ 0) (r : ℝ) :
    (left : ℝ) + (width : ℝ) * chart left width r = r := by
  have hw : (width : ℝ) ≠ 0 := by exact_mod_cast nonzero
  dsimp [chart]
  field_simp
  ring

theorem value_left (left width : ℚ) (p : Polynomial ℚ) :
    value left width p (left : ℝ) = ((p.eval 0 : ℚ) : ℝ) := by
  simp [value, realPolynomial, Polynomial.eval_map]
  exact p.coeff_zero_eq_eval_zero

theorem value_right (left width : ℚ) (p : Polynomial ℚ) (nonzero : width ≠ 0) :
    value left width p ((left : ℝ) + (width : ℝ)) = ((p.eval 1 : ℚ) : ℝ) := by
  simp [value, chart_right left width nonzero, realPolynomial, Polynomial.eval_map]

theorem value_continuous (left width : ℚ) (p : Polynomial ℚ) :
    Continuous (value left width p) := by
  change Continuous (fun r : ℝ => (realPolynomial p).eval ((r - (left : ℝ)) / (width : ℝ)))
  fun_prop

theorem value_hasDerivAt (left width : ℚ) (p : Polynomial ℚ) (r : ℝ) :
    HasDerivAt (value left width p) (value left width p.derivative r / (width : ℝ)) r := by
  have h := ((realPolynomial p).hasDerivAt (chart left width r)).comp r
    (((hasDerivAt_id r).sub_const (left : ℝ)).div_const (width : ℝ))
  change HasDerivAt (fun r : ℝ => (realPolynomial p).eval (chart left width r)) _ r
  simpa [Function.comp_def, value, chart, realPolynomial, Polynomial.derivative_map,
    div_eq_mul_inv] using h

/-- One-sided local jets on an element. Higher derivatives are not glued. -/
def jet (order : Nat) (left width : ℚ) (p : Polynomial ℚ) (r : ℝ) : ℝ :=
  (width : ℝ)⁻¹ ^ order * value left width ((derivative^[order]) p) r

theorem jet_hasDerivAt (order : Nat) (left width : ℚ) (p : Polynomial ℚ) (r : ℝ) :
    HasDerivAt (jet order left width p) (jet (order + 1) left width p r) r := by
  have h := (value_hasDerivAt left width ((derivative^[order]) p) r).const_mul
    ((width : ℝ)⁻¹ ^ order)
  change HasDerivAt (fun r => (width : ℝ)⁻¹ ^ order * value left width ((derivative^[order]) p) r) _ r
  simpa [jet, Function.iterate_succ_apply', pow_succ, div_eq_mul_inv,
    mul_assoc, mul_comm, mul_left_comm] using h

theorem primitive_hasDerivAt (left width initial : ℚ) (p : Polynomial ℚ)
    (nonzero : width ≠ 0) (r : ℝ) :
    HasDerivAt (value left width (primitive width initial p)) (value left width p r) r := by
  have hw : (width : ℝ) ≠ 0 := by exact_mod_cast nonzero
  have h := value_hasDerivAt left width (primitive width initial p) r
  simpa [primitive_derivative, value, realPolynomial, hw] using h

theorem integral_value (left width : ℚ) (p : Polynomial ℚ) (nonzero : width ≠ 0) :
    (∫ r in (left : ℝ)..(left : ℝ) + (width : ℝ), value left width p r) =
      ((width * moment p : ℚ) : ℝ) := by
  have hw : (width : ℝ) ≠ 0 := by exact_mod_cast nonzero
  simp_rw [value, chart, sub_div]
  rw [intervalIntegral.integral_comp_div_sub (fun r => (realPolynomial p).eval r) hw]
  simp [add_div, hw, realPolynomial, smul_eq_mul]
  simpa only [Polynomial.eval_map, Polynomial.aeval_def] using integral_eval p

theorem integral_product (left width : ℚ) (p q : Polynomial ℚ) (nonzero : width ≠ 0) :
    (∫ r in (left : ℝ)..(left : ℝ) + (width : ℝ),
      value left width p r * value left width q r) =
      ((width * moment (p * q) : ℚ) : ℝ) := by
  simpa [value, realPolynomial] using integral_value left width (p * q) nonzero

/-- This includes primitive/primitive products and all signed cross terms. -/
theorem integral_dense_product {n m : Nat} (left width : ℚ)
    (a : Fin n → ℚ) (b : Fin m → ℚ) (nonzero : width ≠ 0) :
    (∫ r in (left : ℝ)..(left : ℝ) + (width : ℝ),
      value left width (dense a) r * value left width (dense b) r) =
      ((width * ∑ i, ∑ j, a i * b j / (i.val + j.val + 1 : ℚ) : ℚ) : ℝ) := by
  rw [integral_product left width _ _ nonzero, dense_product_moment]

def glue (atPoint : ℝ) (left right : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r ≤ atPoint then left r else right r

theorem glue_continuous (atPoint : ℝ) (left right : ℝ → ℝ)
    (hl : Continuous left) (hr : Continuous right) (joined : left atPoint = right atPoint) :
    Continuous (glue atPoint left right) := by
  change Continuous ((Iic atPoint).piecewise left right)
  apply hl.piecewise _ hr
  intro r hr
  have same : r = atPoint := by simpa [frontier_Iic] using hr
  simpa [same] using joined

theorem glue_hasDerivAt_join (atPoint slope : ℝ) (left right : ℝ → ℝ)
    (hl : HasDerivAt left slope atPoint) (hr : HasDerivAt right slope atPoint)
    (joined : left atPoint = right atPoint) :
    HasDerivAt (glue atPoint left right) slope atPoint := by
  have leftSide : HasDerivWithinAt (glue atPoint left right) slope (Iic atPoint) atPoint :=
    hl.hasDerivWithinAt.congr (by intro r hr; simp [glue, show r ≤ atPoint from hr])
      (by simp [glue])
  have rightSide : HasDerivWithinAt (glue atPoint left right) slope (Ici atPoint) atPoint := by
    apply hr.hasDerivWithinAt.congr
    · intro r hr
      by_cases side : r ≤ atPoint
      · have same : r = atPoint := le_antisymm side hr
        simp [glue, same, joined]
      · simp [glue, side]
    · simp [glue, joined]
  simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using leftSide.union rightSide

theorem glue_hasDerivAt (atPoint : ℝ) (left right leftSlope rightSlope : ℝ → ℝ)
    (hl : ∀ r, HasDerivAt left (leftSlope r) r)
    (hr : ∀ r, HasDerivAt right (rightSlope r) r)
    (joined : left atPoint = right atPoint)
    (slope_joined : leftSlope atPoint = rightSlope atPoint) (r : ℝ) :
    HasDerivAt (glue atPoint left right) (glue atPoint leftSlope rightSlope r) r := by
  rcases lt_trichotomy r atPoint with before | same | after
  · have localSame : glue atPoint left right =ᶠ[nhds r] left := by
      filter_upwards [isOpen_Iio.mem_nhds before] with x hx
      simp [glue, le_of_lt (show x < atPoint from hx)]
    simpa [glue, le_of_lt before] using (hl r).congr_of_eventuallyEq localSame
  · subst r
    have rightDerivative : HasDerivAt right (leftSlope atPoint) atPoint := by
      simpa only [slope_joined] using hr atPoint
    simpa [glue] using glue_hasDerivAt_join atPoint (leftSlope atPoint)
      left right (hl atPoint) rightDerivative joined
  · have localSame : glue atPoint left right =ᶠ[nhds r] right := by
      filter_upwards [isOpen_Ioi.mem_nhds after] with x hx
      simp [glue, not_le.mpr (show atPoint < x from hx)]
    simpa [glue, not_le.mpr after] using (hr r).congr_of_eventuallyEq localSame

/-- Matching endpoint values and derivatives give actual C1 gluing. -/
theorem glue_contDiff (atPoint : ℝ) (left right leftSlope rightSlope : ℝ → ℝ)
    (hl : ∀ r, HasDerivAt left (leftSlope r) r)
    (hr : ∀ r, HasDerivAt right (rightSlope r) r)
    (hsl : Continuous leftSlope) (hsr : Continuous rightSlope)
    (joined : left atPoint = right atPoint)
    (slope_joined : leftSlope atPoint = rightSlope atPoint) :
    ContDiff ℝ 1 (glue atPoint left right) := by
  rw [contDiff_one_iff_deriv]
  constructor
  · intro r
    exact (glue_hasDerivAt atPoint left right leftSlope rightSlope hl hr
      joined slope_joined r).differentiableAt
  · have derivative_eq : deriv (glue atPoint left right) =
        glue atPoint leftSlope rightSlope := by
      funext r
      exact (glue_hasDerivAt atPoint left right leftSlope rightSlope hl hr
        joined slope_joined r).deriv
    rw [derivative_eq]
    exact glue_continuous atPoint leftSlope rightSlope hsl hsr slope_joined

/-- A C0 field gives a C1 primitive across a join, with the cumulative constant. -/
theorem primitive_join_contDiff (left widthLeft widthRight initial : ℚ)
    (p q : Polynomial ℚ) (left_nonzero : widthLeft ≠ 0) (right_nonzero : widthRight ≠ 0)
    (joined : p.eval 1 = q.eval 0) :
    ContDiff ℝ 1 (glue ((left : ℝ) + (widthLeft : ℝ))
      (value left widthLeft (primitive widthLeft initial p))
      (value (left + widthLeft) widthRight
        (primitive widthRight (initial + widthLeft * moment p) q))) := by
  apply glue_contDiff _ _ _ (value left widthLeft p) (value (left + widthLeft) widthRight q)
  · exact primitive_hasDerivAt left widthLeft initial p left_nonzero
  · exact primitive_hasDerivAt (left + widthLeft) widthRight
      (initial + widthLeft * moment p) q right_nonzero
  · exact value_continuous _ _ _
  · exact value_continuous _ _ _
  · rw [value_right _ _ _ left_nonzero, primitive_right]
    simpa only [Rat.cast_add, primitive_left] using
      (value_left (left + widthLeft) widthRight
        (primitive widthRight (initial + widthLeft * moment p) q)).symm
  · rw [value_right _ _ _ left_nonzero, joined]
    simpa only [Rat.cast_add] using (value_left (left + widthLeft) widthRight q).symm

/-- Applied to the packet: each adjacent pair of its cumulative primitives is C1. -/
theorem Field.integrated_join_contDiff {n degree : Nat} (field : Field n degree)
    (i j : Fin n) (adjacent : j.val = i.val + 1) :
    ContDiff ℝ 1 (glue (field.mesh.right i : ℝ)
      (value (field.mesh.left i) (field.mesh.width i) (field.integrated i))
      (value (field.mesh.left j) (field.mesh.width j) (field.integrated j))) := by
  have right_eq : field.mesh.right i = field.mesh.left i + field.mesh.width i := by
    dsimp [Mesh.width]
    ring
  have next_left : field.mesh.left j = field.mesh.left i + field.mesh.width i := by
    rw [← right_eq]
    dsimp [Mesh.left, Mesh.right]
    congr 1
    exact Fin.ext adjacent
  have next_initial : cumulative field.increment j.val = cumulative field.increment i.val +
      field.mesh.width i * moment (field.polynomial i) := by
    rw [adjacent, prefix_step field.increment i]
    rfl
  have h := primitive_join_contDiff (field.mesh.left i) (field.mesh.width i)
    (field.mesh.width j) (cumulative field.increment i.val) (field.polynomial i)
    (field.polynomial j) (ne_of_gt (field.mesh.width_positive i))
    (ne_of_gt (field.mesh.width_positive j)) (field.nodal_join i j adjacent)
  simpa only [Field.integrated, next_left, next_initial, right_eq, Rat.cast_add] using h

end
end Navier.FreeSurface.PiecewisePolynomial
