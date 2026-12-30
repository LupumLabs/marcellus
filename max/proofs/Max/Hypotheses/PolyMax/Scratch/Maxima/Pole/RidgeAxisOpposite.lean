import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisOppositeScalar
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisGlobal

/-! # Opposite-bisector exclusion by a vertical test

For one observation use K times the vertical Hessian minus twice the vertical
field. Use the analogous test at the second observation with reversed vertical
direction and coefficient M. The sum of the tests is nonnegative per site,
whereas each test is strictly negative at the respective maximum.

This argument allows unequal nonpositive marked strengths. It requires both
observations and all unmarked sites to lie on the perpendicular bisector.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisOpposite

open Challenge Electrostatics Finset DefectBasic Ridge RidgeAxisFrame RidgeAxis
open RidgeAxisOppositeScalar
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i l : Fin n}
  {v e X u : Space} {b K M x y R S a t w : ℝ}

/-- Weighted vertical Hessian minus twice the projected field for a unit source.
The projection t is taken along the chosen unit vertical direction. -/
def test (K t R : ℝ) := K * (3 * t ^ 2 / R ^ 5 - 1 / R ^ 3) - 2 * t / R ^ 3

/-- A nondegenerate maximum makes the total test negative. -/
theorem negative (h : Maximum p q v b X) (unit : ‖u‖ = 1) (tangent : ⟪v, u⟫ = 0)
    (hK : 0 < K) :
    ∑ j, q j * test K ⟪X - p j, u⟫ (dist X (p j)) < 0 := by
  obtain ⟨away, eq⟩ := mem_iff.mp h.1
  have down := h.2.2 u tangent (fun h => by simp [h] at unit)
  have fieldEq := congrArg (fun Y => ⟪Y, u⟫) eq
  simp only [field, sum_inner, real_inner_smul_left, weight, inner_zero_left] at fieldEq
  rw [Offplane.hessian_self away, unit, one_pow, mul_one] at down
  refine lt_of_eq_of_lt ?_ (mul_neg_of_pos_of_neg hK down)
  rw [← sub_zero (K * _), ← mul_zero (2 : ℝ), ← fieldEq, mul_sum, ← sum_sub_distrib, mul_sum,
    mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold test weight
  ring

private theorem mark (hR : 0 < R) (eq : R ^ 2 = a + x ^ 2) :
    test K x R = K * (2 * x ^ 2 - a) / R ^ 5 - 2 * x / R ^ 3 := by
  unfold test
  field_simp
  linear_combination -K * eq

theorem axis_source (ht : t ≠ 0) :
    test K t |t| = 2 * ((K - t) / |t| ^ 3) := by
  unfold test
  have hn := abs_ne_zero.mpr ht
  field_simp
  rw [sq_abs]
  ring

variable (A : Axes p i l v e b)

private theorem positive_pair {j : Fin n} (site : dist (p j) (p i) = dist (p j) (p l))
    (away : A.axis x ≠ p j) (away' : A.axis (-y) ≠ p j)
    (bound : ∀ t w : ℝ, t + w = x + y → t ≠ 0 → w ≠ 0 →
      0 ≤ (K - t) / |t| ^ 3 + (M - w) / |w| ^ 3) :
    0 ≤ test K ⟪A.axis x - p j, A.u⟫ (dist (A.axis x) (p j)) +
      test M ⟪A.axis (-y) - p j, -A.u⟫ (dist (A.axis (-y)) (p j)) := by
  have hz := A.site j site
  have ht : x - A.z j ≠ 0 :=
    sub_ne_zero.mpr fun he => away ((congrArg A.axis he).trans hz)
  have hw : y + A.z j ≠ 0 := by
    intro he
    exact away' ((congrArg A.axis (show -y = A.z j by linarith)).trans hz)
  rw [← hz, inner_neg_right, A.axis_sub, A.axis_sub, A.axis_dist, A.axis_dist,
    show -y - A.z j = -(y + A.z j) by ring, neg_neg, abs_neg,
    axis_source ht, axis_source hw, ← mul_add]
  exact mul_nonneg (by norm_num) (bound _ _ (by ring) ht hw)

/-- Unequal strengths are allowed at the marks. Only the positions of the
observations and the other sites are restricted to the bisector. -/
theorem no_pair (neg : q i ≤ 0) (neg' : q l ≤ 0) (pos : ∀ j, j ≠ i → j ≠ l → 0 ≤ q j)
    (sites : Bisected p i l) (hx : 0 < x) (hy : 0 < y)
    (h : Maximum p q v b (A.axis x)) (h' : Maximum p q v b (A.axis (-y))) : False := by
  have away := (mem_iff.mp h.1).1
  have away' := (mem_iff.mp h'.1).1
  have hR := dist_pos.mpr (away i)
  have hS := dist_pos.mpr (away' i)
  obtain ⟨di, dl⟩ := A.mark_dist x
  obtain ⟨ei, el⟩ := A.mark_dist (-y)
  rw [neg_sq] at ei el
  obtain ⟨K, M, hK, hM, source, marks⟩ := weights hx hy hR hS (sq_nonneg A.L) di ei
  have pair := add_neg (negative h A.up A.vertical hK)
    (negative h' (by rw [norm_neg, A.up] : ‖-A.u‖ = 1)
      (by rw [inner_neg_right, A.vertical, neg_zero]) hM)
  rw [← sum_add_distrib] at pair
  apply pair.not_ge
  refine sum_nonneg fun j _ => ?_
  rw [← mul_add]
  obtain ⟨hi, hl⟩ := A.mark_dot x
  obtain ⟨hi', hl'⟩ := A.mark_dot (-y)
  by_cases ji : j = i
  · rw [ji, hi, inner_neg_right, hi', neg_neg, mark hR di, mark hS ei]
    exact mul_nonneg_of_nonpos_of_nonpos neg marks
  by_cases jl : j = l
  · have r := (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (dl.trans di.symm)
    have s := (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (el.trans ei.symm)
    rw [jl, hl, inner_neg_right, hl', neg_neg, r, s, mark hR di, mark hS ei]
    exact mul_nonneg_of_nonpos_of_nonpos neg' marks
  exact mul_nonneg (pos j ji jl) (positive_pair A (sites j ji jl) (away j) (away' j) source)

/-- The exact opposite-side hypothesis of the global count, discharged within Pole. -/
theorem excludes (f : Frame p i l v e b) (neg : q i ≤ 0) (neg' : q l ≤ 0)
    (pos : ∀ j, j ≠ i → j ≠ l → 0 ≤ q j) (sites : Bisected p i l) :
    RidgeAxisGlobal.Excludes p q i l v e b := by
  intro X Y plane plane' up dn equ equ' ex ey down down'
  let B := axes f
  have first := B.on_axis plane (B.offset_zero equ)
  have second := B.on_axis plane' (B.offset_zero equ')
  have hx := (B.mem_side X).mp up
  have hy : 0 < -B.height Y := by
    rw [neg_pos]
    change ⟪Y - B.o, B.u⟫ < 0
    have hm : 0 < ‖e‖ := norm_pos_iff.mpr f.nonzero
    conv_lhs at dn => rw [← B.align]
    rw [real_inner_smul_left, B.left, ← sub_sub, inner_sub_right, real_inner_smul_right,
      B.orth, mul_zero, sub_zero, real_inner_comm] at dn
    exact neg_of_mul_neg_right dn hm.le
  apply no_pair B neg neg' pos sites hx hy
  · rw [first]
    exact ⟨ex, plane, down⟩
  rw [neg_neg, second]
  exact ⟨ey, plane', down'⟩

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeAxisOpposite
