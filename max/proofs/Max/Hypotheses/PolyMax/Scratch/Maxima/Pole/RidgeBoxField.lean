import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBoxPlane
import Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBoxValid
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # The tested sums are the physical field and its angular derivatives

The circle tangent Z is obtained by rotating the displacement about the
pole through a positive right angle. The angular equation uses the field
of the five other sites. Its derivative includes a term for the variation
of Z, in addition to the Jacobian of the field.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBoxField

open Electrostatics Challenge Function Finset Ridge RidgeBoxPlane RidgeBoxTest RidgeBoxValid
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable (P : Fin 6 → Site ℝ) (x y : ℝ)

/-- Position map and charges, with the pole at label 2. -/
def loc (i : Fin 6) := pt (P i).a (P i).c
def strengths (i : Fin 6) := (P i).q
def bg := update (strengths P) 2 0

/-- Tangent in the direction of increasing polar angle. -/
def Z := pt ((P 2).c - y) (x - (P 2).a)

/-- Test the background field against the rotating tangent. -/
def B := ⟪field (loc P) (bg P) (pt x y), Z P x y⟫

private theorem total_eval (g : Row ℝ → ℝ) (hg : ∀ u v, g (u + v) = g u + g v)
    (f : Fin 6 → Row ℝ) (v : Fin 6 → ℝ) (zero : v 2 = 0)
    (agree : ∀ i, i ≠ 2 → g (f i) = v i) : g (total f) = ∑ i, v i := by
  rw [total, hg, hg, hg, hg, agree 0 (by decide), agree 1 (by decide), agree 3 (by decide),
    agree 4 (by decide), agree 5 (by decide)]
  have eq : (∑ i, v i) = v 0 + (v 1 + (v 2 + (v 3 + (v 4 + v 5)))) := by
    simp [Fin.sum_univ_succ]
  rw [eq, zero]
  ring

private theorem radius_sq (i : Fin 6) :
    radius x y (P i) = dist (pt x y) (loc P i) ^ 2 := by
  rw [loc, dist_sq, sep, radius, sq, sq]

private theorem term_b (i : Fin 6) : (items P x y i).b =
    ⟪weight (loc P) (strengths P) (pt x y) i • (pt x y - loc P i), Z P x y⟫ := by
  simp only [items, term, radius_sq, Real.sqrt_inv, Real.sqrt_sq dist_nonneg,
    weight, strengths, real_inner_smul_left, loc, Z, pt_sub, pt_inner, div_eq_mul_inv]
  ring

private theorem term_f (i : Fin 6) : (items P x y i).f =
    ⟪weight (loc P) (strengths P) (pt x y) i • (pt x y - loc P i), pt 1 0⟫ := by
  simp only [items, term, radius_sq, Real.sqrt_inv, Real.sqrt_sq dist_nonneg,
    weight, strengths, real_inner_smul_left, loc, pt_sub, pt_inner, div_eq_mul_inv]
  ring

private theorem term_d (s t : ℝ) (i : Fin 6) :
    s * (items P x y i).dx + t * (items P x y i).dy =
      ⟪(strengths P i / dist (pt x y) (loc P i) ^ 3) • pt s t -
        (3 * strengths P i / dist (pt x y) (loc P i) ^ 5 * ⟪pt x y - loc P i, pt s t⟫) •
          (pt x y - loc P i), Z P x y⟫ +
        ⟪weight (loc P) (strengths P) (pt x y) i • (pt x y - loc P i), pt (-t) s⟫ := by
  simp only [items, term, radius_sq, Real.sqrt_inv, Real.sqrt_sq dist_nonneg,
    weight, strengths, inner_sub_left, real_inner_smul_left, loc, Z, pt_sub, pt_inner,
    div_eq_mul_inv]
  ring

theorem angular_eq : (total (items P x y)).b = B P x y := by
  rw [B, field, sum_inner]
  apply total_eval Row.b (by intros; rfl)
  · simp [weight, bg]
  intro i hi
  simpa only [weight, bg, update_of_ne hi] using term_b P x y i

theorem background_eq :
    (total (items P x y)).f = ⟪field (loc P) (bg P) (pt x y), pt 1 0⟫ := by
  rw [field, sum_inner]
  apply total_eval Row.f (by intros; rfl)
  · simp [weight, bg]
  intro i hi
  simpa only [weight, bg, update_of_ne hi] using term_f P x y i

theorem full_eq :
    (total (items P x y)).f + (items P x y 2).f =
      ⟪field (loc P) (strengths P) (pt x y), pt 1 0⟫ := by
  have change := field_change (loc P) (strengths P) 2 (strengths P 2) 0 (pt x y)
  rw [update_eq_self, sub_zero] at change
  rw [background_eq, term_f, change, inner_add_left]
  rfl

/-- The two tested derivatives combine to give the variation along any direction. -/
theorem deriv_eq (s t : ℝ) :
    s * (total (items P x y)).dx + t * (total (items P x y)).dy =
      ⟪jacobian (loc P) (bg P) (pt x y) (pt s t), Z P x y⟫ +
        ⟪field (loc P) (bg P) (pt x y), pt (-t) s⟫ := by
  rw [jacobian_apply, field, sum_inner, sum_inner, ← sum_add_distrib]
  apply total_eval (fun r => s * r.dx + t * r.dy)
  · intro u v
    change s * (u.dx + v.dx) + t * (u.dy + v.dy) =
      s * u.dx + t * u.dy + (s * v.dx + t * v.dy)
    ring
  · simp [weight, bg]
  · intro i hi
    simpa only [weight, bg, update_of_ne hi] using term_d P x y s t i

theorem vertical_deriv (away : ∀ i, pt x y ≠ loc P i) :
    HasDerivAt (B P x) (total (items P x y)).dy y := by
  have path : HasDerivAt (pt x) (pt 0 1) y := by
    simpa only [pt_smul, pt_add, mul_one, mul_zero, add_zero, zero_add, one_smul] using!
      HasDerivAt.const_add (pt x 0) ((hasDerivAt_id' y).smul_const (pt 0 1))
  have turn : HasDerivAt (Z P x) (pt (-1) 0) y := by
    simpa only [Z, pt_smul, pt_add, mul_neg_one, mul_zero, add_zero, zero_add, one_smul,
      sub_eq_add_neg] using!
      HasDerivAt.const_add (pt (P 2).c (x - (P 2).a))
        ((hasDerivAt_id' y).smul_const (pt (-1) 0))
  have h := (hasStrictFDerivAt_field (q := bg P) away).hasFDerivAt.comp_hasDerivAt y path
  have eq := deriv_eq P x y 0 1
  rw [zero_mul, zero_add, one_mul] at eq
  rw [eq, add_comm]
  simpa only [comp_def] using! h.inner ℝ turn

theorem continuousAt_B (away : ∀ i, pt x y ≠ loc P i) :
    ContinuousAt (fun t : ℝ × ℝ => B P t.1 t.2) (x, y) := by
  have F := (hasStrictFDerivAt_field (q := bg P) away).continuousAt.comp
    (f := fun t : ℝ × ℝ => pt t.1 t.2) (x := (x, y))
    (pt_cont.continuousAt (x := (x, y)))
  have tang : Continuous (fun t : ℝ × ℝ => Z P t.1 t.2) :=
    pt_cont.comp (show Continuous (fun t : ℝ × ℝ => ((P 2).c - t.2, t.1 - (P 2).a)) by
      fun_prop)
  exact F.inner tang.continuousAt

end
end Max.Hypotheses.PolyMax.Scratch.Maxima.Pole.RidgeBoxField
