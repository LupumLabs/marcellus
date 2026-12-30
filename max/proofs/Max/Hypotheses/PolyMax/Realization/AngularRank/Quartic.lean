import Max.Hypotheses.PolyMax.Realization.Circle

/-! # Angular stationarity on one circle

After clearing the two negative frequencies the stationarity equation
is a quartic in the complex coordinate. Its constant term is minus the
product of the projected position and the projected test vector.
-/

namespace Max.Hypotheses.PolyMax.Realization.AngularRank

open Modes Polynomial Complex
open scoped RealInnerProductSpace ComplexConjugate

set_option autoImplicit false
noncomputable section

variable {i j : Fin 3} {x h u : Space}

/-- Infinitesimal rotation in the ordered coordinate plane. -/
def turn (i j : Fin 3) (u : Space) : Space :=
  EuclideanSpace.single j (u i) - EuclideanSpace.single i (u j)

theorem inner_turn (i j : Fin 3) (x u : Space) :
    ⟪x, turn i j u⟫ = u i * x j - u j * x i := by
  simp [turn, inner_sub_right, EuclideanSpace.inner_single_right, mul_comm]

theorem self_turn (i j : Fin 3) (u : Space) : ⟪u, turn i j u⟫ = 0 := by
  rw [inner_turn, mul_comm, sub_self]

/-- The directional field variation tested against h, with the strength
and inverse fifth power of the distance removed. -/
def test (i j : Fin 3) (x h u : Space) :=
  -⟪h,turn i j u⟫ * (1 + ‖x‖^2 - 2 * ⟪x,u⟫) +
    3 * ⟪x,turn i j u⟫ * (⟪h,x⟫ - ⟪h,u⟫)

private def spin (a : ℂ) : ℂ[X] := C a - C (conj a) * X^2

private def height (a c r : ℂ) : ℂ[X] := C c * X - C r * (C a + C (conj a) * X^2)

private def quartic (a b A B : ℂ) : ℂ[X] :=
  -(spin b * height a (2*A) 2) + C 3 * (spin a * height b (2*B) 1)

private theorem degree (a b A B : ℂ) : (quartic a b A B).natDegree ≤ 4 := by
  have sq (u : ℂ) : (C (conj u) * X^2).natDegree ≤ 2 :=
    (natDegree_C_mul_le ..).trans (by simp)
  have s (u : ℂ) : (spin u).natDegree ≤ 2 :=
    natDegree_sub_le_of_le (by simp : (C u).natDegree ≤ 2) (sq _)
  have h (u c r : ℂ) : (height u c r).natDegree ≤ 2 :=
    natDegree_sub_le_of_le ((natDegree_C_mul_le ..).trans (by simp : (X : ℂ[X]).natDegree ≤ 2))
      ((natDegree_C_mul_le ..).trans (natDegree_add_le_of_degree_le (by simp) (sq u)))
  rw [quartic]
  apply natDegree_add_le_of_degree_le
  · rw [natDegree_neg]
    exact natDegree_mul_le_of_le (s _) (h ..)
  exact (natDegree_C_mul_le ..).trans (natDegree_mul_le_of_le (s _) (h ..))

private theorem eval_spin (ne : i ≠ j) (flat : OnPlane i j u) (unit : ‖u‖ = 1) (x : Space) :
    (spin (coord i j x)).eval (coord i j u) =
      coord i j u * (2 * (⟪x, turn i j u⟫ : ℂ) * I) := by
  have e : 2 * (⟪x,turn i j u⟫ : ℂ) * I =
      coord i j x * conj (coord i j u) - conj (coord i j x) * coord i j u := by
    rw [inner_turn]
    apply Complex.ext <;> simp [coord]
    ring
  simp only [spin, eval_sub, eval_C, eval_mul, eval_pow, eval_X, e]
  linear_combination -coord i j x * coord_mul_conj ne flat unit

private theorem eval_height (ne : i ≠ j) (flat : OnPlane i j u) (unit : ‖u‖ = 1)
    (x : Space) (c r : ℂ) :
    (height (coord i j x) c r).eval (coord i j u) =
      coord i j u * (c - r * (2 * (⟪x,u⟫ : ℂ))) := by
  simp only [height, eval_sub, eval_mul, eval_C, eval_X, eval_add, eval_pow,
    coord_inner ne flat]
  linear_combination r * coord i j x * coord_mul_conj ne flat unit

private theorem eval_quartic (ne : i ≠ j) (flat : OnPlane i j u) (unit : ‖u‖ = 1)
    (x h : Space) :
    (quartic (coord i j x) (coord i j h) (1 + ‖x‖^2 : ℝ) ⟪h,x⟫).eval (coord i j u) =
      4 * I * coord i j u ^ 2 * test i j x h u := by
  simp only [quartic, eval_add, eval_neg, eval_mul, eval_C, eval_spin ne flat unit,
    eval_height ne flat unit, test]
  push_cast
  ring

private theorem projected_zero {a b A B : ℂ} (nz : A ≠ 0) (zero : quartic a b A B = 0) :
    b = 0 := by
  have ab : a * b = 0 := by
    have e := congrArg (Polynomial.eval 0) zero
    simp [quartic, spin, height] at e
    linear_combination -e
  rcases mul_eq_zero.mp ab with rfl | e
  · have eq : spin b * (C (2 * A) * X) = 0 := by
      simpa [quartic, height, show spin 0 = 0 by simp [spin]] using zero
    have sb := (mul_eq_zero.mp eq).resolve_right
      (mul_ne_zero (C_ne_zero.mpr (mul_ne_zero two_ne_zero nz)) X_ne_zero)
    simpa [spin] using congrArg (Polynomial.eval 0) sb
  exact e

/-- Stationarity at five distinct sites forces the test vector to be
normal to the entire circle, even if the observation point is on its axis. -/
theorem normal {ι : Type*} [Fintype ι] {p : ι → Space} (ne : i ≠ j)
    (inj : Function.Injective p) (unit : ∀ l, ‖p l‖ = 1) (flat : ∀ l, OnPlane i j (p l))
    (size : 5 ≤ Fintype.card ι) (zero : ∀ l, test i j x h (p l) = 0) :
    h i = 0 ∧ h j = 0 := by
  let P := quartic (coord i j x) (coord i j h) (1 + ‖x‖^2 : ℝ) ⟪h,x⟫
  have distinct : Function.Injective (coord i j ∘ p) :=
    fun l m e => inj (coord_inj ne (flat l) (flat m) e)
  have eq : P = 0 := by
    apply P.eq_zero_of_natDegree_lt_card_of_eval_eq_zero distinct
    · intro l
      unfold P
      rw [Function.comp_apply, eval_quartic ne (flat l) (unit l), zero, ofReal_zero, mul_zero]
    · exact (degree ..).trans_lt size
  have b := projected_zero (ofReal_ne_zero.mpr (by positivity)) eq
  exact ⟨by simpa [coord] using congrArg Complex.re b, by simpa [coord] using congrArg Complex.im b⟩

end
end Max.Hypotheses.PolyMax.Realization.AngularRank
