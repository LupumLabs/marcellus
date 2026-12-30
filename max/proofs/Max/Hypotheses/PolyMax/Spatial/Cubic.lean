import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # A real sphere cannot contain a twisted cubic

Write homogeneous cubic coordinates in two charts. Seven distinct
samples extend the sphere equation to an identity. An odd projective
coordinate must vanish somewhere by the intermediate value theorem,
but the sphere has no real point at infinity.
-/

namespace Max.Hypotheses.PolyMax.Spatial

open Polynomial Finset

set_option autoImplicit false
noncomputable section

abbrev Four := Fin 4 → ℝ

def cubic (a : Four) (x y : ℝ) :=
  a 0 * x ^ 3 + a 1 * x ^ 2 * y + a 2 * x * y ^ 2 + a 3 * y ^ 3

private def poly (a : Four) : ℝ[X] :=
  C (a 0) + C (a 1) * X ^ 1 + C (a 2) * X ^ 2 + C (a 3) * X ^ 3

private theorem degree (a : Four) : (poly a).natDegree ≤ 3 := by
  have le (r : ℝ) (k : ℕ) (h : k ≤ 3) : (C r * X ^ k).natDegree ≤ 3 :=
    (natDegree_C_mul_le _ _).trans (by simpa using h)
  exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le (by simp) (le _ 1 (by decide))) (le _ 2 (by decide)))
    (le _ 3 le_rfl)

private theorem eval_poly (a : Four) (t : ℝ) : (poly a).eval t = cubic a 1 t := by
  simp [poly, cubic]

theorem cubic_injective {ι : Type*} {s : Finset ι} {t : ι → ℝ}
    (inj : Set.InjOn t s) (size : 4 ≤ s.card) {a : Four}
    (zero : ∀ i ∈ s, cubic a 1 (t i) = 0) : a = 0 := by
  have h : poly a = 0 := by
    apply (poly a).eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (f := fun i : s => t i) (fun i j hij => Subtype.ext (inj i.property j.property hij))
    · intro i
      exact (eval_poly _ _).trans (zero i i.property)
    · rw [Fintype.card_coe]
      exact lt_of_le_of_lt (degree a) size
  ext i
  have he := congrArg (fun p : ℝ[X] => p.coeff i) h
  fin_cases i <;> norm_num [poly, coeff_C_mul_X_pow, coeff_C] at he ⊢ <;> exact he

private theorem odd_root (a : Four) :
    ∃ u : ℝ, cubic a 1 u = 0 ∨ cubic a u 1 = 0 := by
  let g := fun u => cubic a 1 u * cubic a u 1
  have cont : Continuous g := by unfold g cubic; fun_prop
  have neg : g (-1) ≤ 0 := by
    have e : cubic a (-1) 1 = -cubic a 1 (-1) := by unfold cubic; ring
    unfold g
    rw [e]
    nlinarith [sq_nonneg (cubic a 1 (-1))]
  have pos : 0 ≤ g 1 := mul_self_nonneg _
  obtain ⟨u, _, hu⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
    cont.continuousOn (show 0 ∈ Set.Icc (g (-1)) (g 1) from ⟨neg, pos⟩)
  exact ⟨u, mul_eq_zero.mp hu⟩

def sphereEq (r : ℝ) (v : Four) : Prop :=
  v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = r ^ 2 * v 0 ^ 2

private theorem extend {ι : Type*} {s : Finset ι} {t : ι → ℝ}
    (inj : Set.InjOn t s) (size : 7 ≤ s.card) (a : Fin 4 → Four) (r : ℝ)
    (points : ∀ i ∈ s, sphereEq r (fun j => cubic (a j) 1 (t i))) (u : ℝ) :
    sphereEq r (fun j => cubic (a j) 1 u) := by
  let q := poly (a 1) ^ 2 + poly (a 2) ^ 2 + poly (a 3) ^ 2 - C (r ^ 2) * poly (a 0) ^ 2
  have eval (v : ℝ) : q.eval v = 0 ↔ sphereEq r (fun j => cubic (a j) 1 v) := by
    simp only [q, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_poly,
      sphereEq, sub_eq_zero]
  have sq (j) : (poly (a j) ^ 2).natDegree ≤ 6 := by
    rw [natDegree_pow]
    exact Nat.mul_le_mul_left 2 (degree _)
  have eq : q = 0 := by
    apply q.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (f := fun i : s => t i) (fun i j hij => Subtype.ext (inj i.property j.property hij))
    · exact fun i => (eval _).mpr (points i i.property)
    · rw [Fintype.card_coe]
      apply lt_of_le_of_lt _ size
      exact natDegree_sub_le_of_le (natDegree_add_le_of_degree_le
        (natDegree_add_le_of_degree_le (sq _) (sq _)) (sq _))
        ((natDegree_C_mul_le _ _).trans (sq _))
  exact (eval u).mp (by rw [eq, eval_zero])

private def reverse (v : Four) : Four := ![v 3, v 2, v 1, v 0]

private theorem rev (v : Four) (t : ℝ) : cubic (reverse v) 1 t = cubic v t 1 := by
  simp [reverse, cubic, Matrix.cons_val_two, Matrix.cons_val_three]
  ring

theorem sphereEq.smul {v : Four} {r : ℝ} (h : sphereEq r v) (b : ℝ) :
    sphereEq r (fun j => b * v j) := by
  unfold sphereEq at h ⊢
  simp only [mul_pow]
  rw [← mul_add, ← mul_add, h, mul_left_comm]

theorem no_cubic {ι : Type*} {s : Finset ι} {t : ι → ℝ}
    (inj : Set.InjOn t s) (size : 7 ≤ s.card) (nz : ∀ i ∈ s, t i ≠ 0)
    (a : Fin 4 → Four) (r : ℝ)
    (points : ∀ i ∈ s, sphereEq r (fun j => cubic (a j) 1 (t i)))
    (span : ∀ u v : ℝ, (∀ j, cubic (a j) u v = 0) → ∀ z, cubic z u v = 0) : False := by
  have right (u : ℝ) : sphereEq r (fun j => cubic (a j) u 1) := by
    have inj' : Set.InjOn (fun i => (t i)⁻¹) s := fun _ hi _ hj he =>
      inj hi hj (inv_injective he)
    have eq (i) (hi : i ∈ s) (j) :
        cubic (reverse (a j)) 1 (t i)⁻¹ = (t i)⁻¹ ^ 3 * cubic (a j) 1 (t i) := by
      rw [rev]
      have ne := nz i hi
      unfold cubic
      field_simp
    have he := extend inj' size (fun j => reverse (a j)) r (by
      intro i hi
      simp only [eq i hi]
      exact (points i hi).smul _) u
    simpa only [rev] using he
  have vanish (u v) (hs : sphereEq r (fun j => cubic (a j) u v)) (h : cubic (a 0) u v = 0) :
      ∀ z, cubic z u v = 0 := by
    apply span
    simp only [sphereEq, h] at hs
    intro j
    fin_cases j <;> norm_num <;>
      nlinarith! [sq_nonneg (cubic (a 1) u v), sq_nonneg (cubic (a 2) u v),
        sq_nonneg (cubic (a 3) u v)]
  obtain ⟨u, hl | hr⟩ := odd_root (a 0)
  · have hs := vanish 1 u (extend inj size a r points u) hl ![1, 0, 0, 0]
    norm_num [cubic, Matrix.cons_val_two, Matrix.cons_val_three] at hs
  · have hs := vanish u 1 (right u) hr ![0, 0, 0, 1]
    norm_num [cubic, Matrix.cons_val_two, Matrix.cons_val_three] at hs

end
end Max.Hypotheses.PolyMax.Spatial
