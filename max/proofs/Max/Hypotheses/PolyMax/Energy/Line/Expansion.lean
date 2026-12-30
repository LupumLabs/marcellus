import Max.Hypotheses.PolyMax.Curve.Rational
import Max.Hypotheses.PolyMax.Energy.Basic

/-! # Scalar levels on a rational path

Each ordered pair of charges contributes a polynomial of degree at
most 6d times a power −5/2 of a polynomial of degree at most 4d.
The remaining scalar factor is positive on the physical domain.
-/

namespace Max.Hypotheses.PolyMax.Energy

open Electrostatics Curve Polynomial Finset
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {a : Coordinates} {b : ℝ[X]}
  {t : ℝ} {x : Space}

/-- The observable in direction v. Use only off the sites and field zeros. -/
def scalar (p : Fin n → Space) (q : Fin n → ℝ) (v x : Space) : ℝ :=
  ⟪v,level p q x⟫

namespace Line

private def dot (a b : Coordinates) : ℝ[X] := ∑ j, a j * b j

private def project (v : Space) (a : Coordinates) : ℝ[X] := ∑ j, C (v j) * a j

private theorem dot_eval (a b : Coordinates) (t : ℝ) :
    (dot a b).eval t = ⟪path a t,path b t⟫ := by
  simp [dot, eval_finsetSum, PiLp.inner_apply, mul_comm]

private theorem project_eval (v : Space) (a : Coordinates) (t : ℝ) :
    (project v a).eval t = ⟪v,path a t⟫ := by
  simp [project, eval_finsetSum, PiLp.inner_apply, mul_comm]

def base (p : Fin n → Space) (a : Coordinates) (b : ℝ[X]) (k : Fin n × Fin n) :=
  square a b p k.1 * square a b p k.2

def numerator (p : Fin n → Space) (q : Fin n → ℝ) (a : Coordinates) (b : ℝ[X])
    (v : Space) (c : ℝ) (k : Fin n × Fin n) : ℝ[X] :=
  let U := offset a b p
  let B := square a b p
  let D := dot (U k.1) (U k.2)
  C (q k.1 * q k.2) * (B k.2 * (b * (B k.1 * project v (U k.2) -
    C 3 * (D * project v (U k.1))) + C c * (B k.1 * D)))

theorem base_degree (p : Fin n → Space) (ha : ∀ j, (a j).natDegree ≤ d)
    (hb : b.natDegree ≤ d) (k : Fin n × Fin n) : (base p a b k).natDegree ≤ 6*d := by
  apply natDegree_mul_le.trans
  have := square_degree ha hb p k.1
  have := square_degree ha hb p k.2
  omega

theorem numerator_degree (p : Fin n → Space) (q : Fin n → ℝ)
    (ha : ∀ j, (a j).natDegree ≤ d) (hb : b.natDegree ≤ d)
    (v : Space) (c : ℝ) (k : Fin n × Fin n) : (numerator p q a b v c k).natDegree ≤ 6*d := by
  have dp (i) : (project v (offset a b p i)).natDegree ≤ d :=
    natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (natDegree_C_mul_le _ _).trans (offset_degree ha hb p i j)
  have dd : (dot (offset a b p k.1) (offset a b p k.2)).natDegree ≤ 2*d := by
    rw [two_mul]
    exact natDegree_sum_le_of_forall_le _ _ fun j _ => natDegree_mul_le.trans
      (Nat.add_le_add (offset_degree ha hb p k.1 j) (offset_degree ha hb p k.2 j))
  have di := square_degree ha hb p k.1
  unfold numerator
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_mul_le.trans
  rw [show 6*d = 2*d + 4*d by omega]
  apply Nat.add_le_add (square_degree ha hb p k.2)
  apply natDegree_add_le_of_degree_le
  · apply natDegree_mul_le.trans
    rw [show 4*d = d + (2*d + d) by omega]
    exact Nat.add_le_add hb ((natDegree_sub_le _ _).trans <| max_le
      (natDegree_mul_le.trans (Nat.add_le_add di (dp k.2)))
      ((natDegree_C_mul_le _ _).trans <| natDegree_mul_le.trans (Nat.add_le_add dd (dp k.1))))
  · rw [show 4*d = 2*d + 2*d by omega]
    exact (natDegree_C_mul_le _ _).trans <| natDegree_mul_le.trans (Nat.add_le_add di dd)

private def pair (p : Fin n → Space) (q : Fin n → ℝ) (v : Space) (c : ℝ)
    (x : Space) (k : Fin n × Fin n) :=
  let W := weight p q x
  let U (i) := x - p i
  W k.1 * (W k.2 * ⟪v,U k.2⟫) -
    3*q k.1 / dist x (p k.1)^5 * (W k.2 * ⟪U k.1,U k.2⟫) * ⟪v,U k.1⟫ +
    c * (W k.1 * (W k.2 * ⟪U k.1,U k.2⟫))

private theorem pair_sum (v : Space) (c : ℝ) (nz : field p q x ≠ 0) :
    ∑ k, pair p q v c x k = ‖field p q x‖^2 * (c - scalar p q v x) := by
  have h : ‖field p q x‖^2 * (c - scalar p q v x) =
      ⟪v,jacobian p q x (field p q x)⟫ + c * ⟪field p q x,field p q x⟫ := by
    rw [scalar, level, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hn := norm_ne_zero_iff.mpr nz
    field_simp
    ring
  rw [h, jacobian_apply, inner_sum, field, sum_inner, mul_sum, ← sum_add_distrib,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [pair, inner_sub_right, real_inner_smul_right, real_inner_smul_left,
    inner_sum, mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib, weight]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem positive (ht : b.eval t ≠ 0) (away : ∀ i, rational a b t ≠ p i) :
    t ∈ Positive (base p a b) := by
  have all := (positive_iff ht).mpr away
  intro k
  rw [base, eval_mul]
  exact mul_pos (all _) (all _)

private theorem pair_eval (v : Space) (c : ℝ) (ht : b.eval t ≠ 0)
    (away : ∀ i, rational a b t ≠ p i) (q : Fin n → ℝ) (k : Fin n × Fin n) :
    (numerator p q a b v c k).eval t * (base p a b k).eval t ^ (-(5:ℝ)/2) =
      (b.eval t ^ 4)⁻¹ * pair p q v c (rational a b t) k := by
  let x := rational a b t
  have eq : (base p a b k).eval t =
      (b.eval t ^ 2 * dist x (p k.1) * dist x (p k.2))^2 := by
    simp only [x, base, eval_mul, square_eval ht, mul_pow, sq_abs]
    ring
  rw [eq, inverse_power (k := 5) (e := -5 / 2) (by positivity) (by norm_num)]
  simp only [numerator, eval_mul, eval_add, eval_sub, eval_C, project_eval, dot_eval,
    square_eval ht, offset_eval ht, real_inner_smul_left, real_inner_smul_right,
    mul_pow, sq_abs, pair, weight, x]
  have hi := dist_ne_zero.mpr (away k.1)
  have hj := dist_ne_zero.mpr (away k.2)
  field_simp

theorem expansion (v : Space) (c : ℝ) (ht : b.eval t ≠ 0)
    (away : ∀ i, rational a b t ≠ p i) (nz : field p q (rational a b t) ≠ 0) :
    ∑ k, (numerator p q a b v c k).eval t * (base p a b k).eval t ^ (-(5:ℝ)/2) =
      ((b.eval t ^ 4)⁻¹ * ‖field p q (rational a b t)‖^2) * (c - scalar p q v (rational a b t)) := by
  rw [mul_assoc, ← pair_sum v c nz, mul_sum]
  exact sum_congr rfl fun k _ => pair_eval v c ht away q k

end Line
end
end Max.Hypotheses.PolyMax.Energy
