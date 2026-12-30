import Max.Hypotheses.PolyMax.Height.Hessian.Polynomial

/-! # Degree and coefficient bounds for the cleared Hessian equation

Each entry has degree at most `2*n+1`. Its coefficient weight is at
most `n * (6*n^2)^n`, including the substituted contribution of site
zero. Expansion of a three-dimensional determinant costs six triple
products. The final bounds use the common incidence budgets.
-/

namespace Max.Hypotheses.PolyMax.Height.Hessian

open Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ}

open Incidence MvPolynomial

private theorem det_degree {σ : Type} (A : Matrix (Fin 3) (Fin 3) (Poly σ))
    (d : ℕ) (bound : ∀ a b, (A a b).totalDegree ≤ d) : A.det.totalDegree ≤ 3*d := by
  have triple (i j k) : (A 0 i * A 1 j * A 2 k).totalDegree ≤ 3*d := by
    rw [show 3*d = d+d+d by omega]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add
      ((totalDegree_mul _ _).trans (Nat.add_le_add (bound _ _) (bound _ _))) (bound _ _))
  rw [Matrix.det_fin_three]
  have sub {p q : Poly σ} (hp : p.totalDegree ≤ 3*d) (hq : q.totalDegree ≤ 3*d) :=
    (totalDegree_sub p q).trans (max_le hp hq)
  have add {p q : Poly σ} (hp : p.totalDegree ≤ 3*d) (hq : q.totalDegree ≤ 3*d) :=
    (totalDegree_add p q).trans (max_le hp hq)
  exact sub (add (add (sub (sub (triple 0 1 2) (triple 0 2 1))
    (triple 1 0 2)) (triple 1 2 0)) (triple 2 0 1)) (triple 2 1 0)

private theorem det_weight {σ : Type} (A : Matrix (Fin 3) (Fin 3) (Poly σ))
    (W : ℕ) (bound : ∀ a b, weight (A a b) ≤ W) : weight A.det ≤ 6*W^3 := by
  have triple (i j k) : weight (A 0 i * A 1 j * A 2 k) ≤ W^3 := by
    rw [pow_succ,sq]
    exact (weight_mul_le _ _).trans (Nat.mul_le_mul
      ((weight_mul_le _ _).trans (Nat.mul_le_mul (bound _ _) (bound _ _))) (bound _ _))
  rw [Matrix.det_fin_three,show 6*W^3 = W^3+W^3+W^3+W^3+W^3+W^3 by omega]
  have sub {p q : Poly σ} {u v : ℕ} (hp : weight p ≤ u) (hq : weight q ≤ v) :=
    (weight_sub_le p q).trans (Nat.add_le_add hp hq)
  have add {p q : Poly σ} {u v : ℕ} (hp : weight p ≤ u) (hq : weight q ≤ v) :=
    (weight_add_le p q).trans (Nat.add_le_add hp hq)
  exact sub (add (add (sub (sub (triple 0 1 2) (triple 0 2 1))
    (triple 1 0 2)) (triple 1 2 0)) (triple 2 0 1)) (triple 2 1 0)

variable [NeZero n]

private theorem entry_degree (a b : Fin 3) :
    ((cleared (@w n) v Z) a b).totalDegree ≤ 2*n + 1 := by
  rw [cleared,Matrix.of_apply]
  refine totalDegree_finsetSum_le fun i _ => ?_
  have d : (if a = b then Z i else 0).totalDegree ≤ 2 := by
    split
    · exact degree_Z _
    simp
  have t : (3 : Poly (Slot n)).totalDegree ≤ 0 := by
    rw [show (3 : Poly (Slot n)) = C (3 : ℤ) by norm_num,totalDegree_C]
  have u : (3 * v i a * v i b).totalDegree ≤ 2 :=
    (totalDegree_mul _ _).trans (Nat.add_le_add
      ((totalDegree_mul _ _).trans (Nat.add_le_add t (degree_v i a))) (degree_v i b))
  have p : (∏ j ∈ univ.erase i, Z j).totalDegree ≤ (n-1)*2 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ univ.erase i, 2 := sum_le_sum fun j _ => degree_Z j
      _ = _ := by simp [card_erase_of_mem]
  refine (totalDegree_mul _ _).trans ((Nat.add_le_add
    ((totalDegree_mul _ _).trans (Nat.add_le_add (degree_w i)
      ((totalDegree_sub _ _).trans (max_le d u)))) p).trans ?_)
  have : 0 < n := NeZero.pos n
  omega

theorem poly_degree_le : (poly n).totalDegree ≤ 6*n+3 :=
  (det_degree _ _ entry_degree).trans (by omega)

theorem poly_degree (hn : 2 ≤ n) : (poly n).totalDegree ≤ 10*n := by
  exact poly_degree_le.trans (by omega)

private theorem entry_weight (a b : Fin 3) :
    weight (cleared (@w n) v Z a b) ≤ n * (6*n^2)^n := by
  rw [cleared,Matrix.of_apply]
  refine (weight_sum_le _ _).trans ?_
  rw [show n * (6*n^2)^n = ∑ _i : Fin n, (6*n^2)^n by simp]
  refine sum_le_sum fun i _ => ?_
  have d : weight (if a = b then Z i else 0) ≤ 3*n^2 := by
    split
    · exact weight_Z _
    simp
  have t : weight (3 : Poly (Slot n)) ≤ 3 := by
    rw [show (3 : Poly (Slot n)) = C (3 : ℤ) by norm_num,weight_C]
    norm_num
  have u : weight (3 * v i a * v i b) ≤ 3*n^2 := by
    rw [sq,← mul_assoc]
    exact (weight_mul_le _ _).trans (Nat.mul_le_mul
      ((weight_mul_le _ _).trans (Nat.mul_le_mul t (weight_v i a))) (weight_v i b))
  have p : weight (∏ j ∈ univ.erase i, Z j) ≤ (6*n^2)^(n-1) := by
    refine (weight_prod_le _ _).trans ?_
    calc
      _ ≤ ∏ _j ∈ univ.erase i, 6*n^2 :=
        prod_le_prod (fun _ _ => Nat.zero_le _) fun j _ =>
          (weight_Z j).trans (Nat.mul_le_mul_right _ (by decide))
      _ = _ := by simp [card_erase_of_mem]
  refine (weight_mul_le _ _).trans ((Nat.mul_le_mul
    ((weight_mul_le _ _).trans (Nat.mul_le_mul (weight_w i)
      ((weight_sub_le _ _).trans (Nat.add_le_add d u)))) p).trans ?_)
  rw [one_mul,← add_mul,show 3+3 = 6 by decide,← pow_succ',Nat.sub_add_cancel NeZero.one_le]

/-- Before rounding up to powers of two, the coefficient bound needs
only order `n log n` bits. -/
theorem poly_weight_le : weight (poly n) ≤ 6 * (n * (6*n^2)^n)^3 :=
  det_weight _ _ entry_weight

theorem poly_weight (hn : 2 ≤ n) : weight (poly n) ≤ 2^(64*n^3) := by
  have a : n ≤ 2^n := (Nat.lt_two_pow_self).le
  have b : 6*n^2 ≤ 2^(3+n*2) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left a _)
  have c : n * (6*n^2)^n ≤ 2^(n+(3+n*2)*n) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul a (Nat.pow_le_pow_left b _)
  refine poly_weight_le.trans ?_
  calc
    _ ≤ 2^3 * (2^(n+(3+n*2)*n))^3 :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left c _)
    _ = 2^(3+(n+(3+n*2)*n)*3) := by rw [← pow_mul,← pow_add]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      have h₂ : n ≤ n^2 := by nlinarith
      have h₃ : n^2 ≤ n^3 := Nat.pow_le_pow_right (by omega) (by decide)
      nlinarith

end
end Max.Hypotheses.PolyMax.Height.Hessian
