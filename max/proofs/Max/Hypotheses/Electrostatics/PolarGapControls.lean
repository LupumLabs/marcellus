import Max.Hypotheses.Electrostatics.PolarInertia
import Max.Hypotheses.Electrostatics.PolarProjection

/-! # Sharpness and negative controls for polar gaps -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap

set_option autoImplicit false
noncomputable section

open Polynomial Latitude.Circle.Legendre

private def quadratic : ℝ[X] := X^2 - C (1/3)

private theorem quadratic_eigen : Eigen 2 quadratic := by
  have h : (3:ℝ[X]) * C (1/3) = 1 := by
    rw [← map_ofNat C 3, ← map_mul]; norm_num
  norm_num [Eigen, flux, quadratic, derivative_mul, derivative_pow]
  rw [map_ofNat]
  linear_combination -2*h

private theorem cubic_eigen : Eigen 3 (5*X^3 - 3*X) := by
  norm_num [Eigen, flux, derivative_mul, derivative_pow]
  simp only [map_ofNat]
  ring

private theorem quadratic_roots :
    quadratic.roots.toFinset = {-Real.sqrt (1/3), Real.sqrt (1/3)} := by
  have ne : quadratic ≠ 0 := (monic_X_pow_sub_C _ (by decide : 2 ≠ 0)).ne_zero
  ext x
  rw [Multiset.mem_toFinset, mem_roots ne, Finset.mem_insert, Finset.mem_singleton]
  change eval x quadratic = 0 ↔ _
  rw [quadratic, eval_sub, eval_X_pow, eval_C, sub_eq_zero]
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/3)
  exact (show x^2 = 1/3 ↔ x^2 = Real.sqrt (1/3)^2 by rw [h]).trans
    (sq_eq_sq_iff_eq_or_eq_neg.trans or_comm)

private def avg := Latitude.integralMoment (fun _ => 1) continuousOn_const

private theorem avg_pow (k : ℕ) :
    avg (X ^ k) = (1 ^ (k+1) - (-1) ^ (k+1)) / ((k : ℝ)+1) := by
  simp [avg, Latitude.integralMoment, integral_pow]

private theorem density_identity (g : ℝ[X]) (dg : g.natDegree ≤ 3) :
    (11*g.eval (-1) + 27*g.eval (-1/3) + 4*g.eval 0)/42 =
      (∫ t in (-1:ℝ)..1, (g*(1-C (10/7)*X)).eval t) / 2 := by
  have h (p : ℝ[X]) : (∫ t in (-1:ℝ)..1, p.eval t) = avg p := by
    simp [avg, Latitude.integralMoment]
  rw [h, g.as_sum_range_C_mul_X_pow' (show g.natDegree < 4 by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ← smul_eq_C_mul,
    mul_sub, mul_one, add_mul, smul_mul_assoc, mul_smul_comm, ← pow_succ, map_sub, map_add,
    map_smul, smul_eq_mul, avg_pow, eval_add, eval_smul, eval_X_pow]
  norm_num
  ring

/-- At `m = 1`, `D = 3`, one of the two Gaussian nodes lies above the
support. The exact density is negative at the upper endpoint. -/
theorem sharp_signed_density :
    let x : Fin 3 → ℝ := ![-1, -1/3, 0]
    let w : Fin 3 → ℝ := ![11/42, 27/42, 4/42]
    let W : ℝ[X] := 1 - C (10/7)*X
    (∀ i, x i ∈ Set.Icc (-1:ℝ) 0 ∧ 0 < w i) ∧ (∑ i, w i) = 1 ∧
    (∀ d : ℕ, 1 < d → d ≤ 3 → ∀ p : ℝ[X], Eigen d p → (∑ i, w i * p.eval (x i)) = 0) ∧
    W.natDegree ≤ 1 ∧ W.eval 1 < 0 ∧ 0 < W.eval (-1) ∧
    (∀ g : ℝ[X], g.natDegree ≤ 3 →
      (∑ i, w i * g.eval (x i)) = (∫ a in (-1:ℝ)..1, (g*W).eval a) / 2) ∧
    ∀ p : ℝ[X], p ≠ 0 → Eigen 2 p → (p.roots.toFinset.filter (0 < ·)).card = 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_three, Matrix.cons_val_two]
  · intro d lo hi p hp
    rcases show d = 2 ∨ d = 3 by omega with rfl | rfl
    · obtain ⟨c, rfl⟩ := proportional hp quadratic_eigen (by norm_num [quadratic])
      norm_num [Fin.sum_univ_three, Matrix.cons_val_two, quadratic]
      ring
    · obtain ⟨c, rfl⟩ := proportional hp cubic_eigen (by norm_num)
      norm_num [Fin.sum_univ_three, Matrix.cons_val_two]
      ring
  · exact (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans
      (by simp)))
  · norm_num
  · norm_num
  · intro g hg
    rw [← density_identity g hg]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  · intro p ne hp
    obtain ⟨c, rfl⟩ := proportional hp quadratic_eigen (by norm_num [quadratic])
    have hc : c ≠ 0 := by rintro rfl; simp at ne
    rw [roots_smul_nonzero _ hc, quadratic_roots]
    have pos : 0 < Real.sqrt (1/3) := by positivity
    rw [Finset.filter_insert, if_neg (neg_neg_of_pos pos).not_gt, Finset.filter_singleton,
      if_pos pos, Finset.card_singleton]

private theorem linear_eigen : Eigen 1 X := by
  norm_num [Eigen, flux, derivative_pow]
  rw [map_ofNat]

/-- A single negative height makes the normalized first Legendre moment
arbitrarily small. The order-one Gaussian node still lies strictly above it. -/
theorem small_error {ε : ℝ} (hε : 0 < ε) :
    ∃ b ∈ Set.Ioo (-1:ℝ) 0, (∀ p : ℝ[X], Eigen 1 p → p.eval 1 = 1 → |p.eval b| ∈ Set.Ioo 0 ε) ∧
      ∀ p : ℝ[X], p ≠ 0 → Eigen 1 p → (p.roots.toFinset.filter (b < ·)).card = 1 := by
  obtain ⟨t, ht, lt⟩ := exists_between (lt_min hε zero_lt_one)
  refine ⟨-t, ⟨neg_lt_neg (lt_min_iff.mp lt).2, neg_neg_of_pos ht⟩, ?_, ?_⟩
  · intro p hp norm
    obtain ⟨c, rfl⟩ := proportional hp linear_eigen (by simp)
    simp at norm
    simpa [norm, abs_of_pos ht] using And.intro ht (lt_min_iff.mp lt).1
  · intro p ne hp
    obtain ⟨c, rfl⟩ := proportional hp linear_eigen (by simp)
    have hc : c ≠ 0 := by rintro rfl; simp at ne
    rw [roots_smul_nonzero _ hc, roots_X]
    simp [Finset.filter_singleton, neg_neg_of_pos ht]

/-- On the two Gaussian nodes, each square test alone permits both nodes
above `b` at `m = 1`. Both diagonals have unit mass and no zero entries. -/
theorem independent_tests :
    let s := ((X:ℝ[X])^2 - C (1/3)).roots.toFinset
    let b : ℝ := -2/3
    let d : ℝ → ℝ := fun a => (1-3*a)/2
    s.card = 2 ∧ (s.filter (b < ·)).card = 2 ∧
      (∑ _a ∈ s, (1/2:ℝ)) = 1 ∧ OnSquares s (fun _ => 1/2) 1 ∧
      ¬ OnSquares s (fun a => (b-a)*(1/2)) 0 ∧
      (∑ a ∈ s, d a) = 1 ∧ (s.filter fun a => d a = 0).card = 0 ∧
      OnSquares s (fun a => (b-a)*d a) 0 ∧ ¬ OnSquares s d 1 := by
  intro s b d
  let r := Real.sqrt (1/3)
  have sq : r^2 = 1/3 := Real.sq_sqrt (by norm_num)
  have pos : 0 < r := by unfold r; positivity
  have ne : -r ≠ r := by linarith
  have nodes : s = {-r, r} := quadratic_roots
  have card : s.card = 2 := by rw [nodes]; simp [ne]
  have above : (s.filter (b < ·)).card = 2 := by
    rw [Finset.filter_true_of_mem, card]
    intro a ha
    rw [nodes, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> unfold b <;> nlinarith
  have zeros : (s.filter fun a => d a = 0).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a ha
    rw [nodes, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> unfold d <;> intro h <;> nlinarith
  have first : OnSquares s (fun _ => 1/2) 1 :=
    fun f _ => Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (sq_nonneg _)
  have second : OnSquares s (fun a => (b-a)*d a) 0 := by
    intro f hf
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hf), nodes,
      Finset.sum_pair ne, eval_C, eval_C]
    unfold b d
    linear_combination (1/3) * sq_nonneg (f.coeff 0) - (3*(f.coeff 0)^2) * sq
  refine ⟨card, above, ?_, first, ?_, ?_, zeros, second, ?_⟩
  · rw [nodes, Finset.sum_pair ne]
    norm_num
  · intro other
    have h := count_above (m := 1) first other (by omega) (by omega) (by omega) (by norm_num)
    omega
  · rw [nodes, Finset.sum_pair ne]
    unfold d
    ring
  · intro other
    have h := count_above (m := 1) other second (by omega) (by omega) (by omega) (by omega)
    omega

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.PolarGap
