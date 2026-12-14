import Max.Arithmetic.DyadicDeletionJets

/-! The depth at zero perturbation. Order the Newton polynomials by branch,
using all n copies of each node before starting the next branch. -/

namespace Max.Arithmetic.DyadicPencil.Evaluation.Deletion

open Polynomial Submodule Matrix DyadicBlock DyadicExchange DyadicFrontier Finset

set_option autoImplicit false

noncomputable section

variable (n : ℕ)

private def prior (j : Fin 3) : ℤ[X] :=
  if j = 0 then 1 else if j = 1 then X ^ n else X ^ n * (X - 8) ^ n

private def newton (i : Index n) : ℤ[X] :=
  (X - C (node i.2)) ^ i.1.val * prior n i.2

private def table : Matrix (Index n) (Index n) ℤ :=
  Matrix.of fun i => jet n (newton n i)

private theorem triangular : (table n).BlockTriangular Prod.snd := by
  intro i j h
  change jet n (newton n i) (j.1, j.2) = 0
  apply (jet_iff n _ _).mpr
  apply dvd_mul_of_dvd_right
  change j.2 < i.2 at h
  rcases i with ⟨_, i⟩
  rcases j with ⟨_, j⟩
  change j < i at h
  fin_cases i <;> fin_cases j <;> simp (config := { decide := true }) [node, prior] at *

private theorem branch (j : Fin 3) :
    ((table n).toSquareBlock Prod.snd j).det =
      ∏ i : Fin n, (9 ^ j.val : ℤ) ^ i.val * i.val.factorial * (prior n j).eval (node j) := by
  let e : Fin n ≃ {i : Index n // i.2 = j} :=
    { toFun := fun i => ⟨(i, j), rfl⟩
      invFun := fun i => i.val.1
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨⟨i, l⟩, h⟩; change l = j at h; subst l; rfl }
  rw [← det_submatrix_equiv_self e, det_of_upperTriangular]
  · exact prod_congr rfl fun i _ => jet_diagonal n j _ _ i.isLt
  exact fun i l h => jet_lower n j _ _ l h

private theorem depth_product {ι : Type*} (s : Finset ι) (a : ι → ℤ) :
    depth (∏ i ∈ s, a i) = ∑ i ∈ s, depth (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [depth_zero_iff]
  | insert i s hi ih => rw [prod_insert hi, sum_insert hi, depth_mul, ih]

private theorem table_depth :
    depth (table n).det = ((10*n^2 + 3*factorialSum n : ℕ) : ℕ∞) := by
  have hp (j : Fin 3) (i : Fin n) : depth ((9 ^ j.val : ℤ) ^ i.val) = 0 :=
    (depth_zero_iff _).mpr ((show Odd (9 : ℤ) by decide).pow.pow)
  have hf (i : Fin n) : depth (i.val.factorial : ℤ) = (ν i.val.factorial : ℕ∞) := by
    rw [depth_eq, depth_nat (Nat.factorial_ne_zero _)]
  have hx (a : ℤ) (d : ℕ) (ha : depth a = d) :
      depth (a ^ n) = ((n*d : ℕ) : ℕ∞) := by
    rw [depth_eq, emultiplicity_pow Int.prime_two, ← depth_eq, ha, ENat.coe_mul]
  have h₁ : depth ((prior n 1).eval (node 1)) = ((n*3 : ℕ) : ℕ∞) := by
    norm_num [prior, node]
    exact hx 8 3 (by rw [depth_eq, emultiplicity_eq_coe]; decide)
  have h₂ : depth ((prior n 2).eval (node 2)) = ((n*4 + n*3 : ℕ) : ℕ∞) := by
    simp (config := { decide := true }) only [prior, if_false, eval_mul, eval_pow, eval_X,
      eval_sub, eval_ofNat]
    change depth ((80 : ℤ) ^ n * 72 ^ n) = _
    rw [depth_mul, hx 80 4 (by rw [depth_eq, emultiplicity_eq_coe]; decide),
      hx 72 3 (by rw [depth_eq, emultiplicity_eq_coe]; decide), ENat.coe_add]
  have h₀ : depth ((prior n 0).eval (node 0)) = 0 := by
    simp [prior, depth_zero_iff]
  rw [(triangular n).det_fintype, depth_product]
  rw [Fin.sum_univ_three]
  simp only [branch, depth_product, depth_mul, hp, zero_add, hf, sum_add_distrib,
    h₀, h₁, h₂, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold factorialSum
  rw [← Fin.sum_univ_eq_sum_range]
  push_cast
  ring

theorem translate_value :
    span ℤ (Set.range (column n 0 0)) ≤
      (span ℤ (Set.range (column n 0 0))).comap (translate n) := by
  rw [span_le, Set.range_subset_iff]
  intro i
  rw [SetLike.mem_coe, mem_comap, translate_column]
  exact subset_span (Set.mem_range_self _)

theorem jet_mem (P : ℤ[X]) :
    jet n P ∈ span ℤ (Set.range (column n 0 0)) := by
  let S := span ℤ (Set.range (column n 0 0))
  induction P using Polynomial.induction_on with
  | C a =>
    rw [show jet n (C a) = a • column n 0 0 0 by simp [jet]]
    exact S.smul_mem _ (subset_span (Set.mem_range_self _))
  | add A B ha hb => rw [jet_add]; exact S.add_mem ha hb
  | monomial k a ih =>
    rw [pow_succ', mul_left_comm, ← show X - C (0 : ℤ) = X by simp, jet_step, map_zero, sub_zero]
    exact S.sub_mem (translate_value n ih) (S.smul_mem _ ih)

/-- Multiplication by X moves to the next row up to a diagonal term.
After the last node the product vanishes in every jet. -/
private theorem next_mem (hn : 1 ≤ n) (i : Index n) :
    jet n ((X - C (node i.2)) * newton n i) ∈ span ℤ (Set.range (table n)) := by
  rw [newton, ← mul_assoc, ← pow_succ']
  by_cases h : i.1.val + 1 < n
  · exact subset_span ⟨(⟨_, h⟩, i.2), rfl⟩
  rw [show i.1.val + 1 = n by omega]
  have start (j : Fin 3) : jet n (prior n j) ∈ span ℤ (Set.range (table n)) :=
    subset_span ⟨(⟨0, hn⟩, j), by change jet n (newton n (⟨0, hn⟩, j)) = _; simp [newton]⟩
  rcases i with ⟨i, j⟩
  fin_cases j
  · simpa [prior, node] using start 1
  · simpa (config := { decide := true }) [prior, node, mul_comm] using start 2
  · change jet n ((X - C (node 2)) ^ n * prior n 2) ∈ _
    suffices jet n ((X - C (node 2)) ^ n * prior n 2) = 0 by
      rw [this]; exact zero_mem _
    funext ⟨l, j⟩
    change jet n _ (l, j) = 0
    apply (jet_iff n _ _).mpr
    fin_cases j
    · apply dvd_mul_of_dvd_right
      simp (config := { decide := true }) [prior, node]
    · apply dvd_mul_of_dvd_right
      simp (config := { decide := true }) [prior, node]
    exact dvd_mul_right _ _

private theorem same_span (hn : 1 ≤ n) :
    span ℤ (Set.range (column n 0 0)) = span ℤ (Set.range (table n)) := by
  let S := span ℤ (Set.range (table n))
  have hs : S ≤ S.comap (translate n) := by
    rw [span_le, Set.range_subset_iff]
    intro i
    have he := next_mem n hn i
    rw [jet_step] at he
    exact (sub_mem_iff_left _ (S.smul_mem _ (subset_span (Set.mem_range_self i)))).mp he
  apply le_antisymm <;> rw [span_le, Set.range_subset_iff]
  · intro x
    induction x with
    | zero =>
      exact subset_span ⟨(⟨0, hn⟩, 0), by
        change jet n (newton n (⟨0, hn⟩, 0)) = _
        simp [newton, prior, jet]⟩
    | succ x ih => rw [← translate_column]; exact hs ih
  exact fun _ => jet_mem n _

/-- Exact dyadic valuation of the index of the value span. -/
theorem value_index (hn : 1 ≤ n) (k : ℕ) :
    (2 : ℤ)^k ∣ (Nat.card (Space n ⧸ span ℤ (Set.range (column n 0 0))) : ℤ) ↔
      k ≤ 10*n^2 + 3*factorialSum n := by
  rw [same_span n hn, ← minors_iff]
  have hd : (2 : ℤ)^k ∣ (table n).det ↔ k ≤ 10*n^2 + 3*factorialSum n := by
    rw [pow_dvd_iff_le_emultiplicity, ← depth_eq, table_depth, ENat.coe_le_coe]
  rw [← hd]
  refine ⟨fun h => h id, fun h f => ?_⟩
  by_cases hi : Function.Injective f
  · let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
    change (2 : ℤ) ^ k ∣ ((table n).submatrix e id).det
    rw [det_permute]
    exact dvd_mul_of_dvd_right h _
  obtain ⟨i, j, he, ne⟩ := Function.not_injective_iff.mp hi
  rw [det_zero_of_row_eq ne (show table n (f i) = table n (f j) by rw [he])]
  exact dvd_zero _

/-- Exact threshold when the ordinate perturbation is identically one. -/
theorem value_threshold (hn : 1 ≤ n) (k : ℕ) :
    Bound n (unit 9 1) k ↔ k ≤ 10*n^2 + 3*factorialSum n := by
  have eq (x z : Index n → ℕ) :
      (Matrix.of fun i j : Index n =>
        (x j : ℤ) ^ i.1.val * (unit 9 1 (x j) (z j)) ^ i.2.val) =
      (Matrix.of fun j => column n 0 0 (x j))ᵀ := by
    ext i j
    simp [column, unit, weight, pow_right_comm (9 : ℤ) (x j)]
  have hv : Bound n (unit 9 1) k ↔
      ∀ x : Index n → ℕ, (2 : ℤ)^k ∣ (Matrix.of fun j => column n 0 0 (x j)).det := by
    simp only [Bound, eq, det_transpose, forall_const]
  rw [hv, minors_iff, value_index n hn]

end
end Max.Arithmetic.DyadicPencil.Evaluation.Deletion
