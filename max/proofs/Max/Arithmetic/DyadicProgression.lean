import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!. Finite lower certificates on a progression with constant target.
The polynomial variable counts steps from the first eligible order. -/

namespace Max.Arithmetic.DyadicProgression

open Finset Polynomial Matrix

set_option autoImplicit false

variable {R : Type*} [CommRing R]

/-- Newton differences need only additive closure. In particular, a subgroup
of rationals can express divisibility after a common denominator is cleared. -/
theorem of_prefix (S : AddSubgroup R) (P : R[X]) {d : ℕ} (hd : P.natDegree ≤ d)
    (check : ∀ j : Fin (d + 1), eval (j.val : R) P ∈ S) (t : ℕ) : eval (t : R) P ∈ S := by
  have e := shift_eq_sum_fwdDiff_iter (1 : R) P.eval t 0
  rw [zero_add, nsmul_eq_mul, mul_one] at e
  rw [e]
  apply S.sum_mem
  intro k _
  apply S.nsmul_mem
  by_cases hk : k ≤ d
  · rw [fwdDiff_iter_eq_sum_shift]
    apply S.sum_mem
    intro j hj
    apply S.zsmul_mem
    rw [zero_add, nsmul_eq_mul, mul_one]
    exact check ⟨j, (mem_range.mp hj).trans_le (Nat.succ_le_succ hk)⟩
  rw [fwdDiff_iter_eq_zero_of_degree_lt (hd.trans_lt (not_le.mp hk))]
  exact S.zero_mem

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- Before subtracting column costs the row budget is 5h². At most 2h
selected columns can have order zero, so the remaining h each cost at least h. -/
theorem degree (A : Matrix I J R[X]) (h : ℕ) (r : I → ℕ) (q : J → ℕ)
    (size : Fintype.card I = 3*h) (rows : ∑ i, r i ≤ 5*h^2)
    (cols : #{j | q j = 0} ≤ 2*h)
    (grade : ∀ i j, A i j ≠ 0 → (A i j).natDegree + h * q j ≤ r i)
    (f : I ↪ J) : (A.submatrix id f).det.natDegree ≤ 4*h^2 := by
  classical
  have cost : h ≤ ∑ i, q (f i) := by
    have free : #{i | q (f i) = 0} ≤ 2*h := by
      apply le_trans _ cols
      apply card_le_card_of_injOn f
      · exact fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
      exact f.injective.injOn
    have one : ∑ _i : I, 1 ≤ ∑ i, ((if q (f i) = 0 then 1 else 0) + q (f i)) := by
      apply sum_le_sum
      intro i _
      split <;> omega
    rw [sum_add_distrib, ← sum_filter] at one
    simp only [sum_const, smul_eq_mul, mul_one, card_univ, size] at one
    omega
  rw [det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply natDegree_mul_le.trans
  rw [natDegree_intCast, zero_add]
  by_cases z : ∃ i, A (σ i) (f i) = 0
  · obtain ⟨i, hi⟩ := z
    rw [prod_eq_zero (mem_univ i) (by exact hi), natDegree_zero]
    exact Nat.zero_le _
  apply (natDegree_prod_le _ _).trans
  have hs := sum_le_sum (s := univ) (fun i _ => grade (σ i) (f i) (not_exists.mp z i))
  rw [sum_add_distrib, ← Finset.mul_sum, Equiv.sum_comp σ r] at hs
  have hc := Nat.mul_le_mul_left h cost
  rw [← sq] at hc
  simp only [submatrix_apply, id_eq]
  omega

/-- All maximal minors at every step follow from 4h²+1 evaluations.
The coverage of different progressions remains a separate obligation. -/
theorem certify (A : Matrix I J R[X]) (h : ℕ) (r : I → ℕ) (q : J → ℕ)
    (size : Fintype.card I = 3*h) (rows : ∑ i, r i ≤ 5*h^2)
    (cols : #{j | q j = 0} ≤ 2*h)
    (grade : ∀ i j, A i j ≠ 0 → (A i j).natDegree + h * q j ≤ r i)
    (S : AddSubgroup R)
    (check : ∀ t : Fin (4*h^2 + 1), ∀ f : I ↪ J,
      ((A.map (eval t.val)).submatrix id f).det ∈ S)
    (t : ℕ) (f : I ↪ J) : ((A.map (eval t)).submatrix id f).det ∈ S := by
  have ev (x : R) : ((A.map (eval x)).submatrix id f).det =
      eval x (A.submatrix id f).det := (RingHom.map_det (evalRingHom x) _).symm
  rw [ev]
  apply of_prefix S _ (degree A h r q size rows cols grade f)
  exact fun j => ev j.val ▸ check j f

#print axioms certify

end Max.Arithmetic.DyadicProgression
