import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!. The binomial corner determinants. Reversing the columns gives
a determinant of polynomial evaluations after a single row scaling.
The triangular reference fixes its constant factor. -/

namespace Max.Arithmetic.DyadicJetVandermonde

open Polynomial Matrix

set_option autoImplicit false

noncomputable section

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- The coefficients of (1-z)⁻ᵅ with a zero prefix of length j. -/
def entry (α : K) (x j : ℕ) : K :=
  if j ≤ x then (ascPochhammer K (x-j)).eval α / (x-j).factorial else 0

def corner (α : K) (x : Fin (n+1) → ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) K :=
  Matrix.of fun i j => entry α (x i) j.rev.val

def weight (β : K) (x : ℕ) : K := (ascPochhammer K x).eval β / x.factorial

private def column (β : K) (j : Fin (n+1)) : K[X] :=
  descPochhammer K j.rev.val * (ascPochhammer K j.val).comp (X + C β)

omit [CharZero K] in
private theorem column_degree (β : K) (j : Fin (n+1)) : (column β j).natDegree < n+1 := by
  apply lt_of_le_of_lt natDegree_mul_le
  rw [descPochhammer_natDegree, natDegree_comp, ascPochhammer_natDegree, natDegree_X_add_C,
    mul_one, Fin.val_rev]
  omega

omit [CharZero K] in
private theorem rise_add (β : K) (a b : ℕ) :
    (ascPochhammer K a).eval β * (ascPochhammer K b).eval (β + a) =
      (ascPochhammer K (a+b)).eval β := by
  rw [← ascPochhammer_mul, eval_mul, eval_comp, eval_add, eval_X, eval_natCast]

private theorem row_identity (β : K) (x : ℕ) (j : Fin (n+1)) :
    (ascPochhammer K n).eval β * entry (β+n) x j.rev.val =
      weight β x * (column β j).eval (x : K) := by
  rw [entry, weight, column, eval_mul, descPochhammer_eval_eq_descFactorial, eval_comp,
    eval_add, eval_X, eval_C, add_comm (x : K)]
  split
  next hj =>
    have hidx : n + (x - j.rev.val) = x + j.val := by rw [Fin.val_rev] at *; omega
    have hf : ((x - j.rev.val).factorial : K) * x.descFactorial j.rev.val = x.factorial := by
      exact_mod_cast Nat.factorial_mul_descFactorial hj
    have h0 : (x.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h1 : ((x - j.rev.val).factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [← mul_div_assoc, rise_add, hidx, ← rise_add]
    field_simp
    linear_combination -((ascPochhammer K x).eval β *
      (ascPochhammer K j.val).eval (β + x)) * hf
  next hj =>
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hj)]
    simp

omit [CharZero K] in
private theorem evaluation (v : Fin (n+1) → K) (β : K) :
    (Matrix.of fun i j : Fin (n+1) => (column β j).eval (v i)) =
      vandermonde v * Matrix.of fun i j : Fin (n+1) => (column β j).coeff i.val := by
  ext i j
  rw [Matrix.mul_apply, Matrix.of_apply, eval, eval₂_eq_sum]
  have hs := supp_subset_range (column_degree β j)
  rw [sum_eq_of_subset _ (fun k => zero_mul ((v i) ^ k)) hs, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [vandermonde_apply, Matrix.of_apply, RingHom.id_apply, mul_comm]

/-- Vandermonde product times the unnormalized row weights. -/
def value (β : K) (x : Fin (n+1) → ℕ) : K :=
  (∏ i, weight β (x i)) * ∏ i, ∏ j ∈ Finset.Ioi i, ((x j : K) - x i)

private theorem factor (β : K) (x : Fin (n+1) → ℕ) :
    (ascPochhammer K n).eval β ^ (n+1) * (corner (β+n) x).det =
      value β x * (Matrix.of fun i j : Fin (n+1) => (column β j).coeff i.val).det := by
  let v : Fin (n+1) → K := fun i => (x i : K)
  let P := Matrix.of fun i j : Fin (n+1) => (column β j).eval (v i)
  have e : (ascPochhammer K n).eval β • corner (β+n) x =
      Matrix.of fun i j => weight β (x i) * P i j := by
    ext i j
    exact row_identity β (x i) j
  have h := congrArg Matrix.det e
  rw [det_smul, Fintype.card_fin, det_mul_column (fun i => weight β (x i)) P] at h
  unfold P at h
  rw [evaluation, det_mul, det_vandermonde, ← mul_assoc] at h
  exact h

/-- The reference uses x = n,n-1,...,0. -/
def reference (n : ℕ) (i : Fin (n+1)) : ℕ := i.rev.val

omit [CharZero K] in
theorem reference_det (α : K) (n : ℕ) : (corner α (reference n)).det = 1 := by
  have h : (corner α (reference n)).BlockTriangular id := by
    intro i j hij
    change j < i at hij
    have hlt : ¬j.rev.val ≤ i.rev.val := by simp only [Fin.val_rev]; omega
    exact if_neg hlt
  rw [det_of_upperTriangular h]
  apply Finset.prod_eq_one
  intro i _
  change entry α i.rev.val i.rev.val = 1
  rw [entry, if_pos le_rfl, Nat.sub_self]
  simp

/-- The size is n+1. Row locations may be unordered, repeated or small
enough to encounter the zero prefix. No nonvanishing of the numerator
or of any selected minor is required. -/
theorem determinant (α : K) (x : Fin (n+1) → ℕ)
    (h : (ascPochhammer K n).eval (α-n) ≠ 0) :
    (corner α x).det = value (α-n) x / value (α-n) (reference n) := by
  have hx := factor (α-n) x
  have hr := factor (α-n) (reference n)
  rw [sub_add_cancel] at hx hr
  rw [reference_det, mul_one] at hr
  have hn := pow_ne_zero (n+1) h
  have hd : value (α-n) (reference n) ≠ 0 := by
    rw [hr] at hn
    exact left_ne_zero_of_mul hn
  rw [eq_div_iff hd]
  apply mul_left_cancel₀ hn
  rw [← mul_assoc, hx, hr]
  ring

private theorem half_ne (K : Type*) [Field K] [CharZero K] (k n m : ℕ) :
    (ascPochhammer K m).eval ((k : K) + 1/2 - n) ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    apply mul_ne_zero ih
    intro h
    have he : (2 : K) * (k + (m : K)) + 1 = 2 * n := by linear_combination 2*h
    have he' : 2 * (k + m) + 1 = 2 * n := by exact_mod_cast he
    omega

/-- The half-integral exponent in the reciprocal calculation has no
exceptional rows or order restrictions. -/
theorem half_determinant (K : Type*) [Field K] [CharZero K]
    (k : ℕ) (x : Fin (n+1) → ℕ) :
    (corner ((k : K) + 1/2) x).det =
      value ((k : K) + 1/2 - n) x / value ((k : K) + 1/2 - n) (reference n) :=
  determinant _ _ (half_ne K k n n)

/-- Shift the last row of a leading minor by h, with d slots available. -/
def shifted (n d h : ℕ) : Fin (n+1) → ℕ :=
  Fin.lastCases (d-h) (fun i => d + (i.rev.val+1))

private theorem shifted_zero (n d : ℕ) (i : Fin (n+1)) :
    shifted n d 0 i = reference n i + d := by
  cases i using Fin.lastCases with
  | last => simp [shifted, reference]
  | cast i => simp [shifted, reference, Fin.rev_castSucc, Nat.add_comm]

private theorem weight_ne (K : Type*) [Field K] [CharZero K] (k n x : ℕ) :
    weight ((k : K) + 1/2 - n) x ≠ 0 :=
  div_ne_zero (half_ne K k n x) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- The Vandermonde factors cancel completely at the leading corner. -/
theorem leading (K : Type*) [Field K] [CharZero K] (k n d : ℕ) :
    let β := (k : K) + 1/2 - n
    (corner ((k : K) + 1/2) (shifted n d 0)).det =
      (∏ i, weight β (reference n i + d)) / ∏ i, weight β (reference n i) := by
  rw [half_determinant, value, value]
  simp only [shifted_zero, Nat.cast_add, add_sub_add_right_eq_sub]
  apply mul_div_mul_right
  rw [← det_vandermonde (fun i => (reference n i : K)), det_vandermonde_ne_zero_iff]
  intro i j hij
  exact Fin.rev_inj.mp (Fin.ext (Nat.cast_injective hij))

theorem leading_ne_zero (K : Type*) [Field K] [CharZero K] (k n d : ℕ) :
    (corner ((k : K) + 1/2) (shifted n d 0)).det ≠ 0 := by
  rw [leading]
  exact div_ne_zero (Finset.prod_ne_zero_iff.mpr (fun _ _ => weight_ne _ _ _ _))
    (Finset.prod_ne_zero_iff.mpr (fun _ _ => weight_ne _ _ _ _))

omit [CharZero K] in
private theorem end_factors (K : Type*) [Field K] (n h : ℕ) :
    (∏ i : Fin n, -((h + 1 + i.rev.val : ℕ) : K)) =
      (-1 : K) ^ n * (n.factorial : K) * (↑((h+n).choose h) : K) := by
  rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  rw [show (∏ i : Fin n, ((h + 1 + i.rev.val : ℕ) : K)) =
      ∏ i : Fin n, ((h + 1 + i.val : ℕ) : K) from
    Equiv.prod_comp Fin.revPerm (fun i : Fin n => ((h + 1 + i.val : ℕ) : K))]
  rw [Fin.prod_univ_eq_prod_range (fun i => ((h + 1 + i : ℕ) : K)), ← Nat.cast_prod,
    ← Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.choose_symm_add, Nat.cast_mul, mul_assoc]

omit [CharZero K] in
private theorem vander_shift (K : Type*) [Field K] (n d h : ℕ) (hh : h ≤ d) :
    (vandermonde fun i => (shifted n d h i : K)).det =
      (vandermonde fun i => (shifted n d 0 i : K)).det * ((h+n).choose h : K) := by
  let V (a : ℕ) (i : Fin (n+1)) := ∏ j ∈ Finset.Ioi i,
    ((shifted n d a j : K) - shifted n d a i)
  let A (i : Fin n) := ∏ j ∈ (Finset.Ioi i.castSucc).erase (Fin.last n),
    ((shifted n d 0 j : K) - shifted n d 0 i.castSucc)
  have e (a : ℕ) (ha : a ≤ d) (i : Fin n) :
      V a i.castSucc = A i * -((a + 1 + i.rev.val : ℕ) : K) := by
    unfold V
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_Ioi.mpr (Fin.castSucc_lt_last i))]
    congr 1
    · apply Finset.prod_congr rfl
      intro j hj
      cases j using Fin.lastCases with
      | last => simp at hj
      | cast j => simp [shifted]
    · simp only [shifted, Fin.lastCases_last, Fin.lastCases_castSucc, Nat.cast_sub ha,
        Nat.cast_add, Nat.cast_one]
      ring
  have last (a : ℕ) : V a (Fin.last n) = 1 := by
    have he : Finset.Ioi (Fin.last n) = ∅ := by
      ext i
      simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false]
      exact not_lt.mpr (Fin.le_last _)
    simp [V, he]
  rw [det_vandermonde, det_vandermonde]
  change (∏ i, V h i) = (∏ i, V 0 i) * _
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc (V 0)]
  simp only [last, mul_one, e h hh, e 0 (Nat.zero_le _),
    Finset.prod_mul_distrib, end_factors, Nat.choose_zero_right, Nat.cast_one]
  ring

omit [CharZero K] in
private theorem value_shift (β : K) (n d h : ℕ) (hh : h ≤ d) :
    value β (shifted n d h) * weight β d =
      value β (shifted n d 0) * weight β (d-h) * ((h+n).choose h : K) := by
  unfold value
  rw [← det_vandermonde (fun i => (shifted n d h i : K)),
    ← det_vandermonde (fun i => (shifted n d 0 i : K)), vander_shift K n d h hh,
    Fin.prod_univ_castSucc, Fin.prod_univ_castSucc (fun i => weight β (shifted n d 0 i))]
  simp only [shifted, Fin.lastCases_castSucc, Fin.lastCases_last, Nat.sub_zero]
  ring

/-- Ratio for the last-row displacement used in the lower triangular
factor. The numerator contains only integers. The denominator is a product
of h odd halves, even when the shifted row has zero entries. -/
theorem shift_ratio (K : Type*) [Field K] [CharZero K] (k n d h : ℕ) (hh : h ≤ d) :
    (corner ((k : K) + 1/2) (shifted n d h)).det /
      (corner ((k : K) + 1/2) (shifted n d 0)).det =
        ((d.descFactorial h : K) * ((h+n).choose h : K)) /
          (ascPochhammer K h).eval ((k : K) + 1/2 - n + (d-h : ℕ)) := by
  let β := (k : K) + 1/2 - n
  let j := ((h+n).choose h : K)
  have hr : (corner ((k : K) + 1/2) (shifted n d h)).det * weight β d =
      (corner ((k : K) + 1/2) (shifted n d 0)).det * weight β (d-h) * j := by
    rw [half_determinant, half_determinant, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_mul_eq_mul_div, value_shift _ _ _ _ hh]
  have eq : (corner ((k : K) + 1/2) (shifted n d h)).det /
      (corner ((k : K) + 1/2) (shifted n d 0)).det =
      weight β (d-h) * j / weight β d := by
    rw [div_eq_div_iff (leading_ne_zero _ _ _ _) (weight_ne _ _ _ _), hr]
    ring
  have hd : (ascPochhammer K h).eval (β + (d-h : ℕ)) ≠ 0 := by
    apply right_ne_zero_of_mul (a := (ascPochhammer K (d-h)).eval β)
    rw [rise_add, Nat.sub_add_cancel hh]
    exact half_ne _ _ _ _
  have hw : weight β (d-h) * (ascPochhammer K h).eval (β + (d-h : ℕ)) =
      weight β d * d.descFactorial h := by
    rw [weight, weight, div_mul_eq_mul_div, rise_add, Nat.sub_add_cancel hh,
      div_mul_eq_mul_div, div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    rw [mul_assoc, mul_comm (d.descFactorial h : K), ← Nat.cast_mul,
      Nat.factorial_mul_descFactorial hh]
  rw [eq, div_eq_div_iff (weight_ne _ _ _ _) hd, mul_right_comm, hw]
  ring

end
end Max.Arithmetic.DyadicJetVandermonde
