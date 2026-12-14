import Max.Arithmetic.DyadicJetLagrange

/-!
# The selected prefix spans every old column

On the same side, the two factorial intervals cover the two denominator
factorials. Across sides, use the last profitable rank for an ordinary
input and the first unprofitable rank for a half-integer input.
-/

namespace Max.Arithmetic.DyadicJetLagrange

open DyadicJetExchange DyadicJetIntegral DyadicJetScenarios DyadicJetSpectrum Finset

set_option autoImplicit false

private lemma selected {m r : ℕ} (n : ℕ) (V b c : ℤ) (tax : Bool) (t i : Fin m ⊕ Fin r) :
    0 ≤ padicValRat 2 (weightRatio n V b c tax (point c t) (oldWeight n V b tax t) i) := by
  unfold weightRatio
  by_cases eq : t = i
  · subst t
    rw [div_self (oldWeight_ne_zero n V b tax i), prod_eq_one, one_mul, padicValRat.one]
    intro j hj
    exact div_self (sub_ne_zero.mpr fun h => (mem_erase.mp hj).1 ((point_injective c m r h).symm))
  rw [prod_eq_zero (mem_erase.mpr ⟨eq, mem_univ _⟩) (by simp), mul_zero, padicValRat.zero]

private lemma split_interval {x m i : ℕ} (hx : m ≤ x) (hi : i < m) :
    fact i + fact (m-1-i) + padicValRat 2 ((x : ℚ) - i) ≤ fact x - fact (x-m) := by
  rw [← Nat.cast_sub (by omega : i ≤ x), padicValRat.of_nat]
  have first := fact_split (show i ≤ x by omega)
  have last := fact_split (show x-m ≤ x-i-1 by omega)
  rw [show x-i-1-(x-m) = m-1-i by omega] at last
  have join := fact_step (x-i-1)
  rw [show x-i-1+1 = x-i by omega] at join
  omega

private lemma int_sub (x j : ℕ) (c : ℤ) :
    padicValRat 2 ((x : ℚ) - (c + 1/2 + (j : ℚ))) = -1 := by
  rw [← padicValRat.neg, neg_sub, half_sub]

private lemma int_num {m x : ℕ} (r : ℕ) (c : ℤ) (hx : m ≤ x) :
    (∑ i : Fin m ⊕ Fin r, padicValRat 2 ((x : ℚ) - point c i)) =
      fact x - fact (x-m) - r := by
  simp only [Fintype.sum_sum_type, point, Sum.elim_inl, Sum.elim_inr, int_sub, tail_row hx,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma half_num {r j : ℕ} (m : ℕ) (c : ℤ) (hj : r ≤ j) :
    (∑ i : Fin m ⊕ Fin r, padicValRat 2 ((c : ℚ) + 1/2 + j - point c i)) =
      fact j - fact (j-r) - m := by
  simp only [Fintype.sum_sum_type, point, Sum.elim_inl, Sum.elim_inr, half_sub,
    add_sub_add_left_eq_sub, tail_row hj, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma int_ne {m x : ℕ} (r : ℕ) (c : ℤ) (hx : m ≤ x) (i : Fin m ⊕ Fin r) :
    (x : ℚ) ≠ point c i := by
  cases i with
  | inl t => exact (Nat.cast_lt.mpr (t.isLt.trans_le hx) : (t.val : ℚ) < x).ne'
  | inr j =>
    intro h
    have v := int_sub x j c
    rw [show (x : ℚ) = c + 1/2 + (j.val : ℚ) from h, sub_self, padicValRat.zero] at v
    contradiction

private lemma half_ne {r j : ℕ} (m : ℕ) (c : ℤ) (hj : r ≤ j) (i : Fin m ⊕ Fin r) :
    (c : ℚ) + 1/2 + j ≠ point c i := by
  cases i with
  | inl t =>
    intro h
    have v := half_sub t j c
    rw [show (c : ℚ) + 1/2 + j = t.val from h, sub_self, padicValRat.zero] at v
    contradiction
  | inr t => exact fun h => (Nat.cast_lt.mpr (t.isLt.trans_le hj) :
      (t.val : ℚ) < j).ne' (add_left_cancel h)

/-- Every ordinary old column has integral coordinates. -/
theorem ordinary_integral (n : ℕ) (V b c : ℤ) (tax : Bool) (x : ℕ) (i : Rows n V b) :
    0 ≤ padicValRat 2 (weightRatio n V b c tax x ((2 : ℚ) ^ (6 * (x : ℤ))) i) := by
  obtain ⟨bound, spec⟩ := active_spec n V b
  revert i
  unfold Rows
  generalize active n V b = r at *
  set m := n-r
  intro i
  by_cases inside : x < m
  · exact selected n V b c tax (.inl ⟨x,inside⟩) i
  have hx := le_of_not_gt inside
  rw [weightRatio_val _ _ _ _ _ _ _ _ (int_ne r c hx) (zpow_ne_zero _ (by norm_num)),
    int_num _ _ hx, padicValRat.zpow, two, mul_one]
  cases i with
  | inl t =>
    rw [show point c (Sum.inl t : Fin m ⊕ Fin r) = t.val from rfl, ordinary_den]
    simp only [oldWeight, Sum.elim_inl, padicValRat.zpow, two, mul_one]
    have := split_interval hx t.isLt
    omega
  | inr j =>
    rw [show point c (Sum.inr j : Fin m ⊕ Fin r) = (c : ℚ) + 1/2 + j.val from rfl, half_den,
      int_sub]
    simp only [oldWeight, Sum.elim_inr, padicValRat.zpow, two, mul_one]
    have := j.isLt
    have rank := (spec (r-1) (by omega)).mp (by omega)
    rw [scalar, show n-1-(r-1) = m by omega, ← fact_eq, ← fact_eq] at rank
    have := fact_split hx
    have := fact_split (show j.val ≤ r-1 by omega)
    split <;> omega

/-- Every old half-integer column has integral coordinates, including
the charged column when the selected half-integer prefix is empty. -/
theorem half_integral (n : ℕ) (V b c : ℤ) (tax : Bool) (j : ℕ) (i : Rows n V b) :
    0 ≤ padicValRat 2 (weightRatio n V b c tax ((c : ℚ) + 1/2 + j)
      ((2 : ℚ) ^ (-6 * (↑(n/2) : ℤ) - 4 + b + V + 6 * j +
        if tax = true ∧ j = 0 then 1 else 0)) i) := by
  obtain ⟨bound, spec⟩ := active_spec n V b
  revert i
  unfold Rows
  generalize active n V b = r at *
  set m := n-r
  intro i
  by_cases inside : j < r
  · exact selected n V b c tax (.inr ⟨j,inside⟩) i
  have hj := le_of_not_gt inside
  rw [weightRatio_val _ _ _ _ _ _ _ _ (half_ne m c hj) (zpow_ne_zero _ (by norm_num)),
    half_num _ _ hj, padicValRat.zpow, two, mul_one]
  cases i with
  | inl t =>
    rw [show point c (Sum.inl t : Fin m ⊕ Fin r) = t.val from rfl, ordinary_den, half_sub]
    simp only [oldWeight, Sum.elim_inl, padicValRat.zpow, two, mul_one]
    have := t.isLt
    have rank := (spec r (by omega)).not.mp (lt_irrefl _)
    rw [scalar, show n-1-r = m-1 by omega, ← fact_eq, ← fact_eq] at rank
    have := fact_split hj
    have := fact_split (show t.val ≤ m-1 by omega)
    split <;> omega
  | inr t =>
    rw [show point c (Sum.inr t : Fin m ⊕ Fin r) = (c : ℚ) + 1/2 + t.val from rfl, half_den,
      add_sub_add_left_eq_sub]
    simp only [oldWeight, Sum.elim_inr, padicValRat.zpow, two, mul_one]
    have := split_interval hj t.isLt
    split_ifs <;> omega

end Max.Arithmetic.DyadicJetLagrange
