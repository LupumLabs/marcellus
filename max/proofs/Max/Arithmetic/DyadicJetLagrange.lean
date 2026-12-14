import Max.Arithmetic.DyadicJetLagrangeBase

/-!
# Valuations of the weighted Lagrange coordinates

The full numerator sum runs across the factorial interval a+1,...,a+m
and r mixed differences. The denominator splits on the two sides of
the deleted index. The omitted numerator factor is removed last.
-/

namespace Max.Arithmetic.DyadicJetLagrange

open DyadicJetExchange DyadicJetIntegral DyadicJetScenarios Finset

set_option autoImplicit false

noncomputable section

private lemma prod_val {ι : Type*} {f : ι → ℚ} (t : Finset ι)
    (hne : ∀ i ∈ t, f i ≠ 0) :
    padicValRat 2 (∏ i ∈ t, f i) = ∑ i ∈ t, padicValRat 2 (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [forall_mem_insert] at hne
    rw [prod_insert hi, sum_insert hi, padicValRat.mul hne.1
      (prod_ne_zero_iff.mpr hne.2), ih hne.2]

private lemma interval (a m : ℕ) :
    (∑ i : Fin m, (padicValNat 2 (a+1+i.val) : ℤ)) = fact (a+m) - fact a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, ← Nat.add_assoc a m 1, fact_step (a+m),
      show a+1+m = a+m+1 by omega]
    omega

theorem tail_row {m x : ℕ} (hx : m ≤ x) :
    (∑ i : Fin m, padicValRat 2 ((x : ℚ) - i.val)) = fact x - fact (x-m) := by
  have h := interval (x-m) m
  rw [Nat.sub_add_cancel hx] at h
  rw [← Equiv.sum_comp Fin.revPerm, ← h]
  refine sum_congr rfl fun i _ => ?_
  have eq : (x : ℚ) - (Fin.revPerm i).val = ((x-m+1+i.val : ℕ) : ℚ) := by
    rw [← Nat.cast_sub ((Fin.revPerm i).isLt.le.trans hx)]
    congr 1
    change x-i.rev.val = x-m+1+i.val
    rw [Fin.val_rev]
    omega
  rw [eq, padicValRat.of_nat]

/-- The zero diagonal contributes zero under Lean's valuation convention. -/
private lemma row (m x : ℕ) (hx : x < m) :
    (∑ i : Fin m, padicValRat 2 ((x : ℚ) - i.val)) = fact x + fact (m-1-x) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel]
    by_cases eq : x = m
    · subst x
      rw [tail_row (le_refl m)]
      simp [fact, DyadicJetSpectrum.bits]
    rw [ih (by omega), ← padicValRat.neg, neg_sub, ← Nat.cast_sub (by omega : x ≤ m),
      padicValRat.of_nat]
    have h := fact_step (m-1-x)
    rw [show m-1-x+1 = m-x by omega] at h
    omega

private lemma incoming_int (a x : ℕ) :
    padicValRat 2 (incoming a - x) = padicValNat 2 (a+1+x) := by
  rw [incoming, ← neg_add', padicValRat.neg, ← padicValRat.of_nat]
  push_cast
  rfl

variable {m r : ℕ}

private lemma numerator (a m r : ℕ) (c : ℤ) :
    (∑ i : Fin m ⊕ Fin r, padicValRat 2 (incoming a - point c i)) =
      fact (a+m) - fact a - r := by
  simp only [Fintype.sum_sum_type, point, Sum.elim_inl, Sum.elim_inr, incoming_int,
    incoming_half, interval, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem ordinary_den (x : Fin m) (r : ℕ) (c : ℤ) :
    (∑ i : Fin m ⊕ Fin r, padicValRat 2 ((x.val : ℚ) - point c i)) =
      fact x + fact (m-1-x.val) - r := by
  have rev (j : Fin r) : padicValRat 2 ((x.val : ℚ) - (c + 1/2 + (j.val : ℚ))) = -1 := by
    rw [← padicValRat.neg, neg_sub, half_sub]
  simp only [Fintype.sum_sum_type, point, Sum.elim_inl, Sum.elim_inr, rev, row m x x.isLt,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem half_den (j : Fin r) (m : ℕ) (c : ℤ) :
    (∑ i : Fin m ⊕ Fin r, padicValRat 2 ((c : ℚ) + 1/2 + j.val - point c i)) =
      fact j + fact (r-1-j.val) - m := by
  simp only [Fintype.sum_sum_type, point, Sum.elim_inl, Sum.elim_inr, half_sub,
    add_sub_add_left_eq_sub, row r j j.isLt, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

theorem weightRatio_val (n : ℕ) (V b c : ℤ) (tax : Bool) (q w : ℚ) (i : Fin m ⊕ Fin r)
    (hq : ∀ j : Fin m ⊕ Fin r, q ≠ point c j) (hw : w ≠ 0) :
    padicValRat 2 (weightRatio n V b c tax q w i) =
      padicValRat 2 w - padicValRat 2 (oldWeight n V b tax i) +
      ((∑ j : Fin m ⊕ Fin r, padicValRat 2 (q - point c j)) -
        (∑ j : Fin m ⊕ Fin r, padicValRat 2 (point c i - point c j)) -
        padicValRat 2 (q - point c i)) := by
  let f (j : Fin m ⊕ Fin r) := (q - point c j) / (point c i - point c j)
  have num (j : Fin m ⊕ Fin r) := sub_ne_zero.mpr (hq j)
  have den (j : Fin m ⊕ Fin r) (hj : j ∈ univ.erase i) : point c i - point c j ≠ 0 :=
    sub_ne_zero.mpr (fun h => (mem_erase.mp hj).1 ((point_injective c m r h).symm))
  have ne (j) (hj : j ∈ univ.erase i) : f j ≠ 0 := div_ne_zero (num j) (den j hj)
  have g := oldWeight_ne_zero n V b tax i
  rw [weightRatio, padicValRat.mul (div_ne_zero hw g) (prod_ne_zero_iff.mpr ne),
    padicValRat.div hw g, prod_val _ ne]
  have sum : (∑ j ∈ univ.erase i, padicValRat 2 (f j)) =
      ∑ j ∈ univ.erase i, (padicValRat 2 (q - point c j) -
        padicValRat 2 (point c i - point c j)) :=
    sum_congr rfl fun j hj => padicValRat.div (num j) (den j hj)
  rw [sum, ← sum_erase_add _ (fun j => padicValRat 2 (point c i - point c j)) (mem_univ i),
    sub_self, padicValRat.zero, sum_sub_distrib,
    ← sum_erase_add _ (fun j => padicValRat 2 (q - point c j)) (mem_univ i)]
  omega

/-- The weighted interpolation coordinates have exactly the factorial
changes, including the tax on deletion of the zeroth half-integer node. -/
theorem exchangeValues (n l : ℕ) (V b c : ℤ) (s : ℕ) (tax : Bool) (fee : ℕ → ℤ) :
    ExchangeValues s tax fee (matrix n l V b c s tax fee) := by
  intro a
  have val (i : Rows n V b) :
      padicValRat 2 (matrix n l V b c s tax fee i a) =
        s + 2 * V - 6 * (↑a.val + 1 : ℤ) + fee a - padicValRat 2 (oldWeight n V b tax i) +
        (fact (a.val+(n - active n V b)) - fact a - active n V b -
          (∑ j : Rows n V b, padicValRat 2 (point c i - point c j)) -
          padicValRat 2 (incoming a - point c i)) := by
    rw [matrix, Matrix.of_apply, weightRatio_val _ _ _ _ _ _ _ _ (incoming_ne c a)
      (newWeight_ne_zero V s fee a), newWeight, padicValRat.zpow, two, mul_one, numerator]
  constructor
  · intro x
    rw [val]
    simp only [point, Sum.elim_inl, oldWeight, padicValRat.zpow, two, mul_one,
      ordinaryChange, incoming_int]
    change _ + (_ - (∑ i : Rows n V b, padicValRat 2 ((x.val : ℚ) - point c i)) - _) = _
    rw [ordinary_den]
    omega
  intro j
  rw [val]
  simp only [point, Sum.elim_inr, oldWeight, padicValRat.zpow, two, mul_one,
    halfChange, incoming_half]
  change _ + (_ - (∑ i : Rows n V b, padicValRat 2 ((c : ℚ) + 1/2 + j.val - point c i)) - _) = _
  rw [half_den]
  have pos := j.isLt
  omega

end
end Max.Arithmetic.DyadicJetLagrange
