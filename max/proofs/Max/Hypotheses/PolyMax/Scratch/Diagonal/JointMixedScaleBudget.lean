import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedScalePrice

/-! # Several finer observations within the original polynomial allowance

The bearing test still uses D. In addition to the test at D, query
the same folds at 10 n^e + 86 bits for every e from zero to a. At
a = 18 the thresholds go from n^54 down to one. The total charge,
including the n-fold cost in K231, still has degree 56. Larger fixed
a are possible at polynomial expense.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedScaleBudget

open Electrostatics JointMixedNetwork JointMixedScales JointMixedStar
open JointWeakDeleteGeneric JointPolynomialPrice
open scoped Classical

set_option autoImplicit false
noncomputable section

def order (a : ℕ) := max 54 (3*a)

def probe (n a e : ℕ) := (10*n^e+86, n^(order a - 3*e))

def tests (n a : ℕ) := insert (linear n,n^51) ((Finset.range (a+1)).image (probe n a))

theorem base (n a : ℕ) : (linear n,n^51) ∈ tests n a := Finset.mem_insert_self ..

theorem includes (n : ℕ) {a e : ℕ} (le : e ≤ a) : probe n a e ∈ tests n a :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))

theorem exponent (a : ℕ) : order a + 2 = max 56 (3*a+2) := by unfold order; omega

theorem budget (n a : ℕ) [NeZero n] :
    cost (tests n a) ≤ (2^3 + (a+1)*97^3)*n^(order a) := by
  let f (z : ℕ × ℕ) := (z.1+1)^3*z.2
  let I := (Finset.range (a+1)).image (probe n a)
  have pos := Nat.pos_of_ne_zero (NeZero.ne n)
  have d := (JointPolynomialPrice.range n).1
  have coarse : f (linear n,n^51) ≤ 2^3 * n^(order a) := by
    calc
      _ ≤ (2*n)^3 * n^51 := by unfold f; dsimp; gcongr; omega
      _ = 2^3 * n^54 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_left ..))
  have each (z) (hz : z ∈ I) : f z ≤ 97^3 * n^(order a) := by
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hz
    have le : 3*e ≤ order a := by
      have := Finset.mem_range.mp he
      unfold order
      omega
    have hn : 1 ≤ n^e := Nat.one_le_pow _ _ pos
    calc
      _ ≤ (97*n^e)^3 * n^(order a-3*e) := by
        change (10*n^e+86+1)^3 * n^(order a-3*e) ≤ _
        gcongr
        omega
      _ = _ := by
        rw [mul_pow,← pow_mul,mul_comm e 3,mul_assoc,← pow_add,Nat.add_sub_of_le le]
  have size : I.card ≤ a+1 := Finset.card_image_le.trans (Finset.card_range _).le
  have total : ∑ z ∈ I, f z ≤ (a+1)*(97^3 * n^(order a)) := by
    refine (Finset.sum_le_sum each).trans ?_
    rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ size
  have insert : cost (tests n a) ≤ f (linear n,n^51) + ∑ z ∈ I, f z := by
    change (∑ z ∈ insert (linear n,n^51) I, f z) ≤ _
    by_cases h : (linear n,n^51) ∈ I
    · rw [Finset.insert_eq_of_mem h]
      exact Nat.le_add_left ..
    exact (Finset.sum_insert h).le
  exact insert.trans ((Nat.add_le_add coarse total).trans_eq (by ring))

theorem price (a : ℕ) :
    ∃ B : ℕ, ∀ {n : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {j : Fin n}
      {I : Finset (Fin n)}, Ready p q → Hub q j → I ⊆ senders j →
      ∀ (T : Finset Space) (k : ℕ), ∃ F, AtScales p q j T I k (tests n a) F ∧
        (pairs p q j T I).card ≤ F.card + (k*T.card + I.card * (B*n^(order a+1))) := by
  obtain ⟨K,h⟩ := JointMixedScalePrice.price
  refine ⟨K * (2^3+(a+1)*97^3),?_⟩
  intro n _ p q j I r big hi T k
  obtain ⟨F,ok,pay⟩ := h r big hi T k (tests n a)
  refine ⟨F,ok,pay.trans (Nat.add_le_add_left (Nat.add_le_add_left ?_ _) _)⟩
  exact (Nat.mul_le_mul_left _ (budget n a)).trans_eq (by ring)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedScaleBudget
