import Max.Hypotheses.PolyMax.Height.Quadratic.Dependence

/-! # Degree and bit costs for integer polynomial operations

The degree and the binary logarithm of the sum of absolute coefficients
are bounded together. The determinant estimate uses all six terms of a
three by three matrix. The row entries may share arbitrary variables.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightBasic

open MvPolynomial Height Finset

set_option autoImplicit false
noncomputable section

variable {ι : Type} {p q : Poly ι} {d b e c : ℕ}

structure Budget (p : Poly ι) (d b : ℕ) : Prop where
  degree : p.totalDegree ≤ d
  bits : weight p ≤ 2 ^ b

theorem Budget.weaken (hp : Budget p d b) (hd : d ≤ e) (hb : b ≤ c) :
    Budget p e c := ⟨hp.degree.trans hd, hp.bits.trans (Nat.pow_le_pow_right (by decide) hb)⟩

theorem constant {r : ℤ} (h : r.natAbs ≤ 2 ^ b) : Budget (C r : Poly ι) 0 b :=
  ⟨(totalDegree_C _).le, (weight_C r).le.trans h⟩

theorem variable_cost (i : ι) : Budget (X i) 1 0 :=
  ⟨(totalDegree_X i).le, by simp⟩

theorem unit_cost : Budget (1 : Poly ι) 0 0 := ⟨by simp, by simp⟩

theorem binary (a b : Fin 3) : Budget (if a = b then 1 else 0 : Poly ι) 0 0 := by
  split
  · exact unit_cost
  exact ⟨by simp, by simp⟩

theorem Budget.mul (hp : Budget p d b) (hq : Budget q e c) : Budget (p * q) (d + e) (b + c) :=
  ⟨(totalDegree_mul ..).trans (Nat.add_le_add hp.degree hq.degree),
    (weight_mul_le ..).trans (by rw [pow_add]; exact Nat.mul_le_mul hp.bits hq.bits)⟩

theorem Budget.pow (hp : Budget p d b) (a : ℕ) : Budget (p ^ a) (a * d) (b * a) := by
  refine ⟨(totalDegree_pow ..).trans (Nat.mul_le_mul_left _ hp.degree), ?_⟩
  rw [pow_mul]
  exact (weight_pow_le ..).trans (Nat.pow_le_pow_left hp.bits _)

theorem Budget.sub (hp : Budget p d b) (hq : Budget q e c) :
    Budget (p - q) (max d e) (max b c + 1) := by
  refine ⟨(totalDegree_sub ..).trans (max_le (hp.degree.trans (le_max_left ..))
    (hq.degree.trans (le_max_right ..))), (weight_sub_le ..).trans ?_⟩
  rw [pow_succ, mul_two]
  exact Nat.add_le_add (hp.bits.trans (Nat.pow_le_pow_right (by decide) (le_max_left ..)))
    (hq.bits.trans (Nat.pow_le_pow_right (by decide) (le_max_right ..)))

theorem sum {n k : ℕ} {f : Fin n → Poly ι} (le : n ≤ 2 ^ k)
    (h : ∀ i, Budget (f i) d b) : Budget (∑ i, f i) d (k + b) := by
  refine ⟨totalDegree_finsetSum_le fun i _ => (h i).degree, (weight_sum_le ..).trans ?_⟩
  have bd := sum_le_sum (s := univ) fun i _ => (h i).bits
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at bd
  rw [pow_add]
  exact bd.trans (Nat.mul_le_mul_right _ le)

theorem determinant {A : Matrix (Fin 3) (Fin 3) (Poly ι)}
    (h : ∀ i j, Budget (A i j) d b) : Budget A.det (3 * d) ((b + 3) * 3 ^ 2) := by
  refine ⟨?_, Quadratic.weight_det (b := b) (Fintype.card_fin _).le
    (fun i j => (h i j).bits.trans (Nat.pow_le_pow_right (by decide) (by omega)))⟩
  rw [Matrix.det_apply]
  refine totalDegree_finsetSum_le fun σ _ => ?_
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  simpa using sum_le_sum (s := univ) fun i _ => (h (σ i) i).degree

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightBasic
