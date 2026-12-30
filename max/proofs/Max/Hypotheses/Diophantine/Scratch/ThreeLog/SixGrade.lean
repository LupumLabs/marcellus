import Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneSeries

/-! # Determinants with a finite list of coefficient columns

For an N by N matrix, approximation of every column modulo t^V by
combinations of B fixed columns gives the determinant a factor
t^((N − B)V). A rectangular truncation in d coordinates uses at most V^d
columns. This estimate does not require a formula for the full spectrum.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixGrade

open Max.Arithmetic.PerturbedInterpolationDeterminant

set_option autoImplicit false
noncomputable section

variable {R : Type*} [CommRing R] {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B]

theorem product (t : R) (a : I → R) (q : I → B → R)
    (h : ∀ i, t ∣ a i - ∑ b, q i b) :
    t ∣ (∏ i, a i) - ∑ u : I → B, ∏ i, q i (u i) := by
  rw [← Fintype.prod_sum q, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_prod, map_prod]
  exact Finset.prod_congr rfl fun i _ => Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (h i))

theorem low_rank [IsDomain R] (t : R) (V : ℕ) (A : Matrix I I R)
    (v : B → I → R) (w : I → B → R)
    (h : ∀ i j, t ^ V ∣ A i j - ∑ b, w j b * v b i) :
    t ^ ((Fintype.card I - Fintype.card B) * V) ∣ A.det := by
  choose e he using h
  have eq : A = Matrix.of fun i j =>
      (∑ b, t ^ (0 : ℕ) * w j b * v b i) + t ^ V * e i j := by
    ext i j
    simp only [Matrix.of_apply, pow_zero, one_mul, ← he]
    ring
  rw [eq]
  apply pow_dvd_det_of_graded_columns (algebraMap R (FractionRing R))
    (IsFractionRing.injective _ _) t (fun _ => 0) v id w (fun j i => e i j) V _
    (fun k => (k - Fintype.card B) * V)
  · intro ι _ pick hind
    have inj : Function.Injective pick := fun i j h => hind.injective (by rw [h])
    rw [Nat.sub_eq_zero_of_le (Fintype.card_le_of_injective pick inj), zero_mul]
    exact Nat.zero_le _
  intro k _
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.SixGrade
