import Navier.FreeSurfaceResponse.ResidualScaling

/-! Exact signed tensor contraction, including the triangular pair schedule
used by the bounded producer. A nonnegative final moment follows from the
whole polynomial square, rather than from signs of individual cross terms. -/

namespace Navier.FreeSurfaceResponse.ResidualTensor

open Navier.Semantics FreeSurfacePolynomialDenotation
open ResidualMoments ResidualScaling
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

noncomputable section

def denominator {n : ℕ} (i j : Fin 3) (a b : Fin n) : ℕ :=
  (i.val+j.val+1)*(a.val+b.val+1)

theorem denominator_positive {n : ℕ} (i j : Fin 3) (a b : Fin n) :
    0 < denominator i j a b := by
  dsimp only [denominator]
  positivity

theorem denominator_divides {n : ℕ} (size : n ≤ 12) (i j : Fin 3) (a b : Fin n) :
    denominator i j a b ∣ momentScale := by
  exact moment_denominator_divides ⟨i.val+j.val, by omega⟩ ⟨a.val+b.val, by omega⟩

def integerMoment {n : ℕ} (c : Fin 3 → Fin n → ℤ) : ℤ :=
  ∑ i, ∑ j, ∑ a, ∑ b,
    ((momentScale/denominator i j a b : ℕ) : ℤ)*c i a*c j b

theorem integerMoment_meaning {n : ℕ} (size : n ≤ 12) (c : Fin 3 → Fin n → ℤ) :
    (integerMoment c : ℚ)/(momentScale : ℚ) = tensorGram (fun i a => (c i a : ℚ)) := by
  simp only [integerMoment, tensorGram, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [Nat.cast_div_charZero (denominator_divides size i j a b)]
  simp only [denominator, Nat.cast_mul]
  norm_num [momentScale]
  ring

theorem integerMoment_nonnegative {n : ℕ} (size : n ≤ 12) (c : Fin 3 → Fin n → ℤ) :
    0 ≤ integerMoment c := by
  have nonnegative := gram_nonnegative (fun i => rational (spatial (fun a => (c i a : ℚ))))
  have same := spatial_path_integral (fun i a => (c i a : ℚ))
  rw [norm_square_integral] at same
  rw [same] at nonnegative
  have rationalNonnegative : (0 : ℚ) ≤ tensorGram (fun i a => (c i a : ℚ)) := by
    exact_mod_cast nonnegative
  rw [← integerMoment_meaning size c] at rationalNonnegative
  have positive : (0 : ℚ) < momentScale := by exact_mod_cast momentScale_positive
  have result := mul_nonneg rationalNonnegative positive.le
  rw [div_mul_cancel₀ _ positive.ne'] at result
  exact_mod_cast result

theorem tensorGram_divisor {n : ℕ} (c : Fin 3 → Fin n → ℚ) (d : ℚ) :
    tensorGram (fun i a => c i a/d) = tensorGram c/d^2 := by
  simp only [tensorGram, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [div_eq_mul_inv]
  ring

theorem integerMoment_scaled_meaning {n : ℕ} (size : n ≤ 12)
    (c : Fin 3 → Fin n → ℤ) (d : ℚ) :
    tensorGram (fun i a => (c i a : ℚ)/d) =
      (integerMoment c : ℚ)/((momentScale : ℚ)*d^2) := by
  rw [tensorGram_divisor, ← integerMoment_meaning size c]
  ring

/-- Symmetry permits one diagonal term and twice each strict upper pair.
No cross term is discarded or replaced by a diagonal square surrogate. -/
theorem sum_triangular {n : ℕ} (term : Fin n → Fin n → ℤ)
    (symmetric : ∀ i j, term i j = term j i) :
    (∑ i, ∑ j, term i j) =
      (∑ i, term i i)+2*(∑ i, ∑ j, if i < j then term i j else 0) := by
  classical
  have pointwise (i j : Fin n) : term i j =
      (if i = j then term i i else 0)+
      (if i < j then term i j else 0)+(if j < i then term i j else 0) := by
    split_ifs with eq lt gt
    all_goals try omega
    all_goals simp_all
  have split : (∑ i, ∑ j, term i j) = (∑ i, term i i)+
      (∑ i, ∑ j, if i < j then term i j else 0)+
      (∑ i, ∑ j, if j < i then term i j else 0) := by
    conv_lhs => arg 2; ext i; arg 2; ext j; rw [pointwise i j]
    simp only [Finset.sum_add_distrib]
    have diagonal (i : Fin n) : (∑ j : Fin n, if i = j then term i i else 0) = term i i := by
      simp
    simp_rw [diagonal]
  have lower : (∑ i, ∑ j, if j < i then term i j else 0) =
      ∑ i, ∑ j, if i < j then term i j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [symmetric j i]
  rw [split, lower]
  ring

end
end Navier.FreeSurfaceResponse.ResidualTensor
