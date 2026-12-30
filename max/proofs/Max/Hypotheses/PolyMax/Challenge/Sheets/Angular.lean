import Max.Hypotheses.PolyMax.Challenge.Sheets.Cancellation

/-! # Polynomial Maxwell as a lower bound on a signed sum -/

namespace Max.Hypotheses.PolyMax.Challenge.Sheets.Cancellation

open Filter Topology Set
open Electrostatics Realization ComplexDegree

set_option autoImplicit false
noncomputable section

open ComplexDegree.Angular

variable {n C d h : ℕ}

private theorem transfer (hn : 4 ≤ n) (bound : Integer n h (C*n^d)) :
    maxCount n ≤ 64000 * (C+4) * n^(max d 3 + 3) := by
  have pos : 0 < n := by omega
  exact Budget.transfer pos (Budget.regions_le pos) (bound.max_le hn)

theorem uniform (hn : 4 ≤ n) (le : maxCount n ≤ C*n^d) :
    Uniform n (27648*C*n^(d+3)) := by
  apply uniform_of_max hn
  have p := Budget.patterns_le (n := n) (by omega)
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right 2 p) le).trans_eq ?_
  rw [pow_add]
  ring

/-- The relation cutoff may grow arbitrarily fast. Only one path per
integer input has to work, but it must work at every physical center. -/
theorem polynomial_iff_integer (level : ℕ → ℕ) : PolynomialBound ↔
    ∃ C d : ℕ, ∀ n : ℕ, 4 ≤ n → Integer n (level n) (C*n^d) := by
  constructor
  · rintro ⟨C,d,h⟩
    exact ⟨27648*C,d+3,fun n hn =>
      (uniform hn ((bound_iff_maxCount _).mp h n (by omega))).integer (by omega) _⟩
  rintro ⟨C,d,h⟩
  exact Budget.of_large (64000*(C+4)) (max d 3 + 3) fun n hn => transfer hn (h _ hn)

/-- The criterion is unchanged if one insists on all spanning paths,
all off-site centers and all full general arrays with real strengths. -/
theorem polynomial_iff_uniform : PolynomialBound ↔
    ∃ C d : ℕ, ∀ n : ℕ, 4 ≤ n → Uniform n (C*n^d) := by
  constructor
  · rintro ⟨C,d,h⟩
    exact ⟨27648*C,d+3,fun n hn => uniform hn ((bound_iff_maxCount _).mp h n (by omega))⟩
  rintro ⟨C,d,h⟩
  exact (polynomial_iff_integer (fun _ => 1)).mpr
    ⟨C,d,fun n hn => (h n hn).integer (by omega) _⟩

end
end Max.Hypotheses.PolyMax.Challenge.Sheets.Cancellation
