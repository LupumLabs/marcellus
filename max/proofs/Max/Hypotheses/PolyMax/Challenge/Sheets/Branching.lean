import Max.Hypotheses.PolyMax.Challenge.Sheets.Trees

/-! # General Polynomial Maxwell through adaptive spanning trees -/

namespace Max.Hypotheses.PolyMax.Challenge.Sheets.Trees

open Filter Topology Set
open Electrostatics Realization ComplexDegree

set_option autoImplicit false
noncomputable section

variable {n h C d : ℕ}

theorem transfer (hn : 4 ≤ n) (bound : Adaptive n h (C*n^d)) :
    maxCount n ≤ 64000 * (C+4) * n^(max d 3 + 6) := by
  have pos : 0 < n := by omega
  have cap : Angular.regions (n*n) ≤ 64000 * n^6 := by
    simpa [mul_pow,← pow_add] using Budget.regions_le (Nat.mul_pos pos pos)
  exact Budget.transfer pos cap (bound.max_le hn)

theorem uniform (hn : 4 ≤ n) (le : maxCount n ≤ C*n^d) :
    Uniform n (27648*C*n^(d+3)) := by
  apply uniform_of_max hn
  have p := Budget.patterns_le (n := n) (by omega)
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right 2 p) le).trans_eq ?_
  rw [pow_add]
  ring

/-- The distinct-sums cutoff is arbitrary. The tree can be chosen after
the center, with no bound on its degree or the number of candidates. -/
theorem polynomial_iff_adaptive (level : ℕ → ℕ) : PolynomialBound ↔
    ∃ C d : ℕ, ∀ n : ℕ, 4 ≤ n → Adaptive n (level n) (C*n^d) := by
  constructor
  · rintro ⟨C,d,h⟩
    exact ⟨27648*C,d+3,fun n hn =>
      (uniform hn ((bound_iff_maxCount _).mp h n (by omega))).adaptive (by omega) _⟩
  rintro ⟨C,d,h⟩
  exact Budget.of_large (64000*(C+4)) (max d 3 + 6) fun n hn => transfer hn (h _ hn)

/-- Equivalently require one budget for all trees on all full real
inputs, even with independent off-site centers on the edges. -/
theorem polynomial_iff_uniform : PolynomialBound ↔
    ∃ C d : ℕ, ∀ n : ℕ, 4 ≤ n → Uniform n (C*n^d) := by
  constructor
  · rintro ⟨C,d,h⟩
    exact ⟨27648*C,d+3,fun n hn => uniform hn ((bound_iff_maxCount _).mp h n (by omega))⟩
  rintro ⟨C,d,h⟩
  exact (polynomial_iff_adaptive (fun _ => 1)).mpr
    ⟨C,d,fun n hn => (h n hn).adaptive (by omega) _⟩

end
end Max.Hypotheses.PolyMax.Challenge.Sheets.Trees
