import Max.Hypotheses.PolyMax.Diagonal.JointCoulomb
import Max.Hypotheses.PolyMax.Diagonal.JointBitBudget

/-! # An exponential sample forces doubly small relative fields

A quarter of the sample in reached angular mass survives the
relative threshold. This applies to all sufficiently large
physical samples at a given positive exponential rate.
-/
namespace Max.Hypotheses.PolyMax.Diagonal.JointBitDemand

open Electrostatics Level JointCoulomb JointBitBudget
open Filter
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {k : ℕ}

theorem all (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ m ≥ 2^(n/k),
      ∀ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin m → Space),
        Function.Injective p → (∀ i, q i ≠ 0) → ∀ s : Sample p q 0 z,
          (m : ℝ≥0∞) < 4 * rest s (depth n k) := by
  filter_upwards [room hk] with n enough inst m many _ _ _ inj active s
  exact demand inj active s (enough.trans_le many)

end
end Max.Hypotheses.PolyMax.Diagonal.JointBitDemand
