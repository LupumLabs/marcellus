import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointCoulomb
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBitBudget
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayTwistSample

/-! # An exponential sample forces doubly small relative fields

At each fixed positive exponent this applies to every sufficiently
large physical sample, without moving any starting root. In particular
one can choose a full maximizing sample with ordinary positive bias
contacts almost everywhere, while retaining the general position and
reversal conditions. The open analytic estimate concerns only the
multiplicity-weighted mass below that threshold.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBitDemand

open Electrostatics Level Challenge SignSpread JointCoulomb JointBitBudget RayTwistDense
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

def Large (n k : ℕ) [NeZero n] : Prop :=
  ∃ (a : Path.P n) (z : Fin (maxCount n) → Space), Ready a ∧ (∑ i, a.2 i) ≠ 0 ∧
    ∃ s : Sample a.1 a.2 0 z, (maxCount n : ℝ≥0∞) < 4 * rest s (depth n k)

theorem maximum (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], 2^(n/k) ≤ maxCount n → Large n k := by
  filter_upwards [all hk,eventually_ge_atTop 4] with n force hn inst big
  obtain ⟨a,z,ready,net,s⟩ := RayTwistSample.maximum hn
  exact ⟨a,z,ready,net,s,force _ big _ _ _ ready.data.inj ready.data.active s⟩

/-- Open upper bound at exponentially many cancellation bits.
It is enough to verify on a single maximizing witness for each size. -/
def Tail : Prop :=
  ∀ k > 0, ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
    ∃ (a : Path.P n) (z : Fin (maxCount n) → Space), Ready a ∧ (∑ i, a.2 i) ≠ 0 ∧
      ∃ s : Sample a.1 a.2 0 z, 4 * rest s (depth n k) ≤ maxCount n

theorem sufficient (h : Tail) : Rate.Subexp := by
  intro k hk
  filter_upwards [all hk,h k hk,eventually_gt_atTop 0] with n force result hn
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨a,z,ready,_,s,paid⟩ := result
  exact le_of_not_gt fun big =>
    (force _ big.le _ _ _ ready.data.inj ready.data.active s).not_ge paid

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointBitDemand
