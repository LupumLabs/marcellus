import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedDiscount

/-! # All possible stops on the low-weight rows are already affordable

For any fixed positive r, keep only the roots with r times their
shortfall strictly below one. The discarded rows may each be lost
on every single transfer. No independence across senders is used.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedStrong

open Electrostatics Level Challenge RaySurface RayTrace RayIntegral RayAtlas RayAngle
open JointTailCensus JointTailNamed JointMixedOwners JointMixedStar
open JointPolynomialCrowd JointMixedReached RayDirection RayReached
open JointMixedRoot JointMixedOverlap
open JointMixedAccount
open JointPolynomialPrice JointTailRoster JointWeakFloor JointTailSlice RayPartition
open JointMixedCost JointMixedDeficit
open MeasureTheory Set Filter
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {τ : ℝ}

def strong (s : Sample p q 0 z) (τ : ℝ) (r : ℕ) :=
  (rows s).filter (fun x => (r:ℝ≥0∞) * (1 - JointMixedRoot.weight s τ x) < 1)

def low (s : Sample p q 0 z) (τ : ℝ) (r : ℕ) := rows s \ strong s τ r

def effort (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (r : ℕ) :=
  ∑ x ∈ strong s τ r, (losses p q j x : ℝ≥0∞) * JointMixedRoot.weight s τ x

theorem discarded (s : Sample p q 0 z) (τ : ℝ) (r : ℕ) :
    ((low s τ r).card : ℝ≥0∞) ≤ r * deficit s τ := by
  rw [deficit,Finset.mul_sum]
  have sub : low s τ r ⊆ rows s := Finset.sdiff_subset
  apply le_trans _ (Finset.sum_le_sum_of_subset sub)
  have part (x) (hx : x ∈ low s τ r) :
      1 ≤ (r:ℝ≥0∞) * (1 - JointMixedRoot.weight s τ x) := by
    obtain ⟨mem,no⟩ := Finset.mem_sdiff.mp hx
    exact le_of_not_gt fun lt => no (Finset.mem_filter.mpr ⟨mem,lt⟩)
  simpa using Finset.sum_le_sum part

theorem all_stops (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (r : ℕ) :
    (∑ x ∈ low s τ r, (losses p q j x : ℝ≥0∞)) ≤ r * ((n:ℝ≥0∞) * deficit s τ) := by
  have each (x) (_ : x ∈ low s τ r) : (losses p q j x : ℝ≥0∞) ≤ n :=
    Nat.cast_le.mpr ((size p q j x).trans (Nat.sub_le ..))
  apply (Finset.sum_le_sum each).trans
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm,mul_left_comm (r:ℝ≥0∞)]
  exact mul_le_mul_right (discarded s τ r) _

theorem split (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0) (s : Sample p q 0 z)
    (τ : ℝ) (j : Fin n) (r : ℕ) :
    JointMixedRoot.weighted s τ j ≤ effort s τ j r + r * ((n:ℝ≥0∞) * deficit s τ) := by
  have sub : strong s τ r ⊆ rows s := Finset.filter_subset ..
  unfold JointMixedRoot.weighted
  rw [← Finset.sum_sdiff sub,add_comm]
  apply add_le_add le_rfl
  apply le_trans _ (all_stops s τ j r)
  exact Finset.sum_le_sum fun _ hx => (mul_le_mul_right
    (JointMixedRoot.one hp hq s τ (Finset.mem_sdiff.mp hx).1) _).trans_eq (mul_one _)

theorem priced :
    ∃ C : ℕ, ∀ {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {z : Fin m → Space} {τ : ℝ}, 128 ≤ n → Function.Injective p → (∀ i, q i ≠ 0) →
      Floor p q τ → ∀ (s : Sample p q 0 z) (j : Fin n) (r : ℕ),
        (∑ x ∈ low s τ r, losses p q j x) ≤ r * (64*m+C*n^56) := by
  obtain ⟨C,bd⟩ := JointMixedDiscount.uniform
  refine ⟨C,?_⟩
  intro n m _ p q z τ hn hp hq h s j r
  have le := (all_stops s τ j r).trans (mul_le_mul_right (bd hn hp hq h s) _)
  exact_mod_cast le

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedStrong
