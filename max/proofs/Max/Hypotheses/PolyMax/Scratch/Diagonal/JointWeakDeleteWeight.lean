import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCensus

/-! # Charging only the uncertified senders of a given original start

All sums use the original angular weight, with the linear-depth
sample and the receiver fixed before the row. Remaining weight is
charged separately at each root, including when the same terminal
position is shared. The prices are upper bounds on actual losses.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteWeight

open Electrostatics Level JointWeakDeleteCensus JointTailCensus
open JointMixedStar JointMixedRoot
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space}

def kept (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) :=
  ∑ x ∈ rows s, ((survivors p q j x).card : ℝ≥0∞) * JointMixedRoot.weight s τ x

def rest (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) :=
  ∑ x ∈ rows s, ((unpaid p q j x).card : ℝ≥0∞) * JointMixedRoot.weight s τ x

def major (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (l : ℕ) :=
  ∑ x ∈ (rows s).filter (fun x => l ≤ (unpaid p q j x).card), JointMixedRoot.weight s τ x

theorem exact_price (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) :
    kept s τ j + rest s τ j = ↑(n-1 : ℕ) * ∑ x ∈ rows s, JointMixedRoot.weight s τ x := by
  rw [kept,rest,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← add_mul,← Nat.cast_add,JointWeakDeleteCensus.split]

theorem budget (active : ∃ i, q i ≠ 0) (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) :
    weighted s τ j ≤ rest s τ j :=
  Finset.sum_le_sum fun x _ => mul_le_mul_left
    (Nat.cast_le.mpr (Finset.card_le_card (JointWeakDeleteCensus.subset active j x))) _

theorem surviving (active : ∃ i, q i ≠ 0) (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) :
    kept s τ j + weighted s τ j ≤ ↑(n-1 : ℕ) * ∑ x ∈ rows s, JointMixedRoot.weight s τ x :=
  (add_le_add le_rfl (budget active s τ j)).trans_eq (exact_price s τ j)

theorem tail (active : ∃ i, q i ≠ 0) (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (l : ℕ) :
    heavy s τ j l ≤ major s τ j l := by
  apply Finset.sum_le_sum_of_subset
  intro x hx
  obtain ⟨mem,le⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨mem,le.trans (Finset.card_le_card
    (JointWeakDeleteCensus.subset active j x))⟩

theorem truncate (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (l : ℕ) :
    rest s τ j ≤ ↑l * m + ↑(n-1 : ℕ) * major s τ j (l+1) := by
  have eq : (l : ℝ≥0∞) * m = ∑ _x ∈ rows s, (l:ℝ≥0∞) := by
    rw [Finset.sum_const,nsmul_eq_mul,JointTailCensus.count,mul_comm]
  rw [rest,major,Finset.sum_filter,eq,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  split_ifs with hit
  · have cap := (JointWeakDeleteCensus.split p q j x).le
    apply le_add_left
    exact mul_le_mul_left (Nat.cast_le.mpr ((Nat.le_add_left ..).trans cap)) _
  rw [mul_zero,add_zero]
  apply (mul_le_mul_right (JointMixedRoot.one hp hq s τ hx) _).trans
  rw [mul_one]
  exact Nat.cast_le.mpr (by omega)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteWeight
