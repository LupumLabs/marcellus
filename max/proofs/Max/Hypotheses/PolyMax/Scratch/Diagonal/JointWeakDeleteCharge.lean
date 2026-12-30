import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteWeight
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedRelief

/-! # The remaining price after local survival and sign selection

On the original strong rows charge only those senders (i) opposing
the determinant sign and (ii) not certified by either local test.
Every actual debit lies here, while the test involves no unknown first
stopping time. The largest-receiver requirement enters the recurrence.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCharge

open Electrostatics Level JointWeakDeleteCensus JointTailCensus
open JointMixedStar JointMixedRoot JointMixedStrong JointMixedReplacement
open JointMixedBalance
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {i j : Fin n} {x : Space}

def unresolved (p : Fin n → Space) (q : Fin n → ℝ) (j : Fin n) (x : Space) :=
  (unpaid p q j x).filter fun i => against p q i x

def residual (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (r : ℕ) :=
  ∑ x ∈ strong s τ r, ((unresolved p q j x).card : ℝ≥0∞) * JointMixedRoot.weight s τ x

def big (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (r l : ℕ) :=
  (strong s τ r).filter fun x => l < (unresolved p q j x).card

def mass (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (r l : ℕ) :=
  ∑ x ∈ big s τ j r l, JointMixedRoot.weight s τ x

theorem sender (mem : i ∈ unresolved p q j x) :
    i ≠ j ∧ against p q i x ∧ ¬JointWeakDeleteCertificate.Checked p q i j x := by
  obtain ⟨un,sgn⟩ := Finset.mem_filter.mp mem
  obtain ⟨idx,h⟩ := Finset.mem_filter.mp un
  exact ⟨(Finset.mem_erase.mp idx).1,sgn,h⟩

theorem price (active : ∃ i, q i ≠ 0) (j : Fin n) (x : Space) :
    debit p q j x ≤ (unresolved p q j x).card :=
  Finset.card_le_card fun _ h => by
    obtain ⟨mem,sgn⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨JointWeakDeleteCensus.subset active j x mem,sgn⟩

theorem bound (active : ∃ i, q i ≠ 0) (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (r : ℕ) :
    score s τ j r ≤ residual s τ j r :=
  Finset.sum_le_sum fun x _ => mul_le_mul_left (Nat.cast_le.mpr (price active j x)) _

theorem truncate (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (r l : ℕ) :
    residual s τ j r ≤ ↑l * m + ↑(n-1 : ℕ) * mass s τ j r l := by
  have eq : (∑ _x ∈ strong s τ r, (l:ℝ≥0∞)) ≤ ↑l * m := by
    have sz := (Finset.card_le_card (show strong s τ r ⊆ rows s from
      Finset.filter_subset ..)).trans_eq (JointTailCensus.count s)
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_right (Nat.cast_le.mpr sz) _
  apply le_trans _ (add_le_add eq le_rfl)
  rw [residual,mass,big,Finset.sum_filter,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  split_ifs with hit
  · have sub : unresolved p q j x ⊆ senders j :=
      (Finset.filter_subset ..).trans (Finset.filter_subset ..)
    apply le_add_left
    exact mul_le_mul_left (Nat.cast_le.mpr ((Finset.card_le_card sub).trans_eq
      (JointMixedStar.count j))) _
  rw [mul_zero,add_zero]
  have one := JointMixedRoot.one hp hq s τ (Finset.mem_filter.mp hx).1
  exact (mul_le_mul_right one _).trans ((mul_one _).trans_le (Nat.cast_le.mpr (le_of_not_gt hit)))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteCharge
