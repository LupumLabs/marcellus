import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionAway
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedStrong

/-! # Paying named transfer losses simultaneously in every row

Each named root can choose a different geometric test, provided
one test covers all the claimed senders on that row. The total
weighted charge of the selected incidences is at most k per root.
For an actual loss this leaves only the unselected senders on the
same original row, with their original weight.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionCharge

open Electrostatics Level JointTailCensus JointWeakFloor JointMixedOwners JointMixedStrong
open RayPruneProjectionAway
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m k : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {x : Space} {τ : ℝ} {j : Fin n}

def Paid (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (j : Fin n)
    (k : ℕ) (T : Finset (Fin n)) :=
  T = ∅ ∨ ∃ F : Screen p q x j, cheap F k ∧ ∀ i ∈ T, outside F i

theorem row (hn : 128 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (floor : Floor p q τ) (s : Sample p q 0 z) (hx : x ∈ rows s)
    {T : Finset (Fin n)} (paid : Paid p q x j k T) :
    (T.card : ℝ≥0∞) * JointMixedRoot.weight s τ x ≤ k := by
  rcases paid with rfl | ⟨F,fee,out⟩
  · simp
  rcases eq_or_lt_of_le (bot_le (a := JointMixedRoot.weight s τ x)) with zero | pos
  · rw [show JointMixedRoot.weight s τ x = 0 from zero.symm,mul_zero]
    exact bot_le
  have price := few hn hp hq floor s hx pos F fee out
  exact (mul_le_mul_right (JointMixedRoot.one hp hq s τ hx) _).trans
    ((mul_one _).trans_le (Nat.cast_le.mpr price))

def rest (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) (r : ℕ)
    (T : Space → Finset (Fin n)) :=
  ∑ x ∈ strong s τ r, ((send p q j x \ T x).card : ℝ≥0∞) * JointMixedRoot.weight s τ x

theorem split (hn : 128 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (floor : Floor p q τ) (s : Sample p q 0 z) (r : ℕ) (T : Space → Finset (Fin n))
    (paid : ∀ x ∈ strong s τ r, Paid p q x j k (T x)) :
    effort s τ j r ≤ ↑(m*k : ℕ) + rest s τ j r T := by
  have part (x) (hx : x ∈ strong s τ r) :
      (JointMixedRoot.losses p q j x : ℝ≥0∞) * JointMixedRoot.weight s τ x ≤
        k + ((send p q j x \ T x).card : ℝ≥0∞) * JointMixedRoot.weight s τ x := by
    have len : JointMixedRoot.losses p q j x ≤ (T x).card + (send p q j x \ T x).card := by
      rw [add_comm]
      exact Finset.card_le_card_sdiff_add_card
    have add := mul_le_mul_left (Nat.cast_le (α := ℝ≥0∞) |>.mpr len)
      (JointMixedRoot.weight s τ x)
    rw [Nat.cast_add,add_mul] at add
    exact add.trans (add_le_add (row hn hp hq floor s (Finset.mem_filter.mp hx).1 (paid x hx))
      le_rfl)
  have pay := Finset.sum_le_sum part
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at pay
  apply pay.trans
  apply add_le_add _ le_rfl
  have sub : (strong s τ r).card ≤ m :=
    (Finset.card_filter_le ..).trans_eq (JointTailCensus.count s)
  exact_mod_cast Nat.mul_le_mul_right k sub

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionCharge
