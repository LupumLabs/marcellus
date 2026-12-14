import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! With `h` steps remaining and gain bound `M`, exact zero only needs the
integer slots between `-h*M` and `h*M` and the two open signed tails. The
payoff carried through a tail remains its actual integer value. -/

namespace Navier.ObservationCertificates.GuardedVariance.Horizon

/-- False and true denote the negative and positive tails. The finite index
represents its offset from `-h*M`. -/
abbrev Slot (h M : ℕ) := Bool ⊕ Fin (2 * (h * M) + 1)

def exactPayoff (h M : ℕ) (k : Fin (2 * (h * M) + 1)) : ℤ := k.val - (h * M : ℕ)

def Represents (h M : ℕ) : Slot h M → ℤ → Prop
  | .inl false, b => b < -(h * M : ℕ)
  | .inl true, b => (h * M : ℕ) < b
  | .inr k, b => b = exactPayoff h M k

theorem exact_bounds (h M : ℕ) (k : Fin (2 * (h * M) + 1)) :
    -(h * M : ℕ) ≤ exactPayoff h M k ∧ exactPayoff h M k ≤ (h * M : ℕ) := by
  have hk := k.isLt
  unfold exactPayoff
  omega

/-- The two tails are selected by strict inequalities, so both boundary scores
remain in the exact interval. -/
def classify (h M : ℕ) (b : ℤ) : Slot h M :=
  if low : b < -(h * M : ℕ) then .inl false
  else if high : (h * M : ℕ) < b then .inl true
  else .inr ⟨(b + (h * M : ℕ)).toNat, by omega⟩

theorem represents_classify (h M : ℕ) (b : ℤ) : Represents h M (classify h M b) b := by
  unfold classify
  split
  · assumption
  · split
    · assumption
    · change b = ↑(b + (h * M : ℕ)).toNat - (h * M : ℕ)
      omega

theorem represents_unique {h M : ℕ} {b : ℤ} {c e : Slot h M}
    (hc : Represents h M c b) (he : Represents h M e b) : c = e := by
  have nonneg : (0 : ℤ) ≤ ↑(h * M) := Int.natCast_nonneg _
  cases c with
  | inl sign =>
    cases e with
    | inl other => cases sign <;> cases other <;> simp_all [Represents] <;> omega
    | inr k =>
      obtain ⟨lo, hi⟩ := exact_bounds h M k
      cases sign <;> simp only [Represents] at hc he <;> omega
  | inr k =>
    cases e with
    | inl sign =>
      obtain ⟨lo, hi⟩ := exact_bounds h M k
      cases sign <;> simp only [Represents] at hc he <;> omega
    | inr j =>
      apply congrArg Sum.inr
      apply Fin.ext
      simp only [Represents, exactPayoff] at hc he
      omega

theorem exact_iff (h M : ℕ) (b : ℤ) :
    (∃ k, classify h M b = .inr k) ↔ |b| ≤ (h * M : ℕ) := by
  rw [abs_le]
  unfold classify
  split
  · simp
    omega
  · split
    · simp
      omega
    · simp
      omega

def zeroBit (h M : ℕ) : Slot h M → Bool
  | .inl _ => false
  | .inr k => decide (exactPayoff h M k = 0)

theorem zeroBit_correct {h M : ℕ} {b : ℤ} {c : Slot h M} (hc : Represents h M c b) :
    zeroBit h M c = decide (b = 0) := by
  cases c with
  | inl sign =>
    have ne : b ≠ 0 := by cases sign <;> simp only [Represents] at hc <;> omega
    simp [zeroBit, ne]
  | inr k =>
    change b = exactPayoff h M k at hc
    rw [hc]
    rfl

/-- Tail steps preserve the sign. Exact slots add the actual gain before
classification at the next layer. -/
def advance (h M : ℕ) (d : ℤ) : Slot (h + 1) M → Slot h M
  | .inl sign => .inl sign
  | .inr k => classify h M (exactPayoff (h + 1) M k + d)

theorem represents_advance {h M : ℕ} {b d : ℤ} {c : Slot (h + 1) M}
    (hc : Represents (h + 1) M c b) (bound : |d| ≤ (M : ℤ)) :
    Represents h M (advance h M d c) (b + d) := by
  cases c with
  | inl sign =>
    have hd := abs_le.mp bound
    have split : ((h + 1) * M : ℕ) = h * M + M := by rw [Nat.add_mul, Nat.one_mul]
    cases sign <;> simp only [advance, Represents, split, Nat.cast_add] at hc ⊢ <;> omega
  | inr k =>
    change b = exactPayoff (h + 1) M k at hc
    subst b
    exact represents_classify _ _ _

theorem classify_add {h M : ℕ} (b d : ℤ) (bound : |d| ≤ (M : ℤ)) :
    classify h M (b + d) = advance h M d (classify (h + 1) M b) :=
  represents_unique (represents_classify _ _ _) (represents_advance (represents_classify _ _ _) bound)

/-- Any two scores in the same class take the same literal zero branch and
reach the same next class for the outcome's bounded gain. -/
theorem same_class_step {h M : ℕ} {b c d : ℤ}
    (same : classify (h + 1) M b = classify (h + 1) M c) (bound : |d| ≤ (M : ℤ)) :
    decide (b = 0) = decide (c = 0) ∧ classify h M (b + d) = classify h M (c + d) := by
  constructor
  · exact (zeroBit_correct (represents_classify _ _ b)).symm.trans
      ((congrArg (zeroBit (h + 1) M) same).trans (zeroBit_correct (represents_classify _ _ c)))
  · rw [classify_add b d bound, classify_add c d bound, same]

theorem card_slots (h M : ℕ) : Fintype.card (Slot h M) = 2 * (h * M) + 3 := by
  simp [Slot]
  omega

theorem card_state_slots (I : Type*) [Fintype I] (h M : ℕ) :
    Fintype.card (I × Slot h M) = Fintype.card I * (2 * (h * M) + 3) := by
  rw [Fintype.card_prod, card_slots]

/-- Reclassification preserves every raw moment in each destination class.
The power uses the original payoff plus the actual gain, even on either tail.
Orders zero, one and two give the unnormalized mass, first and second moment. -/
theorem destination_moment {A : Type*} [Fintype A] (h M k : ℕ) (weight : A → ℚ)
    (score gain : A → ℤ) (bound : ∀ a, |gain a| ≤ (M : ℤ)) (dest : Slot h M) :
    (∑ a, if advance h M (gain a) (classify (h + 1) M (score a)) = dest then
      weight a * ((score a + gain a : ℤ) : ℚ) ^ k else 0) =
    ∑ a, if classify h M (score a + gain a) = dest then weight a * ((score a + gain a : ℤ) : ℚ) ^ k else 0 := by
  exact Finset.sum_congr rfl fun a _ => by rw [classify_add _ _ (bound a)]

/-- A true positive tail can carry nonzero variance. At horizon zero the two
atoms of equal weight at 1 and 3 occupy the same tail and contribute moments
one, two and five. -/
theorem positive_tail_moments :
    let score := fun a : Bool => if a then (3 : ℤ) else 1
    let moment := fun k : ℕ => ∑ a : Bool, if classify 0 1 (score a) = Sum.inl true then
      (1 / 2 : ℚ) * (score a : ℚ) ^ k else 0
    moment 0 = 1 ∧ moment 1 = 2 ∧ moment 2 = 5 ∧ moment 2 - moment 1 ^ 2 = 1 := by
  decide +kernel

end Navier.ObservationCertificates.GuardedVariance.Horizon
