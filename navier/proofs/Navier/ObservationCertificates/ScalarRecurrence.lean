import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Navier.ObservationCertificates.ScalarRecurrence

set_option autoImplicit false

variable {F : Type*} [Semiring F]

/-- One monic recurrence advances a window of its actual order from `start`. -/
def SatisfiesRecurrence {order : ℕ} (coeff : Fin order → F) (start : ℕ)
    (source : ℕ → F) : Prop :=
  ∀ n, start ≤ n → source (n + order) = ∑ j, coeff j * source (n + j.val)

theorem eq_of_common_recurrence {order start : ℕ} {coeff : Fin order → F}
    {source candidate : ℕ → F} (hs : SatisfiesRecurrence coeff start source)
    (hc : SatisfiesRecurrence coeff start candidate)
    (initial : ∀ j : Fin order, source (start + j.val) = candidate (start + j.val))
    {n : ℕ} (hn : start ≤ n) : source n = candidate n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases early : n < start + order
    · simpa only [Nat.add_sub_of_le hn] using initial ⟨n - start, by omega⟩
    · have base : start ≤ n - order := by omega
      rw [← Nat.sub_add_cancel (show order ≤ n by omega), hs _ base, hc _ base]
      apply Finset.sum_congr rfl
      intro j _
      rw [ih _ (by have := j.isLt; omega) (by omega)]

end Navier.ObservationCertificates.ScalarRecurrence
