import Max.Hypotheses.PolyMax.Bidegree.Truncated.Pascal
import Mathlib.Data.Nat.Choose.Sum

/-! # Counting the paths that use up the ratio degree

The spatial boundary allowance is needed only on branches that spend
the last ratio degree. Charge a single binomial coefficient for these
paths. This will permit a spatial slack linear in the number of sites.
-/

namespace Max.Hypotheses.PolyMax.Bidegree.Truncated.Sharp

open Finset

set_option autoImplicit false

/-- Budget with the current ratio degree b. -/
def binary (s r k b : ℕ) : ℕ :=
  r.choose k * partialSum (r-k) b + ((r+s).choose k - r.choose k) * r.choose b

/-- Once the binary recursion is complete, take the largest boundary
coefficient over all possible initial degrees up to h. -/
def upper (s r k h : ℕ) : ℕ :=
  r.choose k * partialSum (r-k) h + ((r+s).choose k - r.choose k) * r.choose (r/2)

theorem binary_le (s r k : ℕ) {b h : ℕ} (le : b ≤ h) :
    binary s r k b ≤ upper s r k h :=
  Nat.add_le_add
    (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (range_mono (Nat.succ_le_succ le))))
    (Nat.mul_le_mul_left _ (Nat.choose_le_middle _ _))

theorem terminal (s r k : ℕ) : binary s r k 0 = (r+s).choose k := by
  simp [binary, partialSum, Nat.add_sub_of_le (Nat.choose_le_choose k (Nat.le_add_right r s))]

theorem binary_zero (s r b : ℕ) :
    binary s r 0 (b+1) + binary s r 0 b = binary s (r+1) 0 (b+1) := by
  simpa only [binaryWith, binary, Nat.choose_zero_right, Nat.sub_self, zero_mul] using
    binaryWith_zero s r b

private theorem main_step (r k b : ℕ) :
    r.choose k * partialSum (r-k) (b+1) +
      r.choose (k+1) * partialSum (r-(k+1)) (b+1) +
      r.choose (k+1) * partialSum (r-(k+1)) b ≤
    (r+1).choose (k+1) * partialSum (r+1-(k+1)) (b+1) := by
  simpa only [binaryWith, Nat.add_zero, Nat.sub_self, zero_mul] using binaryWith_step 0 r k b

theorem binary_step (s r k b : ℕ) :
    binary s r k (b+1) + binary s r (k+1) (b+1) + binary s r (k+1) b ≤
      binary s (r+1) (k+1) (b+1) := by
  have split : (r+1+s).choose (k+1) - (r+1).choose (k+1) =
      ((r+s).choose k - r.choose k) + ((r+s).choose (k+1) - r.choose (k+1)) := by
    have le := Nat.choose_le_choose k (show r ≤ r+s by omega)
    have le' := Nat.choose_le_choose (k+1) (show r ≤ r+s by omega)
    rw [show r+1+s = r+s+1 by omega, Nat.choose_succ_succ' (r+s) k,
      Nat.choose_succ_succ' r k]
    omega
  unfold binary
  rw [split, Nat.choose_succ_succ' r b, add_mul, mul_add, mul_add]
  have h := main_step r k b
  omega

end Max.Hypotheses.PolyMax.Bidegree.Truncated.Sharp
