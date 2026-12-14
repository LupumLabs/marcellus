import Navier.ObservationCertificates.ResidualRecurrenceBlock
import Mathlib.Algebra.BigOperators.Fin

/-! The column companion recovers the original, possibly nonminimal scalar recurrence.
The dimension is positive and the convention indexes the first initial value by zero. -/

namespace Navier.ObservationCertificates.ResidualRecurrence

open Matrix
open scoped BigOperators

variable {q : ℕ} {F : Type*} [CommRing F]

def companion (c : Fin (q+1) → F) : Matrix (Fin (q+1)) (Fin (q+1)) F := fun i j =>
  Fin.lastCases (c i) (fun k : Fin q => if i = k.succ then 1 else 0) j

def window (u : ℕ → F) (n : ℕ) (i : Fin (q+1)) : F := u (n+i.val)

theorem window_advance (c : Fin (q+1) → F) (u : ℕ → F)
    (recurrence : ∀ n, u (n+(q+1)) = ∑ j, c j * u (n+j.val)) (n : ℕ) :
    window (q := q) u n ᵥ* companion c = window u (n+1) := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [vecMul, dotProduct, companion, Fin.lastCases_last, window, Fin.val_last]
    rw [show n+1+q = n+(q+1) by omega, recurrence]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · simp [vecMul, dotProduct, companion, window, mul_ite, Fin.succ, Nat.add_right_comm, Nat.add_assoc]

/-- The raw matrix readout is exactly the scalar input recurrence at its original index. -/
theorem companion_realizes (c : Fin (q+1) → F) (u : ℕ → F)
    (recurrence : ∀ n, u (n+(q+1)) = ∑ j, c j * u (n+j.val)) (j : ℕ) :
    (fun i : Fin (q+1) => u i.val) ⬝ᵥ ((companion c).mulVec^[j]) (Pi.single 0 1) = u j := by
  have shift (n k : ℕ) : window (q := q) u n ⬝ᵥ ((companion c).mulVec^[k]) (Pi.single 0 1) = u (n+k) := by
    induction k generalizing n with
    | zero => simp [window]
    | succ k ih =>
      rw [Function.iterate_succ_apply', dotProduct_mulVec, window_advance c u recurrence, ih]
      congr 1
      omega
  have initial : window (q := q) u 0 = (fun i : Fin (q+1) => u i.val) := by
    funext i
    simp [window]
  simpa only [initial, Nat.zero_add] using shift 0 j

end Navier.ObservationCertificates.ResidualRecurrence

/-- info: 'Navier.ObservationCertificates.ResidualRecurrence.companion_realizes'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.ObservationCertificates.ResidualRecurrence.companion_realizes
