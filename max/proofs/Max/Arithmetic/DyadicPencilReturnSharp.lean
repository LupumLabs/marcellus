import Max.Arithmetic.DyadicPencilReturnCost
import Max.Arithmetic.DyadicDeletionDifference
import Max.Arithmetic.DyadicDeletionThree

/-! Least common period of the labeled ranks. Beyond depth three it is
already forced by the quadratic rank alone. -/

namespace Max.Arithmetic.DyadicPencil.Evaluation.Deletion

set_option autoImplicit false

noncomputable section

variable {n t V : ℕ}

private theorem multiples {f : ℕ → ℕ} (hf : ∀ n, f (t + n) = t + f n) (k n : ℕ) :
    f (t * k + n) = t * k + f n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, Nat.add_comm (t * k), Nat.add_assoc, hf, ih, Nat.add_assoc]

private theorem minimal {f : ℕ → ℕ} {d : ℕ}
    (full : ∀ i, f i = i ↔ d ∣ i) (step : ∀ i, f (d + i) = d + f i) :
    (∀ i, f (t + i) = t + f i) ↔ d ∣ t := by
  constructor
  · intro h
    exact (full t).mp (by simpa only [(full 0).mpr (dvd_zero _), Nat.add_zero] using h 0)
  · rintro ⟨k, rfl⟩
    exact multiples step k

/-- A shift works for every quadratic rank exactly at multiples of the stated period. -/
theorem q_period_iff (hv : 4 ≤ V) :
    (∀ n, q (t + n) (2 ^ V) = t + q n (2 ^ V)) ↔ period V ∣ t := by
  exact minimal (d := period V) (f := fun i => q i (2 ^ V)) (fun _ => q_full_iff hv)
    (q_return (h := (2 : ℤ) ^ V) (by positivity) (period_returns (V := V) (by omega)))

/-- The quadratic and coupled ranks advance together. The depth-three boundary
is detected by the coupled rank, even though both axes have full rank. -/
theorem rank_period_iff (hv : 3 ≤ V) :
    (∀ n, q (t + n) (2 ^ V) = t + q n (2 ^ V) ∧
      length (delta (t + n) (2 ^ V)) (alpha (t + n) (2 ^ V) + beta (t + n) (2 ^ V)) =
        t + length (delta n (2 ^ V)) (alpha n (2 ^ V) + beta n (2 ^ V))) ↔ period V ∣ t := by
  constructor
  · intro ht
    rcases hv.eq_or_lt with rfl | hv
    · have h := (ht 2).2
      change length (delta (t + 2) 8) (alpha (t + 2) 8 + beta (t + 2) 8) =
        t + length (delta 2 8) (alpha 2 8 + beta 2 8) at h
      rw [three_coupled (by omega), three_coupled (by decide)] at h
      change 2 ∣ t
      omega
    exact (q_period_iff hv).mp fun i => (ht i).1
  · rintro ⟨k, rfl⟩ n
    have hr := period_returns hv
    have hh : (2 : ℤ) ^ V ≠ 0 := by positivity
    have hq := q_return hh hr
    have hc := coupled_length_return hh hr
    exact ⟨multiples (f := fun i => q i (2 ^ V)) hq k n,
      multiples (f := fun i => length (delta i (2 ^ V)) (alpha i (2 ^ V) + beta i (2 ^ V)))
        hc k n⟩

theorem cost_remainder (hv : 3 ≤ V) (n : ℕ) :
    simplified n (2 ^ V) = period V * (n / period V) + simplified (n % period V) (2 ^ V) ∧
    coupled n (2 ^ V) = period V * (n / period V) + coupled (n % period V) (2 ^ V) := by
  have hr := period_returns hv
  have hh : (2 : ℤ) ^ V ≠ 0 := by positivity
  have hs₀ := simplified_return hh hr
  have hc₀ := coupled_return hh hr
  have hs := multiples (f := fun i => simplified i (2 ^ V)) hs₀ (n / period V) (n % period V)
  have hc := multiples (f := fun i => coupled i (2 ^ V)) hc₀ (n / period V) (n % period V)
  rw [Nat.div_add_mod] at hs hc
  exact ⟨hs, hc⟩

open DyadicBlock DyadicExchange DyadicFrontier

/-- The remainder can be zero. Its costs are defined without a positive order hypothesis. -/
theorem deletion_remainder {U : ℤ} (hn : 1 ≤ n) (hv : 3 ≤ V) (hu : depth (U - 1) = V) :
    (∀ k, Bound n (unit 9 U) k ↔ ListBound n (2 ^ V) false k) ↔
      simplified (n % period V) (2 ^ V) = coupled (n % period V) (2 ^ V) := by
  rw [deletion hn hv hu, ← deletion_iff, (cost_remainder hv n).1, (cost_remainder hv n).2,
    Nat.add_left_cancel_iff]

end
end Max.Arithmetic.DyadicPencil.Evaluation.Deletion
