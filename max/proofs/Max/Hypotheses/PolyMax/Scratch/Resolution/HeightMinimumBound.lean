import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMinimum

/-! # Compatibility of the minimum with the earlier integer search

The earlier chamber denominator itself dominates the new upper bound.
This comparison is needed to apply results quantified over the original
integer box to a least-bit-height candidate. Comparing two upper bounds
for those boxes alone would not suffice.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMinimumBound

open Height Challenge.Chamber HeightMinimum

set_option autoImplicit false

variable {n : ℕ}

theorem degree (hn : 0 < n) : 2 ^ (16*n+6) ≤ Size.D n := by
  have h : 2 ^ (16*n) ≤ 24^(4*n) := by
    rw [show 16*n = 4*(4*n) by ring, pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have low : (2:ℕ)^6 ≤ 2*(4*n*(10*n)) := by nlinarith
  rw [pow_add, mul_comm, Size.D, Dependence.Simplex.side]
  refine (Nat.mul_le_mul low h).trans ?_
  rw [mul_assoc, mul_assoc]
  exact Nat.le_add_right .. |>.trans ((Nat.le_add_right ..).trans
    ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))

theorem cost (hn : 0 < n) :
    2 ^ HeightExponent.power n ≤ Quadratic.cost (4*n) (Size.D n) (Size.B n) := by
  have le := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (@Nat.lt_two_pow_self n).le
  have exp : HeightExponent.power n ≤ (16*n+6) * (4*n) * 2 := by
    unfold HeightExponent.power
    nlinarith [Nat.mul_le_mul_left n le]
  have side : Size.D n ≤ (4*n+1)*Size.D n + 1 :=
    (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_succ _)
  rw [Quadratic.cost, Quadratic.width]
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) exp).trans ?_
  rw [pow_mul, pow_mul]
  exact (Nat.pow_le_pow_left (Nat.pow_le_pow_left ((degree hn).trans side) _) _).trans
    (Nat.le_mul_of_pos_left _ (by omega))

theorem compatible (hn : 0 < n) :
    2 ^ (2 ^ HeightExponent.power n) ≤ budget n := by
  have d := (Nat.two_pow_pos _).trans_le (degree hn)
  have pre : 0 < 4*n*Size.D n*2^Size.B n := by positivity
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (cost hn)).trans
    ((Nat.le_mul_of_pos_left _ pre).trans (Nat.le_succ _))

variable [NeZero n] {q : Fin n → ℤ} {a : Fin n → Fin 3 → ℤ}

theorem bounds (c : Candidate q a (bits n)) :
    (∀ i, (q i).natAbs ≤ budget n) ∧ (∀ i j, (a i j).natAbs ≤ budget n) := by
  have cap := (bounded n).trans (Nat.pow_le_pow_right (by decide) (upper n))
  have le := (Nat.pow_le_pow_right (by decide : 0 < 2) cap).trans (compatible (NeZero.pos n))
  exact ⟨fun i => (c.charge i).trans le, fun i j => (c.coord i j).trans le⟩

end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightMinimumBound
