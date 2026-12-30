import Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneValuation
import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Envelope

/-! # Upper estimate on the compensated integer determinant

Use the full asymmetric side Q = q + L as a uniform bound. The numerator
and compensating denominator of each base together cost Q times its
logarithmic height. Both rows of the degree count are summed exactly.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneEnvelope

open OneZero OneGrid OneGrade
open OneClear (height height_pos limits integerEntry compensated)
open Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false
noncomputable section

variable {K L B q : ℕ} {b : Pair} {α β : ℚ}

def majorant (α β : ℚ) (B Q : ℕ) (r : Row K L) :=
  (2 * B * Q) ^ r.2.val * ((height α * height β) ^ Q) ^ r.1.val

theorem coord_bound (h : OneGrid.norm b ≤ B) (j : Box L q) :
    (coord b (index j)).natAbs ≤ 2 * B * (q + L) := by
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp h
  obtain ⟨g₁, g₂⟩ := limits j
  refine (Int.natAbs_sub_le _ _).trans ?_
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  exact (Nat.add_le_add (Nat.mul_le_mul h₂ g₁) (Nat.mul_le_mul h₁ g₂)).trans_eq
    (by ring)

theorem term (h : OneGrid.norm b ≤ B) (α β : ℚ) (r : Row K L) (j : Box L q) :
    (integerEntry b α β (q + L) r (index j)).natAbs ≤ majorant α β B (q + L) r := by
  obtain ⟨h₁, h₂⟩ := limits j
  rw [integerEntry, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_mul,
    majorant, mul_pow (height α)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (coord_bound h j) _)
    (Nat.pow_le_pow_left (Nat.mul_le_mul (OneClear.bounded α h₁) (OneClear.bounded β h₂)) _)

theorem multiplicative_sum (K L : ℕ) : (∑ r : Row K L, r.1.val) = K * triangle L := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, triangle]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => i)]

theorem integer (h : OneGrid.norm b ≤ B) (α β : ℚ) (e : Selection K L q) :
    (OneClear.matrix b α β e).det.natAbs ≤ (K * L) ^ (K * L) *
      ((2 * B * (q + L)) ^ (L * triangle K) *
      ((height α * height β) ^ (q + L)) ^ (K * triangle L)) := by
  have g := Envelope.permutation (OneClear.matrix b α β e) (majorant α β B (q + L))
    (fun r j => term h α β r (e j))
  simpa only [OnePadic.count, majorant, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    OnePadic.row_sum, multiplicative_sum] using g

theorem height_log (S : RealLogSpec) (α : ℚ) : S.L (height α) = ratHeight S α := by
  rw [height, Nat.cast_max, ratHeight]

theorem logarithm (S : RealLogSpec) (hb : 0 < B) (hk : 0 < K) (hl : 0 < L)
    (h : OneGrid.norm b ≤ B) {e : Selection K L q} (he : (OneClear.matrix b α β e).det ≠ 0) :
    S.L (OneClear.matrix b α β e).det.natAbs ≤
    (↑(K * L : ℕ) : ℝ) * S.L ↑(K * L : ℕ) +
    ((↑(L * triangle K : ℕ) : ℝ) * S.L ↑(2 * B * (q + L) : ℕ) +
      (↑(K * triangle L : ℕ) : ℝ) * (↑(q + L : ℕ) * (ratHeight S α + ratHeight S β))) := by
  have ht := S.monoOn_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr he))
    (Nat.cast_le.mpr (integer h α β e))
  have hn : 0 < (↑(K * L : ℕ) : ℝ) := by positivity
  have hp : 0 < (↑(2 * B * (q + L) : ℕ) : ℝ) := by positivity
  have hc : 0 < (↑(height α * height β : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (height_pos _) (height_pos _))
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul (_ ^ _), Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
    S.map_mul (by positivity) (by positivity), S.map_pow hn,
    S.map_mul (by positivity) (by positivity), S.map_pow hp, S.map_pow (pow_pos hc _),
    S.map_pow hc, Nat.cast_mul (height α), S.map_mul (Nat.cast_pos.mpr (height_pos α))
      (Nat.cast_pos.mpr (height_pos β)), height_log, height_log] at ht
  exact ht

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.OneEnvelope
