import Max.Hypotheses.Diophantine.Scratch.ThreeLog.LogBounds

/-! # Strict uniform upper bound on a nonzero interpolation determinant

For every n at least 20 the permutation estimate remains below 21/250 of
N K L after taking logarithms. This leaves a strict gap to the valuation
lower bound. No estimate for the logarithm at zero is used.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.Upper

open Pullback Cleared Schedule Envelope LogBounds
open Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false
noncomputable section

variable {n K L B : ℕ} {c γ : Triple}

theorem logarithm (S : RealLogSpec) (hg : ∀ i, 0 < γ i) (hL : 0 < L)
    (hb : 0 < B) (h : vecInfNorm c ≤ B) {e : Selection L} (he : determinant c γ e ≠ 0) :
    S.L (determinant c γ e).natAbs ≤
    (jetRowCount (order L) L : ℝ) * S.L (jetRowCount (order L) L) +
    ((jetPolyDegreeSum (order L) L : ℝ) * S.L (height B L) +
    (multSum (order L) L : ℝ) * ((bound L : ℝ) * S.L (product γ))) := by
  have hr := Nat.cast_pos (α := ℝ) |>.mpr (rows_pos (order_pos hL) hL)
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (product_pos hg)
  have hh : 0 < (height B L : ℝ) := by unfold height; positivity
  have hu := S.monoOn_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr he))
    (Nat.cast_le.mpr (integer hg hL h e))
  simp only [Nat.cast_mul, Nat.cast_pow] at hu
  rw [S.map_mul (by positivity) (by positivity), S.map_mul (by positivity) (by positivity),
    S.map_pow hr, S.map_pow hh, S.map_pow (pow_pos hp _), S.map_pow hp] at hu
  exact hu

theorem polynomial_average (K L : ℕ) :
    (jetPolyDegreeSum K L : ℝ) ≤ 2 / 3 * jetRowCount K L * K := by
  obtain ⟨h₁, h₂, _⟩ := jet_degree_spectrum_closed_forms K L
  have h : 3 * jetPolyDegreeSum K L ≤ 2 * jetRowCount K L * K := by
    rw [h₁, h₂]
    calc
      _ = K * (K + 1) * L * (K - 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hz : (3 : ℝ) * jetPolyDegreeSum K L ≤ 2 * jetRowCount K L * K := by exact_mod_cast h
  linarith

theorem exponential_average (K L : ℕ) :
    (multSum K L : ℝ) ≤ 1 / 2 * jetRowCount K L * L := by
  have h : 2 * multSum K L ≤ jetRowCount K L * L :=
    (multiplicative_sum K L).trans_le (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hz : (2 : ℝ) * multSum K L ≤ jetRowCount K L * L := by exact_mod_cast h
  linarith

/-- Numerical comparison retaining the full N log N term. -/
theorem margin (hn : 20 ≤ n) :
    let L : ℝ := 100 * n
    let K : ℝ := 1000000000 * L ^ 2
    (5 * (n : ℝ) + 79) + (2 / 3 * K * (3 * n + 33) +
      1 / 2 * L * ((4000000 * L ^ 2 + L) * 26)) < 21 / 250 * K * L := by
  have hn' : (20 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₂ := mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg n)
  have hn₃ := mul_le_mul_of_nonneg_right hn' (sq_nonneg (n : ℝ))
  dsimp only
  linarith only [hn', hn₂, hn₃]

theorem strict (S : RealLogSpec) (hn : 20 ≤ n) (hb : 0 < B) (ceil : S.L (2 * B) ≤ n)
    (hg : ∀ i, 0 < γ i) (hp : S.L (product γ) ≤ 26)
    (h : vecInfNorm c ≤ B) {e : Selection (100 * n)} (he : determinant c γ e ≠ 0) :
    let L := 100 * n
    let K := order L
    S.L (determinant c γ e).natAbs < 21 / 250 * jetRowCount K L * K * L := by
  intro L K
  let N := jetRowCount K L
  have h₀ : 0 < n := by omega
  have hl : 0 < L := by unfold L; positivity
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (rows_pos (order_pos hl) hl)
  have huv := logarithm S hg hl hb h he
  refine huv.trans_lt ?_
  have h₁ := mul_le_mul_of_nonneg_left (rows_log S h₀) hN.le
  have h₂' : (jetPolyDegreeSum K L : ℝ) * S.L (height B L) ≤
      (2 / 3 * N * K) * (3 * n + 33) :=
    (mul_le_mul_of_nonneg_left (height_log S h₀ hb ceil)
      (Nat.cast_nonneg (jetPolyDegreeSum K L))).trans
      (mul_le_mul_of_nonneg_right (polynomial_average K L) (by positivity))
  have h₃' : (multSum K L : ℝ) * ((bound L : ℝ) * S.L (product γ)) ≤
      1 / 2 * N * L * ((bound L : ℝ) * 26) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (bound L)))
      (Nat.cast_nonneg (multSum K L))).trans
      (mul_le_mul_of_nonneg_right (exponential_average K L) (by positivity))
  refine (add_le_add h₁ (add_le_add h₂' h₃')).trans_lt ?_
  have hm := mul_lt_mul_of_pos_left (margin hn) hN
  change (N : ℝ) * (5 * n + 79) + (2 / 3 * N * K * (3 * n + 33) +
    1 / 2 * N * L * ((bound L : ℝ) * 26)) < 21 / 250 * N * K * L
  simp only [K, order, bound, side, L, Nat.cast_mul, Nat.cast_pow, Nat.cast_add]
  norm_num
  linarith only [hm]

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.Upper
