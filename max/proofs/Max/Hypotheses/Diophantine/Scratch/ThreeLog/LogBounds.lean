import Max.Hypotheses.Diophantine.Scratch.ThreeLog.Envelope

/-! # Real logarithm bounds for the ordinary branch

The logarithm is the library's abstract specification throughout. The ceiling
parameter is only used through an upper bound on the logarithm of 2B. The
powered base bound uses the rational comparison 66 < (21/20)^86.
-/

namespace Max.Hypotheses.Diophantine.Scratch.ThreeLog.LogBounds

open Pullback Schedule Envelope
open Max.Arithmetic.CubeProjectionAndThreeLogSchedule

set_option autoImplicit false
noncomputable section

variable {n K L B : ℕ} {γ : Triple}

theorem rows_pos (hK : 0 < K) (hL : 0 < L) : 0 < jetRowCount K L := by
  have h := (jet_degree_spectrum_closed_forms K L).1
  have hp : 0 < K * (K + 1) * L := by positivity
  omega

theorem rows_le (hK : 0 < K) (L : ℕ) : jetRowCount K L ≤ K ^ 2 * L := by
  have h := (jet_degree_spectrum_closed_forms K L).1
  have h' : K * (K + 1) ≤ 2 * K ^ 2 := by nlinarith
  have e := Nat.mul_le_mul_right L h'
  rw [← h, mul_assoc 2] at e
  omega

theorem ten (S : RealLogSpec) : S.L 10 < 3 := by
  have h := S.strictMonoOn_pos (x := 10) (by norm_num) (y := (2 : ℝ) ^ 4) (by norm_num)
  rw [S.map_pow (by norm_num : (0 : ℝ) < 2)] at h
  norm_num at h
  linarith [S.log_two_bounds.2]

theorem hundred (S : RealLogSpec) (hn : 0 < n) :
    S.L ((100 * n : ℕ) : ℝ) ≤ n + 5 := by
  push_cast
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [show (100 : ℝ) = 10 ^ 2 by norm_num, S.map_mul (by norm_num) hn',
    S.map_pow (by norm_num : (0 : ℝ) < 10)]
  norm_num
  linarith [ten S, S.le_sub_one hn']

theorem order_log (S : RealLogSpec) (hn : 0 < n) :
    S.L (order (100 * n) : ℝ) ≤ 2 * n + 37 := by
  have h := hundred S hn
  have hl : (0 : ℝ) < (↑(100 * n : ℕ) : ℝ) := by positivity
  rw [order, Nat.cast_mul, Nat.cast_pow,
    show ((1000000000 : ℕ) : ℝ) = 10 ^ 9 by norm_num,
    S.map_mul (by norm_num) (pow_pos hl 2), S.map_pow (by norm_num : (0 : ℝ) < 10),
    S.map_pow hl]
  norm_num at h ⊢
  linarith [ten S]

theorem rows_log (S : RealLogSpec) (hn : 0 < n) :
    S.L (jetRowCount (order (100 * n)) (100 * n) : ℝ) ≤ 5 * n + 79 := by
  have hl : 0 < 100 * n := by positivity
  have hk := order_pos hl
  have he := S.monoOn_pos (Nat.cast_pos.mpr (rows_pos hk hl)) (Nat.cast_le.mpr (rows_le hk _))
  rw [Nat.cast_mul, Nat.cast_pow, S.map_mul (by positivity) (Nat.cast_pos.mpr hl),
    S.map_pow (Nat.cast_pos.mpr hk)] at he
  have h₁ := hundred S hn
  have h₂ := order_log S hn
  norm_num at he h₁ h₂ ⊢
  linarith

theorem constant_log (S : RealLogSpec) : S.L 8000001 ≤ 23 := by
  have h := S.strictMonoOn_pos (x := 8000001) (by norm_num)
    (y := (2 : ℝ) ^ 23) (by norm_num)
  rw [S.map_pow (by norm_num : (0 : ℝ) < 2)] at h
  norm_num at h
  linarith [S.log_two_bounds.2]

theorem height_log (S : RealLogSpec) (hn : 0 < n) (hb : 0 < B)
    (ceil : S.L (2 * B) ≤ n) : S.L (height B (100 * n) : ℝ) ≤ 3 * n + 33 := by
  have hl : (0 : ℝ) < (↑(100 * n : ℕ) : ℝ) := by positivity
  have h := hundred S hn
  rw [height, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    S.map_mul (Nat.cast_pos.mpr hb) (by positivity), S.map_mul (by norm_num) (pow_pos hl 2),
    S.map_pow hl]
  rw [S.map_mul (by norm_num) (Nat.cast_pos.mpr hb)] at ceil
  norm_num at h ⊢
  linarith [constant_log S, S.log_two_bounds.1]

/-- The largest powered triple has product 66^6. -/
theorem product_log (S : RealLogSpec) (hg : ∀ i, 0 < γ i) (h : product γ ≤ 66 ^ 6) :
    S.L (product γ : ℝ) < 26 := by
  have he := S.monoOn_pos (Nat.cast_pos.mpr (product_pos hg)) (Nat.cast_le.mpr h)
  have h₁ : (66 : ℝ) < (21 / 20) ^ 86 := by norm_num
  have h₂ := S.strictMonoOn_pos (by norm_num) h₁
  rw [S.map_pow (by norm_num : (0 : ℝ) < 21 / 20)] at h₂
  rw [Nat.cast_pow, S.map_pow (by norm_num)] at he
  norm_num at h₂ he
  linarith [S.le_sub_one (by norm_num : (0 : ℝ) < 21 / 20)]

/-- Depth three at two and any positive depth at every odd prime suffice. -/
theorem depth_log (S : RealLogSpec) {p s : ℕ} (hp : 2 ≤ p) (hs : 0 < s)
    (even : p = 2 → 3 ≤ s) : 1 < (s : ℝ) * S.L p := by
  by_cases h : p = 2
  · subst p
    have hv : (3 : ℝ) ≤ s := by exact_mod_cast even rfl
    norm_num
    nlinarith [S.log_two_bounds.1]
  have h₁ : (3 : ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
  have h₂ := S.monoOn_pos (by norm_num) h₁
  have h₃ := S.strictMonoOn_pos (x := (2 : ℝ) ^ 3) (y := (3 : ℝ) ^ 2)
    (by norm_num) (by norm_num)
  rw [S.map_pow (by norm_num), S.map_pow (by norm_num)] at h₃
  norm_num at h₃
  have h₄ : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h₅ : 1 < S.L p := by linarith [S.log_two_bounds.1]
  nlinarith

end
end Max.Hypotheses.Diophantine.Scratch.ThreeLog.LogBounds
