import Max.Arithmetic.DyadicJetGaps
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Basic

/-!. Distance bounds for arbitrary minors and finite-precision
truncation of the integer reciprocal block, including zero padding. -/

namespace Max.Arithmetic.DyadicJetEndpoint

open Finset Matrix

set_option autoImplicit false

variable {k : ℕ}

/-- Rows and columns in reverse-distance coordinates. -/
def block (m : ℕ) (r c : Fin k → ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j => entry m (r i + c j)

theorem block_two (m : ℕ) (r c : Fin 2 → ℕ) :
    (block m r c).det = pairMinor m (r 0) (r 1) (c 0) (c 1) := by
  rw [det_fin_two]
  rfl

theorem block_three (m : ℕ) (r c : Fin 3 → ℕ) :
    (block m r c).det = minor m (r 0) (r 1) (r 2) (c 0) (c 1) (c 2) := by
  simp only [det_fin_three, block, of_apply, minor, det3]
  ring

/-- The sum of distances is independent of the determinant permutation. -/
theorem block_dvd (m : ℕ) (r c : Fin k → ℕ) :
    (2 : ℤ) ^ (k * (Nat.digits 2 m).sum + 3 * ((∑ i, r i) + ∑ i, c i)) ∣ (block m r c).det := by
  rw [det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  have h : (∑ i, ((Nat.digits 2 m).sum + 3 * (r (σ i) + c i))) =
      k * (Nat.digits 2 m).sum + 3 * ((∑ i, r i) + ∑ i, c i) := by
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, Equiv.sum_comp σ r, sum_const,
      card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← h, ← prod_pow_eq_pow_sum]
  apply prod_dvd_prod_of_dvd
  intro i _
  exact entry_dvd m (r (σ i) + c i)

private lemma index_le (r : Fin k → ℕ) (hr : StrictMono r) (i : Fin k) : i.val ≤ r i := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ j ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hr Fin.castSucc_lt_succ))

/-- At size four, every minor costs at least 36 bits beyond the common
content. At even orders the first three cost only 20. -/
theorem block_size_dvd (m : ℕ) (r c : Fin k → ℕ) (hr : StrictMono r) (hc : StrictMono c) :
    (2 : ℤ) ^ (k * (Nat.digits 2 m).sum + 3 * (k * (k - 1))) ∣ (block m r c).det := by
  apply dvd_trans _ (block_dvd m r c)
  apply pow_dvd_pow
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  rw [← sum_range_id_mul_two, mul_two, ← Fin.sum_univ_eq_sum_range (fun i => i)]
  exact Nat.add_le_add (sum_le_sum fun i _ => index_le r hr i)
    (sum_le_sum fun i _ => index_le c hc i)

/-- After removing the common binary content, the entire modular map is
determined by the first ceil(T/3) anti-diagonals. -/
theorem corner_mod (m T : ℕ) (r c : Fin k → ℕ) :
    (block m r c).map (fun x => ((x / 2 ^ (Nat.digits 2 m).sum : ℤ) : ZMod (2 ^ T))) =
      Matrix.of fun i j =>
        if r i + c j < (T + 2) / 3 then
          ((entry m (r i + c j) / 2 ^ (Nat.digits 2 m).sum : ℤ) : ZMod (2 ^ T))
        else 0 := by
  ext i j
  simp only [Matrix.map_apply, block, of_apply]
  split
  · rfl
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, Nat.cast_ofNat]
  have hd : (2 : ℤ) ^ T ∣ 2 ^ (3 * (r i + c j)) := pow_dvd_pow _ (by omega)
  apply hd.trans
  have h := entry_dvd m (r i + c j)
  rw [pow_add] at h
  obtain ⟨a, ha⟩ := h
  rw [ha, mul_assoc, Int.mul_ediv_cancel_left _ (by positivity)]
  exact dvd_mul_right _ _

/-- If either separation check fails at distance w below the plateau,
full joint interpolation has order bounded in terms of w alone. -/
theorem exceptional_order {n V w : ℕ} (hn : 2 ≤ n) (hw : V + w = onset n)
    (fail : V < 9 * n - 3 ∨ 2 * V < onset n) : n ≤ w + 2 := by
  rw [onset, if_neg (by omega)] at hw fail
  have := Nat.digit_sum_le 2 (n - 1)
  omega

end Max.Arithmetic.DyadicJetEndpoint
