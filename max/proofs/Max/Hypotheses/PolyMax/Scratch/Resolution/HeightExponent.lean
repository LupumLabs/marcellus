import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightPolynomial
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightSharp

/-! # Cost of the critical-value relation for the chamber grid

The only n² term comes from interpolating in the 4n parameters of the
array. The degree bound contributes 15n + 2⌈log₂ n⌉ + 11 bits per
parameter. The entire height of the incidence equation contributes
at most 36n + 14 more bits to the double logarithm.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightExponent

open HeightPolynomial

set_option autoImplicit false

def radix (n : ℕ) := HeightChart.exponent n + Nat.clog 2 n + 7

def power (n : ℕ) := 60 * n^2 + 8 * n * Nat.clog 2 n + 80 * n + 16

def cost (n : ℕ) := HeightSharp.cost (4*n) (B n + D n) (radix n)

theorem degree (n : ℕ) : 4 * (D n + 1) ≤ 2 ^ radix n := by
  let t := HeightChart.exponent n + Nat.clog 2 n
  have small : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) _
  have side : n ≤ 2 ^ HeightChart.exponent n :=
    small.trans (Nat.pow_le_pow_right (by decide) (by unfold HeightChart.exponent; omega))
  have a : n * n ≤ 2 ^ t := by
    rw [show t = _ + _ from rfl, pow_add]
    exact Nat.mul_le_mul side small
  have b : n * HeightLayers.width (4*n) (10*n) ≤ 2 ^ t := by
    rw [mul_comm, show t = _ + _ from rfl, pow_add]
    exact Nat.mul_le_mul (HeightChart.bound n) small
  have p : 2 ^ n ≤ 2 ^ t :=
    Nat.pow_le_pow_right (by decide) (by unfold t HeightChart.exponent; omega)
  have f := @Nat.lt_two_pow_self n
  rw [D, mul_assoc 4, radix, pow_add _ _ 7]
  unfold t at a b p
  omega

private theorem limits (n : ℕ) :
    HeightChart.exponent n ≤ 4 + 16*n ∧ radix n ≤ 11 + 17*n := by
  have : Nat.clog 2 n ≤ n :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
  unfold radix HeightChart.exponent
  omega

private theorem main (n : ℕ) :
    64*n^3*(4*n*HeightLayers.width (4*n) (10*n)) ≤ 4096 * 2^(20*n) := by
  have side := (HeightChart.bound n).trans (Nat.pow_le_pow_right (by decide) (limits n).1)
  have h := @Nat.lt_two_pow_self n
  calc
    _ ≤ 64*(2^n)^3*(4*2^n*2^(4 + 16*n)) := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le _))
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ h.le) side)
    _ = _ := by
      rw [pow_add, mul_comm 16 n, mul_comm 20 n, pow_mul 2 n 16, pow_mul 2 n 20]
      ring

theorem primary (n : ℕ) : HeightChart.cost n ≤ 8490 * 2^(36*n) := by
  let k := HeightLayers.indexBits (4*n) (HeightChart.exponent n)
  have nle : n ≤ 2 ^ (20*n) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have sq : n*n ≤ 2 ^ (20*n) := by
    refine (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hk : k ≤ 97 * 2^(20*n) := by
    have h := Nat.mul_le_mul_right (4*n) (limits n).1
    unfold k HeightLayers.indexBits
    nlinarith [Nat.two_pow_pos (20*n)]
  have h : (64*n^3*(4*n*HeightLayers.width (4*n) (10*n)) + k + 2) *
      HeightLayers.loss (4*n) ≤ 8390 * 2^(36*n) := by
    refine (Nat.mul_le_mul_right _ (show 64*n^3*(4*n*HeightLayers.width (4*n) (10*n)) +
      k + 2 ≤ 4195 * 2^(20*n) by have := main n; have := Nat.two_pow_pos (20*n); omega)).trans_eq ?_
    rw [HeightLayers.loss, pow_succ, show 4*(4*n) = 16*n by ring,
      show 36*n = 20*n + 16*n by ring, pow_add]
    ring
  have le : 2^(20*n) ≤ 2^(36*n) := Nat.pow_le_pow_right (by decide) (by omega)
  have := Nat.two_pow_pos (36*n)
  unfold HeightChart.cost HeightIncidence.coefficient HeightSurplus.cost
  unfold k at h hk
  omega

theorem factor (n : ℕ) :
    B n + D n + 2 + radix n * (4*n) ≤ 2^(14 + 36*n) := by
  have h : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have hn : n ≤ 2 ^ (36*n) := h.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have prod : n*2^n ≤ 2 ^ (36*n) := by
    refine (Nat.mul_le_mul_right _ h).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have sq : n*n ≤ 2 ^ (36*n) := (Nat.mul_le_mul_left n h).trans prod
  have r : radix n * (4*n) ≤ 112 * 2^(36*n) := by
    have := Nat.mul_le_mul_right (4*n) (limits n).2
    nlinarith
  have d : 4 * (D n + 1) ≤ 2048 * 2^(36*n) := by
    refine (degree n).trans ?_
    rw [show 2048 = 2^11 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) ((limits n).2.trans (by omega))
  have q := primary n
  have := Nat.two_pow_pos (36*n)
  rw [B, pow_add]
  omega

theorem bound (n : ℕ) : 4 * cost n ≤ 2 ^ power n := by
  rw [cost, HeightSharp.cost]
  refine (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (factor n))).trans_eq ?_
  rw [show 4 = 2^2 by decide, ← pow_add, ← pow_add]
  congr 1
  unfold radix power HeightChart.exponent
  ring

end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightExponent
