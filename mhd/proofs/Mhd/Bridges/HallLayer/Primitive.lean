import Mhd.Bridges.HallLayer.Resistance
import Mathlib.Algebra.Ring.Periodic

/-! Exact two-cell links telescope against a periodic reciprocal primitive. -/

namespace Mhd.LayerCertificate.Resistance

open Aeneas Aeneas.Std Result
open Mhd.Generated.HallResistance
open Mhd.HallLayer.Chain Finset

noncomputable section

/-- The phase includes the chain's starting offset. Use the unwrapped coordinate,
including the second lap for an odd grid. -/
def correction (n M : ℕ) (φ : ℝ) (P : ℝ → ℝ) (i : ℕ) : ℝ :=
  P (φ + M * (2 * i / (n : ℝ))) / M

private theorem close {n : ℕ} (hn : 3 ≤ n) (M : ℕ) (φ : ℝ) {P : ℝ → ℝ}
    (period : Function.Periodic P 1) :
    correction n M φ P (count n) = correction n M φ P 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have turns (k : ℕ) : P (φ + (k : ℝ)) = P φ := by simpa using period.nat_mul k φ
  simp only [correction, count, Nat.cast_zero, mul_zero, zero_div, add_zero]
  split
  · have he : 2 * ((n / 2 : ℕ) : ℝ) = n := by
      exact_mod_cast (show 2 * (n / 2) = n by omega)
    rw [he, div_self hn', mul_one, turns]
  · rw [mul_div_cancel_right₀ _ hn', ← Nat.cast_ofNat (R := ℝ) (n := 2),
      ← Nat.cast_mul, turns]

variable {x : Slice Link} {out : Chains} {start : ℕ} {b : Discrepancy}

/-- Assume the reciprocal profile has primitive ρ x + P(x) with P one-periodic.
For M physical periods per unit length, check exact differences against the
constant harmonic reference. The bound is independent of the sampling ratio. -/
theorem exact_links (run : Mhd.Generated.HallResistance.compare x = ok (.Ok out))
    (sel : selected out start b) (hn : 3 ≤ x.length) {scale : ℝ} (hs : 0 < scale)
    {M : ℕ} (hM : 0 < M) (ρ φ : ℝ) {P : ℝ → ℝ} (period : Function.Periodic P 1)
    {B : ℝ} (bound : ∀ a, |P a| ≤ B)
    (links : ∀ i < count x.length, decode hn start scale Link.discrete i =
      2 * ρ / x.length + (correction x.length M φ P (i+1) - correction x.length M φ P i))
    (ref : ∀ i < count x.length, decode hn start scale Link.reference i = 2 * ρ / x.length) :
    b.total.val = 0 ∧ scale * b.peak.val ≤ 2 * B / M := by
  obtain ⟨_, m⟩ := measured_of_compare run sel
  let c := correction x.length M φ P
  have telescope (j : ℕ) (hj : j ≤ count x.length) :
      scale * drift hn start j = c j - c 0 := by
    rw [← drift_real, ← sum_range_sub c]
    refine sum_congr rfl fun i hi ↦ ?_
    have h := (mem_range.mp hi).trans_le hj
    rw [links i h, ref i h, add_sub_cancel_left]
  constructor
  · have h := telescope _ le_rfl
    dsimp [c] at h
    rw [close hn M φ period, sub_self, ← m.sum] at h
    exact_mod_cast (mul_eq_zero.mp h).resolve_left hs.ne'
  · obtain ⟨j, hj, hpeak⟩ := m.attained
    have hp : |(drift hn start j : ℝ)| = b.peak.val := by exact_mod_cast hpeak
    rw [← hp, ← abs_of_pos hs, ← abs_mul, telescope j hj]
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    unfold c correction
    rw [← sub_div, abs_div, abs_of_pos hM', two_mul B]
    exact div_le_div_of_nonneg_right ((abs_sub ..).trans (add_le_add (bound _) (bound _))) hM'.le

end

end Mhd.LayerCertificate.Resistance
