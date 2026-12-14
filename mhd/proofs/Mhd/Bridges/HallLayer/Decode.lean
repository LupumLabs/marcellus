import Mhd.Bridges.HallLayer.Scale

/-!
# A decoded layer certificate encloses the unique total endpoint

Only the normal guide component is encoded. The two tangential components
are free, as are the two positive physical units subject to the step ratio.
-/

namespace Mhd.LayerCertificate

open Mhd.Generated.HallLayer
open HallAdjoint (Triple)
open HallAdjoint.Periodic (cartesian)
open NativeHallGuide HallMidpoint HallLayer

variable {n ny nz : ℕ} {p : Parameters} {x : Fin n → Layer} {b : Bounds}
  {m : Grid (Site n ny nz)} {F K : ℝ}

/-- The integer margin divided by twice the squared denominator is exactly
the slack of the decoded, inflated jump test. -/
theorem Evidence.margin (cert : Evidence p x b) (hF : 0 < F) (hK : 0 < K)
    {h d : ℝ} (hs : h * K * F / (8 * d ^ 2) = (p.numerator.val : ℝ) / p.denominator.val) :
    (b.margin.val : ℝ) / (2 * (p.denominator.val : ℝ) ^ 2) =
      1 - |h| / (8 * d ^ 2) * (1 + (p.aspect.val : ℝ) / 2) *
        (K * F * b.jump_y.val / p.denominator.val + K * F * b.jump_z.val / p.denominator.val) := by
  obtain ⟨_, hq, _, _, _, _, _, fin⟩ := cert
  have habs := congrArg abs hs
  rw [abs_div, abs_mul, abs_mul, abs_of_pos hK, abs_of_pos hF,
    abs_of_nonneg (by positivity : 0 ≤ 8 * d ^ 2), abs_div,
    abs_of_nonneg (by positivity : 0 ≤ (p.denominator.val : ℝ))] at habs
  have hn : (p.numerator.val.natAbs : ℝ) = |(p.numerator.val : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hm := congrArg (Nat.cast (R := ℝ)) fin.margin
  push_cast at hm
  rw [hn] at hm
  have hl : |h| / (8 * d ^ 2) * (1 + (p.aspect.val : ℝ) / 2) *
      (K * F * b.jump_y.val / p.denominator.val + K * F * b.jump_z.val / p.denominator.val) =
      |(p.numerator.val : ℝ)| * (2 + (p.aspect.val : ℝ)) *
        ((b.jump_y.val : ℝ) + b.jump_z.val) / (2 * (p.denominator.val : ℝ) ^ 2) := by
    calc
      _ = |h| * K * F / (8 * d ^ 2) * (1 + (p.aspect.val : ℝ) / 2) *
          ((b.jump_y.val : ℝ) + b.jump_z.val) / p.denominator.val := by ring
      _ = _ := by rw [habs]; ring
  rw [eq_sub_iff_add_eq, hl, ← add_div, hm, div_self (by positivity)]

private theorem inflated_jump {n q : ℕ} (hq : 0 < q) {j peak k r : ℕ}
    (hj : j = q * peak + factor n * k * r) :
    K * F * j / q = K * F * peak + (jumpFactor n : ℝ) * (K * k) * (F * r / q) := by
  rw [hj, show factor n = jumpFactor n by rfl]
  push_cast
  field_simp

/-- The producer bounds the actual root's jumps and margin on periodic curls,
even when the trial has zero current. -/
theorem Evidence.root (cert : Evidence p x b)
    (hw : m.wraps = cartesian n ny nz) (hny : 0 < ny) (hnz : 0 < nz)
    (hF : 0 < F) (hK : 0 < K) (g : Triple) (h : ℝ)
    (hg : g.1 = F * p.guide.val)
    (hs : h * K * F / (8 * m.spacing.1 ^ 2) = (p.numerator.val : ℝ) / p.denominator.val)
    (hxy : m.spacing.1 ≤ p.aspect.val * m.spacing.2.1)
    (hxz : m.spacing.1 ≤ p.aspect.val * m.spacing.2.2) :
    ∃ u v, midpointResidual m (decodedMaterial ny nz K x) g h (initialField ny nz F x)
        (field ny nz u v) = 0 ∧
      ∑ i, ((component F x Layer.trial_y i - u i) ^ 2 +
        (component F x Layer.trial_z i - v i) ^ 2) ≤ (F * b.radius.val / p.denominator.val) ^ 2 ∧
      (∀ i, |jump (coefficient K x) u i| ≤ K * F * b.jump_y.val / p.denominator.val) ∧
      (∀ i, |jump (coefficient K x) v i| ≤ K * F * b.jump_z.val / p.denominator.val) ∧
      DirectionalCoercive m (decodedMaterial ny nz K x) h (field ny nz u v)
        ((b.margin.val : ℝ) / (2 * (p.denominator.val : ℝ) ^ 2)) := by
  have hm := cert.margin hF hK hs
  obtain ⟨_, hq, _, s, a, rows, meas, fin⟩ := cert
  obtain ⟨hy, hz, hk⟩ := rows.jump_bounds meas hF hK
  rw [hm, inflated_jump hq fin.jump_y, inflated_jump hq fin.jump_z]
  refine HallLayer.enclosed_root hw hny hnz g h (coefficient K x)
    (component F x Layer.initial_y) (component F x Layer.initial_z)
    (component F x Layer.trial_y) (component F x Layer.trial_z)
    (r := F * b.radius.val / p.denominator.val) (by positivity) ?_
    (by positivity) (by positivity) (by positivity) hy hz hk (by positivity) hxy hxz
  · rw [rows.residual_sq meas hq hg hs]
    have hc : (a.sum.val : ℝ) ≤ (b.radius.val : ℝ) ^ 2 := by exact_mod_cast fin.covers
    refine (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans_eq ?_
    ring

end Mhd.LayerCertificate
