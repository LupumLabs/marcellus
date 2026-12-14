import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Trace and determinant test for the cyclic Hermitian edge in two transverse planes. -/

namespace Navier.CyclicTail

private theorem weighted_psd (a A B D : ℝ) (ha : 0 < a)
    (htr : 0 ≤ a * A + D) (hdet : 0 ≤ A * D - B ^ 2) (h f : ℝ) :
    0 ≤ A * h ^ 2 + 2 * B * h * f + D * f ^ 2 := by
  -- Pair (h, f) with its weighted perpendicular (-a*f, h).
  let q := A * h ^ 2 + 2 * B * h * f + D * f ^ 2
  have hprod : 0 ≤ q * ((a * A + D) * (h ^ 2 + a * f ^ 2) - a * q) := by
    calc
      0 ≤ (B * h ^ 2 + (D - a * A) * h * f - a * B * f ^ 2) ^ 2 +
          (A * D - B ^ 2) * (h ^ 2 + a * f ^ 2) ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg _))
      _ = _ := by unfold q; ring
  apply le_of_not_gt
  intro hneg
  have hp := mul_nonneg htr (add_nonneg (sq_nonneg h) (mul_nonneg ha.le (sq_nonneg f)))
  exact (not_lt_of_ge hprod) (mul_neg_of_neg_of_pos hneg
    (sub_pos.mpr ((mul_neg_of_pos_of_neg ha hneg).trans_le hp)))

/-- A singular value cap for the edge with plane metrics diag(1, a) and diag(1, b). -/
theorem two_plane (a b r z c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (ht : (a * b + 1) * r ^ 2 + (a ^ 3 + b ^ 3) * z ^ 2 ≤ 2 * a * b * c ^ 2)
    (hd : ((a * b + 1) * r ^ 2 + (a ^ 3 + b ^ 3) * z ^ 2) * c ^ 2 ≤
      a * b * c ^ 4 + (r ^ 2 + a * b * z ^ 2) ^ 2) (h f g t : ℝ) :
    (r * h * g - a * z * h * t - b * z * f * g - r * f * t) ^ 2 ≤
      c ^ 2 * (h ^ 2 + a * f ^ 2) * (g ^ 2 + b * t ^ 2) := by
  let A := b * c ^ 2 - b * r ^ 2 - a ^ 2 * z ^ 2
  let B := (b ^ 2 - a) * r * z
  let D := a * b * c ^ 2 - b ^ 3 * z ^ 2 - r ^ 2
  have htr : 0 ≤ a * A + D := by
    apply (sub_nonneg.mpr ht).trans_eq
    unfold A D
    ring
  have hdet : 0 ≤ A * D - B ^ 2 := by
    apply (mul_nonneg hb.le (sub_nonneg.mpr hd)).trans_eq
    unfold A B D
    ring
  let x := r * h - b * z * f
  let y := a * z * h + r * f
  have hq : b * x ^ 2 + y ^ 2 ≤ b * (c ^ 2 * (h ^ 2 + a * f ^ 2)) := by
    apply sub_nonneg.mp
    apply (weighted_psd a A B D ha htr hdet h f).trans_eq
    unfold A B D x y
    ring
  apply le_of_mul_le_mul_left _ hb
  calc
    _ ≤ (b * x ^ 2 + y ^ 2) * (g ^ 2 + b * t ^ 2) := by
      apply sub_nonneg.mp
      apply (sq_nonneg (b * x * t + y * g)).trans_eq
      unfold x y
      ring
    _ ≤ b * (c ^ 2 * (h ^ 2 + a * f ^ 2)) * (g ^ 2 + b * t ^ 2) :=
      mul_le_mul hq le_rfl (add_nonneg (sq_nonneg g) (mul_nonneg hb.le (sq_nonneg t)))
        (mul_nonneg hb.le (mul_nonneg (pow_nonneg hc 2)
          (add_nonneg (sq_nonneg h) (mul_nonneg ha.le (sq_nonneg f)))))
    _ = _ := mul_assoc _ _ _

-- Trace alone permits a singular value above the cap.
example : ∃ a b r z c h f g t : ℝ, 0 < a ∧ 0 < b ∧ 0 ≤ c ∧
    (a * b + 1) * r ^ 2 + (a ^ 3 + b ^ 3) * z ^ 2 ≤ 2 * a * b * c ^ 2 ∧
    c ^ 2 * (h ^ 2 + a * f ^ 2) * (g ^ 2 + b * t ^ 2) <
      (r * h * g - a * z * h * t - b * z * f * g - r * f * t) ^ 2 := by
  refine ⟨1, 4, 0, 1, 3, 0, 1, 1, 0, ?_⟩
  norm_num

-- Determinant alone permits both singular values above the cap.
example : ∃ a b r z c h f g t : ℝ, 0 < a ∧ 0 < b ∧ 0 ≤ c ∧
    ((a * b + 1) * r ^ 2 + (a ^ 3 + b ^ 3) * z ^ 2) * c ^ 2 ≤
      a * b * c ^ 4 + (r ^ 2 + a * b * z ^ 2) ^ 2 ∧
    c ^ 2 * (h ^ 2 + a * f ^ 2) * (g ^ 2 + b * t ^ 2) <
      (r * h * g - a * z * h * t - b * z * f * g - r * f * t) ^ 2 := by
  refine ⟨1, 1, 2, 0, 1, 1, 0, 1, 0, ?_⟩
  norm_num

end Navier.CyclicTail

/-- info: 'Navier.CyclicTail.two_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.CyclicTail.two_plane
