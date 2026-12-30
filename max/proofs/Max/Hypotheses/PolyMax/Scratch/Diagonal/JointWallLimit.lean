import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWallCapacity
import Max.Hypotheses.PolyMax.Challenge.Envelope

/-! # Limitation of the moment-window route to fractional shortening

This applies to the advertised moment budget, irrespective of the
support actually returned by compression. No restriction is placed
on the number of other roots that the smaller array might possess.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWallLimit

open Electrostatics Challenge JointWallCapacity RayPruneReservoirCover Filter
set_option autoImplicit false
noncomputable section

variable {n k t N D B a : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {c : Fin t → Space} {z : Fin k → Space}

omit [NeZero n] in
theorem large (D B : ℕ) : ∀ᶠ n : ℕ in atTop, 2*D*n + B*n^2 < maxCount n := by
  filter_upwards [eventually_gt_atTop (8*(96*(2*D+B)+16)+6)] with n hn
  have pos : 0 < n := by omega
  have win := (window pos).1
  have tri := Nat.pow_le_pow_left (show n ≤ 2*(n-3) by omega) 3
  rw [mul_pow] at tri
  have lo := Nat.mul_lt_mul_of_pos_right
    (show 8*(96*(2*D+B)+16) < n by omega) (pow_pos pos 2)
  have sq : n ≤ n^2 := Nat.le_self_pow (by decide) _
  have low := Nat.mul_le_mul_left (2*D) sq
  rw [show n*n^2 = n^3 by ring,
    show 8*(96*(2*D+B)+16)*n^2 = 8*(96*(2*D*n^2+B*n^2)+16*n^2) by ring] at lo
  omega

/-- Even with a fixed quadratic loss, these windows cannot cover the
required fraction on any maximizing sequence. -/
theorem insufficient (D B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] {k t N : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
      {c : Fin t → Space} {z : Fin k → Space}, (∃ i, q i ≠ 0) →
      Function.Injective z → (∀ i, Nondegenerate p q (z i)) →
      (∀ i, Covered p q c N (z i)) → 4 * fee t N ≤ 3 * n →
      D*k + B*n^2 < maxCount n := by
  filter_upwards [large D B] with n hn
  intro _ k t N p q c z active inj reg ok small
  have count := linear active inj reg ok small
  have h := Nat.mul_le_mul_left D (show k ≤ 2*n by omega)
  rw [← mul_assoc,mul_comm D 2] at h
  exact lt_of_le_of_lt (Nat.add_le_add_right h _) hn

/-- With an arbitrary polynomial allowance the proposed coverage estimate
already gives a direct polynomial bound at this n. -/
theorem transfer (active : ∃ i, q i ≠ 0) (inj : Function.Injective z)
    (reg : ∀ i, Nondegenerate p q (z i)) (ok : ∀ i, Covered p q c N (z i))
    (small : 4 * fee t N ≤ 3 * n) (cost : maxCount n ≤ D*k+B*n^a) :
    maxCount n ≤ (2*D+B)*n^(max a 1) := by
  have count := linear active inj reg ok small
  have le : n ≤ n^(max a 1) := Nat.le_self_pow (by omega) _
  rw [add_mul,mul_assoc]
  refine cost.trans (Nat.add_le_add ?_
    (Nat.mul_le_mul_left B (Nat.pow_le_pow_right (NeZero.pos n) (le_max_left ..))))
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left D (by omega)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWallLimit
