import Max.Hypotheses.PolyMax.Sheet.GraphRank.Relative
import Max.Hypotheses.PolyMax.Sheet.GraphRank.Tail

/-! # Obstructions from the rank of the full three-dimensional graph

At any fixed fraction below half degree, even twice the rank of the
whole sample is eventually less than the size of the sign cube. The
first degree here is the one used in the Maxwell interpolation argument.
-/

namespace Max.Hypotheses.PolyMax.Sheet.GraphRank

open Bidegree Bidegree.Truncated Filter

set_option autoImplicit false

/-- Arithmetic criterion for failure of interpolation at half the cube size. -/
def Short (m h : ℕ) : Prop :=
  2 * (2*(m+7) + 2*m*(h/2) + 1)^3 * partialSum m h < 2^m

theorem short_eventually (a : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ h : ℕ, (2*a+1)*h ≤ a*m → Short m h := by
  filter_upwards [partialSum_small a 16 6,eventually_ge_atTop 5] with m ok big h cut
  have le : h ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*a+1)
    exact cut.trans (Nat.mul_le_mul_right _ (by omega))
  have inner : 2*(m+7) + 2*m*(h/2) + 1 ≤ 2*m^2 := by
    have hl : 2 * (h/2) ≤ m := by omega
    nlinarith [Nat.mul_le_mul_left m hl]
  apply lt_of_le_of_lt _ (ok h cut)
  apply Nat.mul_le_mul_right
  exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left inner 3)).trans_eq (by ring)

private theorem binomial (m h : ℕ) (le : h ≤ m) :
    2^(m-h) * partialSum m h ≤ 3^m := by
  conv_rhs => rw [show 3 = (1:ℕ)+2 by rfl,add_pow]
  unfold partialSum
  rw [Finset.mul_sum]
  apply le_trans _ (Finset.sum_le_sum_of_subset
    (Finset.range_mono (Nat.succ_le_succ le)))
  refine Finset.sum_le_sum fun i hi => ?_
  rw [one_pow,one_mul,Nat.cast_id]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.sub_le_sub_left (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) _))

/-- A finite example with 512 ratio coordinates, independently of the
site geometry. Only a power comparison is needed. -/
theorem short_512 : Short 512 128 := by
  let c := 2 * (2*(512+7) + 2*512*(128/2) + 1)^3
  have num : c * 3^512 < 2^(512-128) * 2^512 := by
    unfold c
    decide +kernel
  apply Nat.lt_of_mul_lt_mul_left (a := 2^(512-128))
  change 2^(512-128) * (c * partialSum 512 128) < _
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left c (binomial 512 128 (by decide))).trans_lt num

/-- This applies to any family of samples, without restrictions on the
signs of the ratios or the relative positions of the sites. -/
theorem Short.fails {m h : ℕ} (short : Short m h)
    {J : Type} [Fintype J] (size : 2^m ≤ 2 * Fintype.card J)
    {p : Fin (m+1) → Space} (j : Fin (m+1)) {t : ℝ}
    (s : J → Signs (m+1)) {x : J → Space}
    (safe : ∀ k i, 0 < Soft.square p t (x k) i) :
    ¬ Interpolates (fun k => Relative.lift p j t (s k) (x k)) (m+7,h) := by
  intro onto
  have le := spatial j s safe (m+7) h
  rw [of_interpolates onto,Nat.add_sub_cancel] at le
  unfold Short at short
  rw [mul_assoc] at short
  exact (not_lt_of_ge (size.trans (Nat.mul_le_mul_left 2 le))) short

end Max.Hypotheses.PolyMax.Sheet.GraphRank
