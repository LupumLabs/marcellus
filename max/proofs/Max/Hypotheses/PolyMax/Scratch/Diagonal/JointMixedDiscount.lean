import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedDeficit

/-! # Replacing weights by ones costs linear plus polynomial error

Use n and the actual depth D, where n ≤ 2D. Even charging every
sender for the whole angular deficit gives a controlled error.
This estimate applies to every sample with a valid floor.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedDiscount

open Electrostatics Level Challenge RaySurface RayTrace RayIntegral RayAtlas RayAngle
open JointTailCensus JointTailNamed JointMixedOwners JointMixedStar
open JointPolynomialCrowd JointMixedReached RayDirection RayReached
open JointMixedRoot JointMixedOverlap
open JointMixedAccount
open JointPolynomialPrice JointTailRoster JointWeakFloor JointTailSlice RayPartition
open JointMixedCost JointMixedDeficit
open MeasureTheory Set Filter
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {τ : ℝ}

theorem scaled (hn : 128 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (s : Sample p q 0 z) :
    (n:ℝ≥0∞) * deficit s τ ≤ 64*m + n * JointMixedCost.cost s := by
  let D := linear n
  have pos : 0 < D := lt_of_lt_of_le (by decide) (room hn).2.1
  have low : (n:ℝ≥0∞) ≤ 2*D := by exact_mod_cast (JointPolynomialPrice.range n).2.le
  apply (ENNReal.mul_le_mul_iff_right (by positivity : (D:ℝ≥0∞) ≠ 0)
    (ENNReal.natCast_ne_top D)).mp
  rw [mul_left_comm]
  apply (mul_le_mul_right (JointMixedDeficit.priced hn hp hq h s) _).trans
  rw [mul_add]
  apply (add_le_add (mul_le_mul_left low _) le_rfl).trans_eq
  unfold D
  ring

theorem compare (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (s : Sample p q 0 z) (τ : ℝ) (j : Fin n) :
    (JointMixedRoot.total s j : ℝ≥0∞) ≤ JointMixedRoot.weighted s τ j + n * deficit s τ := by
  rw [JointMixedRoot.total,Nat.cast_sum,JointMixedRoot.weighted,deficit,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  have le : (losses p q j x : ℝ≥0∞) ≤ n :=
    Nat.cast_le.mpr ((size p q j x).trans (Nat.sub_le ..))
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_left le _))
  rw [← mul_add,add_tsub_cancel_of_le (JointMixedRoot.one hp hq s τ hx),mul_one]

theorem total (hn : 128 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (s : Sample p q 0 z) (j : Fin n) :
    (JointMixedRoot.total s j : ℝ≥0∞) ≤
      JointMixedRoot.weighted s τ j + (64*m + n * JointMixedCost.cost s) :=
  (compare hp hq s τ j).trans (add_le_add le_rfl (scaled hn hp hq h s))

theorem uniform :
    ∃ C : ℕ, ∀ {n m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
      {z : Fin m → Space} {τ : ℝ}, 128 ≤ n → Function.Injective p → (∀ i, q i ≠ 0) →
      Floor p q τ → ∀ s : Sample p q 0 z,
        (n:ℝ≥0∞) * deficit s τ ≤ ↑(64*m + C*n^56 : ℕ) := by
  obtain ⟨C,cap⟩ := JointPolynomialCrowd.bounds
  refine ⟨C,?_⟩
  intro n m _ p q z τ hn hp hq h s
  apply (scaled hn hp hq h s).trans
  have bd : n * JointMixedCost.cost s ≤ C*n^56 :=
    (Nat.mul_le_mul_left n (cap hn ⟨0,hq 0⟩ s)).trans_eq (by ring)
  exact_mod_cast Nat.add_le_add_left bd (64*m)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedDiscount
