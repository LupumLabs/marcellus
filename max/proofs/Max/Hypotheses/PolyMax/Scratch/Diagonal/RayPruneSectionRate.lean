import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionDebit

/-! # The angular balance after the annular crossings

The extra spherical faces fit in the original grid allowance. At the
same depth, the coefficient of the sample size in the scaled remainder
estimate increases from 35 to 37. All residual positions are from the
original measured set of arrivals.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionRate

open Level JointWeakFloor JointTailScale JointBitBudget RayPruneSectionDebit
open JointTailScale renaming scale → steps
open Filter
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n k b m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {τ : ℝ}

theorem cheap (n L K : ℕ) : 4*n^2 ≤ JointTailGrid.bill n L K := by
  unfold JointTailGrid.bill RayClusterGrid.cost
  exact ((Nat.le_mul_of_pos_right _ (by omega)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))).trans (Nat.le_mul_of_pos_right _ (by decide))

def remainder (s : Sample p q 0 z) (τ : ℝ) (k : ℕ) :=
  RayApart.charge p q (rest s τ (depth n k) (steps n k) (steps n k))

theorem balance (ok : Fits n k b) (big : 2^(n/k) ≤ m) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (h : Floor p q τ) (s : Sample p q 0 z) :
    (depth n k : ℝ≥0∞) * m ≤ 37*m + 2*depth n k*remainder s τ k := by
  let D := depth n k
  let t := steps n k
  have cap := JointTailRate.balance ok big hp hq h s
  obtain ⟨split,small⟩ := debit hp hq s τ D t t
  rw [JointTailRate.remainder,split] at cap
  have pay : (D:ℝ≥0∞)*RayApart.charge p q (paid s τ D t t) ≤ m := by
    apply (mul_le_mul_right small _).trans
    exact_mod_cast (Nat.mul_le_mul_left D (cheap n t t)).trans (ok.spatial.trans big)
  calc
    _ ≤ _ := cap
    _ = 35*m + 2*(D*RayApart.charge p q (paid s τ D t t)) + 2*D*remainder s τ k := by
      unfold D t remainder
      ring
    _ ≤ 35*m + 2*(m:ℝ≥0∞) + 2*D*remainder s τ k :=
      add_le_add (add_le_add le_rfl (mul_le_mul_right pay 2)) le_rfl
    _ = _ := by unfold D; ring

theorem affordable (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ m ≥ 2^(n/k),
      ∀ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin m → Space) (τ : ℝ),
        Function.Injective p → (∀ i, q i ≠ 0) → Floor p q τ → ∀ s : Sample p q 0 z,
          (depth n k : ℝ≥0∞) * m ≤ 37*m + 2*depth n k*remainder s τ k := by
  filter_upwards [afford hk 0] with n ok inst m big _ _ _ _ hp hq h s
  exact balance ok big hp hq h s

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneSectionRate
