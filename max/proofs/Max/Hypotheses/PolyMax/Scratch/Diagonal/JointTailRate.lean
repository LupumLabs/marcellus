import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailScale
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailPrice

/-! # The fraction paid by regular excursions at the original depth

D is the depth already used in the angular criterion. At any fixed
exponential rate, eventually the physical class of long excursions
from nonflat starts in the source bands has charge at most 17m/D.
The same upper bound holds for the larger measured debit. No
direction, label, sign or terminal position is resampled.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailRate

open Level JointWeakFloor JointTailSlice JointTailTrace JointTailGrid
open JointTailDebit JointTailPrice JointTailScale JointBitBudget RayShiftMixedRate
open Set Filter MeasureTheory
open JointTailScale renaming scale → steps
open scoped ENNReal

set_option autoImplicit false
noncomputable section

variable {n k b m : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {τ C : ℝ}

omit [NeZero n] in
theorem grid (ok : Fits n k b) (big : 2^(n/k) ≤ m) :
    (2:ℝ≥0∞)^steps n k * (bill n (steps n k) (steps n k) : ℝ≥0∞) ≤ m := by
  have h := ok.spatial.trans big
  unfold depth at h
  exact_mod_cast h

theorem price (ok : Fits n k b) (big : 2^(n/k) ≤ m) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (s : Sample p q 0 z) (τ : ℝ) :
    (depth n k : ℝ≥0∞) * amount s τ (depth n k) (steps n k) (steps n k) ≤ 17*m := by
  have eq : (depth n k : ℝ≥0∞) = 2^steps n k := by simp [steps,depth]
  rw [eq]
  apply (JointTailPrice.total hp hq s τ _ _ ok.room).trans
  exact (add_le_add le_rfl (grid ok big)).trans_eq (by ring)

theorem long (ok : Fits n k b) (big : 2^(n/k) ≤ m) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (h : Floor p q τ) (bounds : Bounds C) (fee : C ≤ 2^b)
    (s : Sample p q 0 z) :
    (depth n k : ℝ≥0∞) * RayApart.charge p q
      (JointTailLong.long s τ (depth n k) (steps n k) (steps n k)) ≤ 17*m := by
  have sub := JointTailLong.sub hp hq h bounds fee ok.activate s
  exact (mul_le_mul_right (RayApart.mono p q sub) _).trans (price ok big hp hq s τ)

def remainder (s : Sample p q 0 z) (τ : ℝ) (k : ℕ) :=
  due s τ (depth n k) (steps n k) (steps n k)

theorem balance (ok : Fits n k b) (big : 2^(n/k) ≤ m) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (h : Floor p q τ) (s : Sample p q 0 z) :
    (depth n k : ℝ≥0∞) * m ≤ 35*m + 2*depth n k*remainder s τ k := by
  let D := depth n k
  let t := steps n k
  have cost : (D:ℝ≥0∞) * JointTailFee.loss n D ≤ m := by exact_mod_cast ok.early.trans big
  have cap := JointTailFee.total ok.positive hp hq h s D
  rw [JointTailPrice.split hp hq s τ D t t] at cap
  calc
    _ ≤ _ := mul_le_mul_right cap (D:ℝ≥0∞)
    _ = (D:ℝ≥0∞) * JointTailFee.loss n D + 2 * (D * amount s τ D t t) +
        2 * D * remainder s τ k := by
      unfold remainder D t
      ring
    _ ≤ (m:ℝ≥0∞) + 2 * (17*m) + 2 * D * remainder s τ k :=
      add_le_add (add_le_add cost (mul_le_mul_right (price ok big hp hq s τ) 2)) le_rfl
    _ = _ := by unfold D; ring

theorem affordable (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], ∀ m ≥ 2^(n/k),
      ∀ (p : Fin n → Space) (q : Fin n → ℝ) (z : Fin m → Space) (τ : ℝ),
        Function.Injective p → (∀ i, q i ≠ 0) → Floor p q τ → ∀ s : Sample p q 0 z,
          (depth n k : ℝ≥0∞) * RayApart.charge p q
            (JointTailLong.long s τ (depth n k) (steps n k) (steps n k)) ≤ 17*m ∧
          (depth n k : ℝ≥0∞) * m ≤ 35*m + 2*depth n k*remainder s τ k := by
  obtain ⟨C,bounds⟩ := RayShiftMixedRate.universal
  obtain ⟨b,fee⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
  filter_upwards [afford hk b] with n ok inst m big _ _ _ _ hp hq h s
  exact ⟨long ok big hp hq h bounds fee.le s,balance ok big hp hq h s⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailRate
