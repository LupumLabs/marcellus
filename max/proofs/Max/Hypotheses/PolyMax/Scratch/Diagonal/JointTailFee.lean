import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailSlice

/-! # Almost half of an exponential sample remains as actual angular mass

The two polynomial fees cover resolved positions and positions charged
to any arriving start's exceptional set. The fixed factor in the final
lower bound can be chosen arbitrarily close to one half.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailFee

open Electrostatics Level RayIntegral JointWeakFloor JointWeakUse
open JointBitBudget JointTailSlice JointTailCensus
open Set Filter MeasureTheory
open scoped ENNReal Classical

set_option autoImplicit false
noncomputable section

variable {n m d k r : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {τ : ℝ} {z : Fin m → Space}

def loss (n d : ℕ) := n + 2 * (JointDepth.budget n d + JointWeakArea.budget n d)

theorem compare (d : ℕ) : loss n d ≤ 5 * JointWeakArea.budget n d := by
  have pos := NeZero.pos n
  have nn : n ≤ n^30 := by simpa using Nat.pow_le_pow_right pos (show 1 ≤ 30 by decide)
  have a : n ≤ JointDepth.budget n d := by
    apply nn.trans
    exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^168)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have h : JointDepth.budget n d ≤ JointWeakArea.budget n d := by
    unfold JointWeakArea.budget
    apply le_trans _ (Nat.le_mul_of_pos_left _ (Fintype.card_pos (α := JointWeakEntry.Tag n)))
    unfold JointWeakPrice.budget JointDepth.budget
    gcongr <;> norm_num
  unfold loss
  omega

theorem reserve (hk : 0 < k) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], (r+1) * loss n (depth n k) < 2^(n/k) := by
  filter_upwards [affordable hk ((r+1)*5)] with n cheap inst
  rw [mul_assoc] at cheap
  exact (Nat.mul_le_mul_left _ (compare _)).trans_lt cheap.2

theorem total (hn : 2 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (s : Sample p q 0 z) (d : ℕ) :
    (m : ℝ≥0∞) ≤ loss n d + 2 * unpaid s τ d := by
  obtain ⟨eq,cap⟩ := JointTailSlice.split hn hp hq h s d
  have le := (JointCoulomb.actual hp hq s d).2
  rw [eq] at le
  apply le.trans
  unfold loss
  push_cast
  calc
    _ ≤ (n:ℝ≥0∞) + 2 * (JointDepth.budget n d + (unpaid s τ d +
        JointWeakArea.budget n d)) := by gcongr
    _ = _ := by ring

theorem lower (hn : 2 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (h : Floor p q τ) (s : Sample p q 0 z) (high : (r+1) * loss n d < m) :
    (r:ℝ≥0∞) * m < 2 * (r+1 : ℝ≥0∞) * unpaid s τ d := by
  have small : (r+1 : ℝ≥0∞) * loss n d < m := by exact_mod_cast high
  have le := mul_le_mul_right (total hn hp hq h s d) (r+1 : ℝ≥0∞)
  by_contra! deny
  apply (lt_irrefl ((r+1 : ℝ≥0∞)*m))
  calc
    _ ≤ _ := le
    _ = (r+1 : ℝ≥0∞) * loss n d + 2 * (r+1 : ℝ≥0∞) * unpaid s τ d := by ring
    _ ≤ (r+1 : ℝ≥0∞) * loss n d + r*m := add_le_add le_rfl deny
    _ < (m:ℝ≥0∞) + r*m := by
      rw [add_comm,add_comm (m:ℝ≥0∞)]
      exact ENNReal.add_lt_add_left (by finiteness) small
    _ = _ := by ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailFee
