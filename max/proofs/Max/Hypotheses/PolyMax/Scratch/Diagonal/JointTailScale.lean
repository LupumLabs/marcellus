import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailGrid
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailFee

/-! # At the original depth the material costs one inverse depth each

Put t = floor(n/(8k)) and D = 2^t. Pay t bits each for transverse
gain and for the angle. At exponential sample size the full spatial
grid, and separately the earlier two budgets, cost at most m/D each.
The bounds hold for any fixed positive k.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailScale

open Electrostatics JointTailChord JointTailGrid JointBitBudget JointTailCensus JointTailFee
open Filter

set_option autoImplicit false
noncomputable section

variable {n m k b t : ℕ}

def scale (n k : ℕ) := n/(8*k)

theorem price (pos : 0 < n) (le : t ≤ n) :
    bill n t t ≤ 2^130 * n^3 * 2^(6*t) := by
  have bound : 2 * (bits t t + 6) + 55 ≤ 128 * n := by unfold bits; omega
  unfold bill RayClusterGrid.cost
  rw [show 3 * (bits t t + 6 + 29) = 6*t+120 by unfold bits; omega,pow_add]
  apply le_trans (Nat.mul_le_mul_right 2
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ bound)))
  exact le_of_eq (by ring)

theorem size (hk : 0 < k) (n : ℕ) : 8*scale n k ≤ n/k := by
  apply (Nat.le_div_iff_mul_le hk).mpr
  rw [mul_assoc,mul_left_comm]
  exact Nat.div_mul_le_self _ _

theorem discount (hk : 0 < k) (c r : ℕ) :
    ∀ᶠ n : ℕ in atTop, depth n k * (c*n^r*2^(6*scale n k)) ≤ 2^(n/k) := by
  filter_upwards [SignSpread.Rate.poly c (8*k) r (by omega)] with n good
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ good)).trans
  change 2^scale n k * (2^scale n k * 2^(6*scale n k)) ≤ 2^(n/k)
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := size hk n; omega)

structure Fits (n k b : ℕ) : Prop where
  positive : 2 ≤ n
  room : 3 ≤ scale n k
  activate : 2 * bits (scale n k) (scale n k)+b+38 ≤ depth n k
  spatial : depth n k * bill n (scale n k) (scale n k) ≤ 2^(n/k)
  early : depth n k * loss n (depth n k) ≤ 2^(n/k)

theorem afford (hk : 0 < k) (b : ℕ) :
    ∀ᶠ n : ℕ in atTop, Fits n k b := by
  have pos : 0 < 8*k := by omega
  filter_upwards [eventually_ge_atTop (3*(8*k)),discount hk (2^130) 3,
    discount hk (5*2^225) 49,SignSpread.Rate.poly (b+52) (8*k) 1 pos]
    with n large grid old bound
  have hn : 2 ≤ n := by omega
  letI : NeZero n := ⟨by omega⟩
  have le : scale n k ≤ n := Nat.div_le_self _ _
  refine ⟨hn,(Nat.le_div_iff_mul_le pos).mpr large,?_,?_,?_⟩
  · rw [pow_one] at bound
    apply le_trans _ bound
    unfold bits
    nlinarith
  · exact (Nat.mul_le_mul_left _ (price (by omega) le)).trans grid
  have low := (JointTailFee.compare (n := n) (depth n k)).trans
    (Nat.mul_le_mul_left _ (JointTailCensus.polynomial (n := n) (by omega) (scale n k)))
  apply (Nat.mul_le_mul_left _ low).trans
  simpa only [mul_assoc] using old

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointTailScale
