import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveKernel

/-! # One angular majorant for all Taylor orders

The sign convention is Aₖ(z) = (−1)ᵏ Pₖ(z) for the Legendre polynomial
Pₖ. Moving in the positive direction of the unit test vector therefore
uses the argument z = ⟪u,e⟫. The crude coefficient bound grows as 8ᵏ.
Only the separation scale needs to pay its binary logarithm.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveOrder

open HeightAdaptiveKernel
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

def poly : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, z => -z
  | k+2, z => -((2*(k:ℝ)+3)*(z*poly (k+1) z) + (k+1:ℝ)*poly k z) / (k+2:ℝ)

private theorem bound (k : ℕ) (a b : ℝ) :
    |-((2*(k:ℝ)+3)*a + (k+1:ℝ)*b) / (k+2:ℝ)| ≤ 2*|a| + |b| := by
  rw [abs_div,abs_neg,abs_of_pos (show 0 < (k:ℝ)+2 by positivity),
    div_le_iff₀ (by positivity)]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_pos (show 0 < 2*(k:ℝ)+3 by positivity),
    abs_of_pos (show 0 < (k:ℝ)+1 by positivity)]
  linarith only [abs_nonneg a,abs_nonneg b]

theorem size {z : ℝ} (small : |z| ≤ 1) (k : ℕ) : |poly k z| ≤ 8^k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [poly]
  | one => rw [poly,abs_neg,pow_one]; linarith
  | more k h g =>
    rw [poly]
    apply (bound k ..).trans
    rw [abs_mul,pow_succ,pow_succ]
    rw [pow_succ] at g
    linarith only [g,h,mul_le_of_le_one_left (abs_nonneg (poly (k+1) z)) small,
      show 0 ≤ (8:ℝ)^k by positivity]

theorem change {z w : ℝ} (a : |z| ≤ 1) (b : |w| ≤ 1) (k : ℕ) :
    |poly k z - poly k w| ≤ 8^k*|z-w| := by
  induction k using Nat.twoStepInduction with
  | zero => simp [poly]
  | one =>
    rw [poly,poly,neg_sub_neg,abs_sub_comm w z,pow_one]
    linarith only [abs_nonneg (z-w)]
  | more k h g =>
    rw [poly,poly]
    let d := z*poly (k+1) z - w*poly (k+1) w
    have mix : |d| ≤ 2*8^(k+1)*|z-w| := by
      rw [show d = z*(poly (k+1) z - poly (k+1) w) + (z-w)*poly (k+1) w by unfold d; ring]
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_mul]
      linarith only [g,mul_le_of_le_one_left (abs_nonneg (poly (k+1) z - poly (k+1) w)) a,
        mul_le_mul_of_nonneg_left (size b (k+1)) (abs_nonneg (z-w))]
    apply le_trans _ ((bound k d (poly k z - poly k w)).trans ?_)
    · exact le_of_eq (congrArg abs (by unfold d; ring))
    rw [pow_succ,pow_succ]
    rw [pow_succ] at mix
    linarith only [mix,h,show 0 ≤ (8:ℝ)^k * |z-w| by positivity]

def kernel (d : ℕ) (e : Space) : Kernel :=
  fun t u => t^d * poly (d+2) ⟪u,e⟫

theorem control {d : ℕ} {e : Space} (pos : 1 ≤ d) (unit : ‖e‖ = 1) :
    Control (kernel d e) ((d:ℝ)*8^(d+2)) := by
  have small (u : Space) (one : ‖u‖ = 1) : |⟪u,e⟫| ≤ 1 := by
    simpa only [one,unit,one_mul] using abs_real_inner_le_norm u e
  have lipschitz (u v) (a : ‖u‖ = 1) (b : ‖v‖ = 1) :
      |poly (d+2) ⟪u,e⟫ - poly (d+2) ⟪v,e⟫| ≤ 8^(d+2) * ‖u-v‖ := by
    apply (change (small u a) (small v b) _).trans
    rw [← inner_sub_left]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm ..).trans_eq
      (by rw [unit,mul_one])) (by positivity)
  have h := power pos (by positivity : 0 ≤ (8:ℝ)^(d+2))
    (by positivity : 0 ≤ (8:ℝ)^(d+2)) (P := fun u => poly (d+2) ⟪u,e⟫)
    (fun u a => size (small u a) _) lipschitz
  rwa [max_eq_left (le_mul_of_one_le_left (by positivity) (by exact_mod_cast pos))] at h

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveOrder
