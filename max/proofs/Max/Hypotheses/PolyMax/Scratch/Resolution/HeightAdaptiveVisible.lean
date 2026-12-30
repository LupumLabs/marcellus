import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveAxial
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveKernelTest

/-! # Arbitrary-order physical visibility implies the short-band test

For an order m between 2 and r, observe the mth Taylor coefficient
of the longitudinal field along any unit direction. Multiplication by
gap^(m−1) gives the units of the unsigned slope. A threshold of 2^−K
relative to that slope costs at most K+5r+13 in the separation scale.
The order and the direction are allowed to vary across the population.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveVisible

open Electrostatics Conditioned SplitScale BranchSpectrum HeightAdaptiveKernel
open HeightAdaptiveAxial HeightAdaptiveOrder HeightAnnulusCover

set_option autoImplicit false
noncomputable section

variable {n r d K L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ} {x e : Space}

/-- Derivative detection uses the field Taylor factor m! for m=d+1. -/
def High (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (r K : ℕ) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ d+1 ≤ r ∧ ∃ e : Space, ‖e‖ = 1 ∧
    ((d+1).factorial : ℝ) * slope p q x ≤
      2^K * gap p x ^ d * |iteratedDeriv (d+1) (curve p q x e) 0|

def level (r K : ℕ) := K + (5*r+3) + 10

def Visible (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (r K : ℕ) : Prop :=
  ¬ Flat p q x (level r K) ∨ High p q x r K

omit [NeZero n] in
theorem allowance (order : d+1 ≤ r) :
    (d:ℝ)*8^(d+2)*(d+2:ℝ) ≤ 2^(5*r+3) := by
  have a : (d:ℝ) ≤ 2^d := by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
  have b : (d:ℝ)+2 ≤ 2^(d+2) := by exact_mod_cast (Nat.lt_two_pow_self (n := d+2)).le
  apply (mul_le_mul (mul_le_mul_of_nonneg_right a (by positivity : (0:ℝ) ≤ 8^(d+2))) b
    (by positivity) (by positivity)).trans
  rw [show (8:ℝ) = 2^3 by norm_num,← pow_mul,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem quantity (off : ∀ i, x ≠ p i) (unit : ‖e‖ = 1) (q : Fin n → ℝ) (d : ℕ) :
    gap p x ^ d * |iteratedDeriv (d+1) (curve p q x e) 0| =
      ((d+1).factorial : ℝ) * ((d+2:ℝ) * |response p q x (HeightAdaptiveOrder.kernel d e)|) := by
  have h := congrArg abs (identity off unit q d)
  rw [abs_mul,abs_of_pos (pow_pos (gap_pos off) _),abs_mul,abs_neg,
    abs_of_nonneg (show (0:ℝ) ≤ (d+2).factorial by positivity),Nat.factorial_succ (d+1)] at h
  rw [h]
  push_cast
  ring

theorem detect (off : ∀ i, x ≠ p i) (high : High p q x r K) :
    Detected p q x (K+(5*r+3)) := by
  obtain ⟨d,pos,order,e,unit,hi⟩ := high
  have dp : 0 < (d:ℝ) := by exact_mod_cast pos
  let F := HeightAdaptiveOrder.kernel d e
  refine ⟨_,F,by exact mul_pos dp (by positivity : (0:ℝ) < 8^(d+2)),control pos unit,?_⟩
  have low : slope p q x ≤ 2^K * ((d+2:ℝ) * |response p q x F|) := by
    rw [mul_assoc,quantity off unit q d,← mul_assoc,mul_comm ((2:ℝ)^K),mul_assoc] at hi
    exact le_of_mul_le_mul_left hi (by positivity)
  apply (mul_le_mul_of_nonneg_left low (by positivity : (0:ℝ) ≤ (d:ℝ)*8^(d+2))).trans
  rw [pow_add _ K]
  have ub := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (allowance order)
    (by positivity : (0:ℝ) ≤ 2^K)) (abs_nonneg (response p q x F))
  apply le_trans _ ub
  exact le_of_eq (by ring)

theorem test (live : ∃ i, q i ≠ 0) (root : Equilibrium p q x) (h : Visible p q x r K) :
    Test p q (level r K) x :=
  HeightAdaptiveKernelTest.test live root (h.imp_right (detect root.1)) le_rfl

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveVisible
