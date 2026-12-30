import Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetShellLine
import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptivePower

/-! # Signed projected moments are the actual reduced Taylor coefficients

At scale R the order 2j+1 coefficient is R times the jth power sum on
the scaled nodes R²/d², with a universal alternating factor of absolute
value at least one. Every even coefficient vanishes. Before passing to
the inverse chart this is an identity for any planar signed family.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetShellMoment

open Electrostatics Finset BranchJetShell BranchJetShellLine BranchChartLine
open HeightAdaptiveOrder HeightAdaptiveAxial HeightAdaptivePower SplitScale
open Filter Topology
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n L M : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e : Space}

def factor (j : ℕ) := -((2*j:ℕ)+2:ℝ) * poly (2*j+2) 0

def moment (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (R : ℝ) (j : ℕ) :=
  ∑ a ∈ support p q x, mass p q x a * (a*R^2)^j

theorem step (j : ℕ) : factor (j+1) = -((2*j:ℕ)+3:ℝ) / ((2*j:ℕ)+2:ℝ) * factor j := by
  have eq := poly.eq_3 0 (2*j+2)
  rw [factor,factor,show 2*(j+1)+2 = 2*j+2+2 by omega,eq]
  push_cast
  field_simp
  ring

theorem gain (j : ℕ) : 1 ≤ |factor j| := by
  induction j with
  | zero => norm_num [factor,poly]
  | succ j h =>
    rw [step,abs_mul,abs_div,abs_neg,abs_of_pos (by positivity),abs_of_pos (by positivity)]
    exact one_le_mul_of_one_le_of_one_le (by rw [le_div_iff₀ (by positivity)]; linarith) h

theorem odd_poly (j : ℕ) : poly (2*j+1) 0 = 0 := by
  induction j with
  | zero => norm_num [poly]
  | succ j h =>
    rw [show 2*(j+1)+1 = 2*j+1+2 by omega,poly,h]
    ring

theorem ortho (plane : Planar p x e) (i : Fin n) : ⟪direction p x i,e⟫ = 0 := by
  rw [direction,NormedSpace.normalize,real_inner_smul_left,real_inner_comm,plane,mul_zero]

theorem even (off : ∀ i, x ≠ p i) (one : ‖e‖ = 1) (plane : Planar p x e)
    (q : Fin n → ℝ) (R : ℝ) (j : ℕ) : coefficient p q x R (2*j) e = 0 := by
  rw [angular off one,HeightAdaptiveExtract.radial]
  simp [ortho plane,odd_poly]

theorem odd (off : ∀ i, x ≠ p i) (one : ‖e‖ = 1) (plane : Planar p x e)
    (q : Fin n → ℝ) (R : ℝ) (j : ℕ) :
    coefficient p q x R (2*j+1) e = factor j * (R * moment p q x R j) := by
  rw [angular off one,HeightAdaptiveExtract.radial,moment,
    ← gather p q x (fun a => (a*R^2)^j),mul_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [ortho plane,HeightAdaptivePower.weight,Electrostatics.weight,node,factor]
  simp only [pow_add,pow_mul,mul_pow,inv_pow,div_eq_mul_inv]
  push_cast
  ring

theorem reduced [NeZero n] (C : Param p q x e L M) (plane : Planar p x e)
    (balance : Balanced p q x) (R : ℝ) (k : ℕ) :
    R^k / (k.factorial:ℝ) * iteratedDeriv k (residual C) 0 = coefficient p q x R k e := by
  have eq : residual C =ᶠ[𝓝 0] curve p q x e := by
    have rp : 0 < radius p x M := div_pos (reach_pos C.root.1 M) (by norm_num)
    filter_upwards [Metric.closedBall_mem_nhds 0 rp] with t ht
    have near : |t| ≤ radius p x M := by simpa [Real.norm_eq_abs] using ht
    rw [BranchChartLine.residual,point C plane balance near,curve,real_inner_comm]
  rw [coefficient,eq.iteratedDeriv_eq]

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.BranchJetShellMoment
