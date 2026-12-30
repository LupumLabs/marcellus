import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionForm
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionWeight

/-! # Simultaneous geometric bounds for all receivers

The transverse part of the spatial coefficient costs exactly zero
on an eigenaxis. The error on the axial and quadratic coefficients
uses the available depth on one named row. This estimate retains
all original sources, including the receiving label itself.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionBudget

open Electrostatics Level JointTailCensus JointWeakFloor
open Resolution.SplitScale Resolution.BranchCone Resolution.BranchEigen
open Resolution.BranchMoment Conditioned RayPruneProjectionWeight RayPruneProjectionForm
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n m L W : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {x e : Space} {τ : ℝ}

def error (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (L W : ℕ) (A : Form) :=
  |⟪A.v,e⟫| * (slope p q x / (4*2^(L+2*W+31))) +
    |A.b| * (slope p q x / (2^W * gap p x))

omit [NeZero n] in
theorem eigen (ax : Axis p q x e) (v : Space) :
    |⟪v,fderiv ℝ (field p q) x e⟫| = |⟪v,e⟫| * ‖fderiv ℝ (field p q) x e‖ := by
  obtain ⟨unit,r,eq⟩ := ax
  rw [eq,real_inner_smul_right,abs_mul,norm_smul,Real.norm_eq_abs,unit,mul_one,mul_comm]

theorem budget (hn : 128 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (floor : Floor p q τ) (s : Sample p q 0 z) (hx : x ∈ rows s)
    (pos : 0 < JointMixedRoot.weight s τ x)
    (fine : 2*L + 4*W + 94 ≤ 2^JointPolynomialCrowd.level n)
    (ax : Axis p q x e) (tr : Transverse p q x e L) (A : Form) (j : Fin n) :
    |(∑ i, term A p q x e j i) - demand A p q x e j| ≤ error p q x e L W A := by
  obtain ⟨weak,low⟩ := (crowded hn hp hq floor s hx pos fine).2 e ax tr
  have root := (JointTailCensus.regular s x hx).1
  have gp := gap_pos root.1
  rw [identity A root ax.1]
  refine (abs_sub _ _).trans ?_
  rw [eigen ax,abs_mul,error]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact weak.2.le
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [le_div_iff₀ (by positivity),mul_comm,mul_assoc]
  exact low.le

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionBudget
