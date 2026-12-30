import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionAway

/-! # Zero-demand tests by signed centering

A free transverse tilt in the inverted coordinates has exactly zero
cost on an eigenaxis. A common quadratic coefficient costs the
absolute net charge times the axial second derivative. Centering
uses multiplication, so zero net charge needs no exceptional case.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionCenter

open Electrostatics Level JointTailCensus JointWeakFloor
open Resolution.BranchCone Resolution.BranchEigen Resolution.SplitScale Conditioned
open RayPruneProjectionAtom RayPruneProjectionForm RayPruneProjectionBudget
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n m L W : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {z : Fin m → Space} {x e v : Space} {τ : ℝ}

def center (p : Fin n → Space) (q : Fin n → ℝ) (x e v : Space) (b : ℝ) : Form :=
  ⟨-(∑ i, q i * read ⟨0,v,b⟩ x e (p i)),(∑ i, q i) • v,(∑ i, q i) * b⟩

theorem value (p : Fin n → Space) (q : Fin n → ℝ) (x e v : Space) (b : ℝ) (y : Space) :
    read (center p q x e v b) x e y =
      (∑ i, q i) * read ⟨0,v,b⟩ x e y - ∑ i, q i * read ⟨0,v,b⟩ x e (p i) := by
  unfold center
  simp only [RayPruneProjectionForm.read,linear,real_inner_smul_right]
  ring

theorem zero (p : Fin n → Space) (q : Fin n → ℝ) (x : Space)
    (perp : ⟪v,e⟫ = 0) (b : ℝ) (j : Fin n) :
    demand (center p q x e v b) p q x e j = 0 := by
  have eq : (∑ i, q i * read (center p q x e v b) x e (p i)) = 0 := by
    simp only [value,mul_sub,Finset.sum_sub_distrib]
    rw [← Finset.sum_mul]
    simp_rw [mul_left_comm (q _) (∑ i, q i)]
    rw [← Finset.mul_sum,sub_self]
  rw [demand,eq,center]
  simp [real_inner_smul_left,perp]

theorem exact (root : Equilibrium p q x) (ax : Axis p q x e)
    (perp : ⟪v,e⟫ = 0) (b : ℝ) (j : Fin n) :
    (∑ i, term (center p q x e v b) p q x e j i) =
      -((∑ i, q i) * b) * Resolution.BranchMoment.moment p q x e e := by
  have eq := identity (center p q x e v b) root ax.1 j
  rw [zero p q x perp] at eq
  obtain ⟨_,r,ev⟩ := ax
  rw [ev] at eq
  unfold center at eq ⊢
  simpa [real_inner_smul_left,real_inner_smul_right,perp] using eq

variable [NeZero n]

theorem upper (hn : 128 ≤ n) (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (floor : Floor p q τ) (s : Sample p q 0 z) (hx : x ∈ rows s)
    (pos : 0 < JointMixedRoot.weight s τ x)
    (fine : 2*L + 4*W + 94 ≤ 2^JointPolynomialCrowd.level n)
    (ax : Axis p q x e) (tr : Transverse p q x e L)
    (perp : ⟪v,e⟫ = 0) (b : ℝ) (j : Fin n) :
    |∑ i, term (center p q x e v b) p q x e j i| ≤
      |(∑ i, q i) * b| * (slope p q x / (2^W * gap p x)) := by
  have h := budget hn hp hq floor s hx pos fine ax tr (center p q x e v b) j
  rw [zero p q x perp,sub_zero,RayPruneProjectionBudget.error] at h
  unfold center at h ⊢
  simpa [real_inner_smul_left,perp] using h

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionCenter
