import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteSpine
import Max.Hypotheses.PolyMax.Resolution.BranchMoment

/-! # Transfer projections and inverted source coordinates

At a fixed observation, the scalar change is the axial derivative
with respect to transfer time, for the full physical homotopy.
The linear and quadratic measurements use the very same direction
and distances, with arbitrary signed strengths.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionAtom

open Electrostatics JointWeakDeleteMerge JointWeakDeleteSpine JointWeakDeleteTrace
open Resolution.BranchMoment NormedSpace
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e : Space}

def axial (x e y : Space) := ⟪x-y,e⟫ / dist x y ^ 3

def linear (x v y : Space) := ⟪x-y,v⟫ / dist x y ^ 2

def curve (x e y : Space) := 5 * linear x e y ^ 2 - 3 / dist x y ^ 2

def delta (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (j i : Fin n) :=
  q i * (axial x e (p j) - axial x e (p i))

def signed (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) :=
  ∑ i, q i / dist x (p i) ^ 3

theorem change (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (j i : Fin n) :
    ⟪field p (merge q i j) x - field p q x,e⟫ = delta p q x e j i := by
  rw [JointWeakDeleteMerge.value]
  simp only [RaySignedPair.change,RayEuler.force,Conditioned.WeakSite.source,
    inner_sub_left,real_inner_smul_left,delta,axial,dist_eq_norm]
  ring

theorem moving (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (j i : Fin n) (t : ℝ) :
    HasDerivAt (fun u => ⟪field p (load q (merge q i j) u) x,e⟫)
      (delta p q x e j i) t := by
  simp only [field_load,travel,inner_add_left,real_inner_smul_left,change]
  simpa using (((hasDerivAt_id' t).mul_const (delta p q x e j i)).const_add
    ⟪field p q x,e⟫)

theorem balance (root : Equilibrium p q x) (e : Space) :
    ∑ i, q i * axial x e (p i) = 0 := by
  have eq := congrArg (fun v => ⟪v,e⟫) root.2
  simp only [field,weight,sum_inner,real_inner_smul_left,inner_zero_left] at eq
  exact (Finset.sum_congr rfl (fun i _ => by unfold axial; ring)).trans eq

theorem tilt (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (e v : Space) :
    3 * (∑ i, q i * axial x e (p i) * linear x v (p i)) =
      signed p q x * ⟪v,e⟫ - ⟪v,fderiv ℝ (field p q) x e⟫ := by
  rw [← first_eq off,signed,first,Finset.sum_mul,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [linear,axial,real_inner_comm v (x-p i)]
  ring

theorem bend (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (unit : ‖e‖ = 1) :
    3 * (∑ i, q i * axial x e (p i) * curve x e (p i)) = moment p q x e e := by
  rw [Resolution.BranchMoment.axial p q x unit,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have pos := dist_pos.mpr (off i)
  rw [curve,linear,axial,NormedSpace.normalize,real_inner_smul_left,← dist_eq_norm]
  field_simp
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionAtom
