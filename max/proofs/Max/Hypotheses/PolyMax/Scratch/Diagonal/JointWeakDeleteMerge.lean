import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteGuard
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RaySignedPair

/-! # Replacing the same pair on every weak row

One edge transports the entire signed strength of its first label
to its second. A long edge can pass the weak test only when both
endpoint contributions of the transported strength are small.
The selected edge is independent of the start and the cone.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteMerge

open Electrostatics Conditioned Resolution.SplitScale RayShiftPivot JointWeak
open JointWeakDeletePair RaySignedPlan RaySignedPair Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
  {i j : Fin n} {δ τ : ℝ} {d : ℕ}

def edge (q : Fin n → ℝ) (i j : Fin n) : Plan n 1 :=
  ⟨fun _ => j,fun _ => i,fun _ => q i⟩

def merge (q : Fin n → ℝ) (i j : Fin n) := add q (edge q i j)

theorem zero (q : Fin n → ℝ) (ne : i ≠ j) : merge q i j i = 0 := by
  simp [merge,add,edge,ne]

theorem at_target (q : Fin n → ℝ) (ne : i ≠ j) : merge q i j j = q j + q i := by
  simp [merge,add,edge,ne.symm]

theorem net (q : Fin n → ℝ) (i j : Fin n) : ∑ a, merge q i j a = ∑ a, q a :=
  RaySignedPlan.net q _

theorem value (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (y : Space) :
    field p (merge q i j) y - field p q y = change (q i) y (p j) (p i) := by
  rw [merge,forces,Fin.sum_univ_one]
  rfl

theorem derivative (off : ∀ a, x ≠ p a) (q : Fin n → ℝ) (i j : Fin n) (v : Space) :
    fderiv ℝ (field p (merge q i j)) x v - fderiv ℝ (field p q) x v =
      response (q i) x (p j) (p i) v := by
  rw [merge,matrices off,Fin.sum_univ_one]
  rfl

variable [NeZero n]

def Cheap (p : Fin n → Space) (q : Fin n → ℝ) (i j : Fin n) (x : Space) (δ : ℝ) :=
  dist (p i) (p j) ≤ δ * gap p x ∨
    ∀ a, a = i ∨ a = j →
      |q i| ≤ 2 * δ * gap p x * slope p q x * dist x (p a)^2

theorem cheap (best : Best p q i j) (hp : Function.Injective p) (active : ∃ i, q i ≠ 0)
    (dp : 0 < δ) (one : δ ≤ 1) (tn : 0 ≤ τ) (tol : τ ≤ JointWeakDeleteGuard.cost n δ)
    (root : Equilibrium p q x) (dim : x ∈ weak p q τ d) : Cheap p q i j x δ := by
  refine or_iff_not_imp_left.mpr fun wide a ends => le_of_not_gt fun big => ?_
  obtain ⟨high,sep⟩ := JointWeakDeletePair.apart best hp root.1 ends dp one
    (le_of_not_ge wide) big
  exact JointWeakDeleteGuard.refuse (RayShiftPivot.injective hp active) root dp one tn tol
    dim high sep

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteMerge
