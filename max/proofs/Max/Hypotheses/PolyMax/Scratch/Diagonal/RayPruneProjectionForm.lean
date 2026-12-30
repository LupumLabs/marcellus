import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionAtom

/-! # Exact spatial identities for projected transfer changes

An affine measurement in the inverted coordinates, with one extra
quadratic axial coordinate, gives a quartic spatial test. With the
quadratic coefficient zero the test instead gives a sphere or plane.
All signed identities hold without dividing by net charge.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionForm

open Electrostatics RayPruneProjectionAtom
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x e y : Space}

structure Form where
  c : ℝ
  v : Space
  b : ℝ

def read (A : Form) (x e y : Space) := A.c + linear x A.v y + A.b * curve x e y

def cleared (A : Form) (x e y : Space) :=
  A.c * dist x y ^ 4 + ⟪x-y,A.v⟫ * dist x y ^ 2 +
    A.b * (5 * ⟪x-y,e⟫ ^ 2 - 3 * dist x y ^ 2)

def term (A : Form) (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (j i : Fin n) :=
  3 * delta p q x e j i * read A x e (p i)

def demand (A : Form) (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (j : Fin n) :=
  3 * axial x e (p j) * (∑ i, q i * read A x e (p i)) - signed p q x * ⟪A.v,e⟫

theorem quartic (A : Form) (off : x ≠ y) (e : Space) :
    read A x e y * dist x y ^ 4 = cleared A x e y := by
  have pos := dist_pos.mpr off
  unfold read cleared curve linear
  field_simp

theorem round (v : Space) (c : ℝ) (off : x ≠ y) (e : Space) :
    read ⟨c,v,0⟩ x e y * dist x y ^ 2 = c * dist x y ^ 2 + ⟪x-y,v⟫ := by
  have pos := dist_pos.mpr off
  simp only [read,linear,zero_mul,add_zero]
  field_simp

theorem evaluate (A : Form) (root : Equilibrium p q x) (unit : ‖e‖ = 1) :
    3 * (∑ i, q i * axial x e (p i) * read A x e (p i)) =
      signed p q x * ⟪A.v,e⟫ - ⟪A.v,fderiv ℝ (field p q) x e⟫ +
        A.b * Resolution.BranchMoment.moment p q x e e := by
  rw [← tilt root.1,← bend root.1 q unit]
  have split (i : Fin n) :
      q i * axial x e (p i) * read A x e (p i) =
        q i * axial x e (p i) * A.c + q i * axial x e (p i) * linear x A.v (p i) +
          A.b * (q i * axial x e (p i) * curve x e (p i)) := by unfold read; ring
  simp only [split,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [← Finset.sum_mul,balance root e]
  ring

theorem identity (A : Form) (root : Equilibrium p q x) (unit : ‖e‖ = 1) (j : Fin n) :
    (∑ i, term A p q x e j i) - demand A p q x e j =
      ⟪A.v,fderiv ℝ (field p q) x e⟫ - A.b * Resolution.BranchMoment.moment p q x e e := by
  have split (i : Fin n) :
      term A p q x e j i =
        3 * axial x e (p j) * (q i * read A x e (p i)) -
          3 * (q i * axial x e (p i) * read A x e (p i)) := by unfold term delta; ring
  simp only [split,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [evaluate A root unit,demand]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionForm
