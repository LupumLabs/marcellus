import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirMass
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneProjectionForm

/-! # Forty fixed observations for all sender projections

Four scalar features record the weighted affine unit force. Ten
features give arbitrary quadratics in the inverted displacement.
Their products test all projected terms simultaneously, even if
the receiving site, axis and quadratic change from sender to sender.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirForm

open Electrostatics RayPruneProjectionAtom RayPruneProjectionForm RayPruneReservoirMass
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x y : Space}

abbrev Quad := Unit ⊕ Fin 3 ⊕ Fin 6
abbrev Base := Unit ⊕ Fin 3
abbrev Keys := Base × Quad

theorem count : Fintype.card Keys = 40 := by simp [Keys,Base,Quad]

def u (x y : Space) (a : Fin 3) := (x-y) a / dist x y ^ 2

def form (x y : Space) : Quad → ℝ :=
  let t := u x y
  Sum.elim (fun _ => 1) (Sum.elim t
    ![t 0 ^ 2,t 1 ^ 2,t 2 ^ 2,t 0 * t 1,t 0 * t 2,t 1 * t 2])

def measure (A : Form) (e : Space) : Quad → ℝ :=
  Sum.elim (fun _ => A.c) (Sum.elim (fun a => A.v a)
    ![A.b * (5 * e 0 ^ 2 - 3),A.b * (5 * e 1 ^ 2 - 3),A.b * (5 * e 2 ^ 2 - 3),
      10 * A.b * e 0 * e 1,10 * A.b * e 0 * e 2,10 * A.b * e 1 * e 2])

theorem coord (a b : Space) : ⟪a,b⟫ = b 0 * a 0 + b 1 * a 1 + b 2 * a 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_three]

theorem lin (x y v : Space) :
    linear x v y = v 0 * u x y 0 + v 1 * u x y 1 + v 2 * u x y 2 := by
  rw [linear,coord]
  unfold u
  ring

theorem trace (off : x ≠ y) :
    1 / dist x y ^ 2 = u x y 0 ^ 2 + u x y 1 ^ 2 + u x y 2 ^ 2 := by
  have live := dist_pos.mpr off
  have id := (coord (x-y) (x-y)).symm.trans (real_inner_self_eq_norm_sq _)
  rw [← dist_eq_norm] at id
  unfold u
  field_simp
  linear_combination -id

theorem quadratic (off : x ≠ y) (A : Form) (e : Space) :
    ∑ r, measure A e r * form x y r = read A x e y := by
  have id : 3 / dist x y ^ 2 = 3 * (u x y 0 ^ 2 + u x y 1 ^ 2 + u x y 2 ^ 2) := by
    rw [← trace off]
    ring
  simp [Fintype.sum_sum_type,Fin.sum_univ_three,Fin.sum_univ_six,measure,form,
    RayPruneProjectionForm.read,curve,lin,id]
  ring

def first (x y : Space) (q : ℝ) : Base → ℝ :=
  Sum.elim (fun _ => q) fun a => q * ((x-y) a / dist x y ^ 3)

def view (x e z : Space) : Base → ℝ :=
  Sum.elim (fun _ => 3 * axial x e z) fun a => -3 * e a

theorem changed (p : Fin n → Space) (q : Fin n → ℝ) (x e : Space) (j i : Fin n) :
    ∑ a, view x e (p j) a * first x (p i) (q i) a = 3 * delta p q x e j i := by
  simp [Fintype.sum_sum_type,Fin.sum_univ_three,view,first,delta,axial,coord]
  ring

def table (p : Fin n → Space) (q : Fin n → ℝ) (x : Space) (i : Fin n) (r : Keys) :=
  first x (p i) (q i) r.1 * form x (p i) r.2

theorem terms (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) (A : Form) (e : Space) (j : Fin n) :
    Test (table p q x) (term A p q x e j) := by
  refine ⟨fun r => view x e (p j) r.1 * measure A e r.2,fun i => ?_⟩
  rw [Fintype.sum_prod_type,term,← changed,← quadratic (off i),Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [table]
  ring

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneReservoirForm
