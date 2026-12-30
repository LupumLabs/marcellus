import Max.Hypotheses.PolyMax.Scratch.Diagonal.Cayley
import Max.Hypotheses.PolyMax.Scratch.Diagonal.Approximate

/-! # The three-dimensional determinant with separated radial coefficients

The coefficient of each outer product is the only place where an
approximation is used. The mean term, displacements and determinant
are evaluated exactly. A list of at most d shifts per site gives an
explicit cubic bound in the total number of scalar terms.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.Coordinates

open Finset Electrostatics Separation Secant Cayley
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section

abbrev Index := Fin 3
abbrev Mat := Matrix Index Index ℝ

def entry (c : ℝ → ℝ → ℝ) (a b : Space) (i j : Index) :=
  (if i = j then 1 else 0) * mean ‖a‖ ‖b‖ - c ‖a‖ ‖b‖ * ((a+b) i * (a+b) j)

variable {I : Type*} [Fintype I]

def assemble (p : I → Space) (q : I → ℝ) (c : I → ℝ → ℝ → ℝ) (x y : Space) : Mat :=
  Matrix.of fun i j => ∑ t, q t * entry (c t) (x-p t) (y-p t) i j

theorem true_det (p : I → Space) (q : I → ℝ) (x y : Space) :
    (assemble p q (fun _ => slope) x y).det = (B p q x y).det := by
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have eq : assemble p q (fun _ => slope) x y =
      LinearMap.toMatrix e e (B p q x y).toLinearMap := by
    ext i j
    have coord : LinearMap.toMatrix e e (B p q x y).toLinearMap i j =
        ⟪B p q x y (EuclideanSpace.single j 1),EuclideanSpace.single i 1⟫ := by
      simp [e,LinearMap.toMatrix_apply,EuclideanSpace.inner_single_right]
    rw [assemble,Matrix.of_apply,coord,B,_root_.sum_apply,sum_inner]
    refine sum_congr rfl fun t _ => ?_
    rw [smul_apply,action,real_inner_smul_left,inner_sub_left,
      real_inner_smul_left,real_inner_smul_left]
    simp only [entry,EuclideanSpace.inner_single_right,PiLp.single_apply,
      conj_trivial,one_mul]
    ring
  rw [eq,LinearMap.det_toMatrix]

variable {X Y : Type*} {k : ℕ}

theorem det_size {F : X → Y → Mat}
    (entry_size : ∀ i j, Fits k (fun x y => F x y i j)) :
    Fits (6*k^3) (fun x y => (F x y).det) := by
  have term (i j l : Index) :=
    mul (mul (entry_size 0 i) (entry_size 1 j)) (entry_size 2 l)
  have all := sub (add (add (sub (sub (term 0 1 2) (term 0 2 1)) (term 1 0 2))
    (term 1 2 0)) (term 2 0 1)) (term 2 1 0)
  refine enlarge (Separation.change all fun x y => (Matrix.det_fin_three _).symm) ?_
  exact le_of_eq (by ring)

theorem atom_size {c : ℝ → ℝ → ℝ} (fit : Fits k c) (i j : Index) :
    Fits (2+k*4) (fun a b => entry c a b i j) := by
  have m : Fits 2 (fun (a b : Space) => mean ‖a‖ ‖b‖) := by
    refine Separation.change (add (left (fun a : Space => (1/‖a‖^3)/2))
      (right (fun b : Space => (1/‖b‖^3)/2))) fun a b => ?_
    unfold mean
    ring
  have d (u : Index) : Fits 2 (fun a b : Space => (a+b) u) :=
    add (left (fun a : Space => a u)) (right (fun b : Space => b u))
  exact sub (Separation.scale (if i = j then 1 else 0) m)
    (mul (precomp fit norm norm) (mul (d i) (d j)))

theorem matrix_size (p : I → Space) (q : I → ℝ) {c : I → ℝ → ℝ → ℝ}
    (fit : ∀ t, Fits k (c t)) (i j : Index) :
    Fits (Fintype.card I * (2+k*4)) (fun x y => assemble p q c x y i j) := by
  have h := total univ (fun t (x y : Space) => q t * entry (c t) (x-p t) (y-p t) i j)
    (fun t _ => Separation.scale (q t) (precomp (atom_size (fit t) i j) (·-p t) (·-p t)))
  rw [card_univ] at h
  exact h

def budget (n d : ℕ) := 6 * (n * (2+(2+d)*4))^3

/-- Use one independently chosen list for each site. -/
def trial (p : I → Space) (q : I → ℝ) (L : I → List ℝ) :=
  assemble p q (fun t => coefficient (L t))

theorem trial_size (p : I → Space) (q : I → ℝ) {d : ℕ} {L : I → List ℝ}
    (lengths : ∀ t, (L t).length ≤ d) :
    Fits (budget (Fintype.card I) d) (fun x y => (trial p q L x y).det) :=
  det_size (matrix_size p q (c := fun t => coefficient (L t)) fun t =>
    enlarge (coefficient_size (L t)) (Nat.add_le_add_left (lengths t) 2))

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.Coordinates
