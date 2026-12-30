import Max.Hypotheses.PolyMax.Scratch.Diagonal.Secant
import Max.Hypotheses.PolyMax.Scratch.Diagonal.Separation
import Max.Hypotheses.PolyMax.Challenge.Bound

/-! # Root counts from separation rank of a physical secant determinant

A regular root array gives a diagonal matrix with nonzero diagonal.
Any multiplier nonvanishing on that diagonal is allowed, including one
that vanishes on other pairs. A rank certificate on the nonsingular
domain thus bounds every finite array of regular roots. The library
regularization theorem then transfers any uniform certificate bound to
the isolated-root and potential formulations, with the same function.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.Roots

open Electrostatics Secant Separation
set_option autoImplicit false
noncomputable section

variable {I J : Type*} [Fintype I] {p : I → Space} {q : I → ℝ} {x : J → Space}

/-- An observation that is not a site. -/
def Domain (p : I → Space) := {z : Space // ∀ i, z ≠ p i}

def kernel (p : I → Space) (q : I → ℝ) (x y : Domain p) : ℝ :=
  (B p q x.val y.val).det

/-- The determinant times an arbitrary matrix on the sample. -/
def sample (p : I → Space) (q : I → ℝ) (x : J → Space) (W : J → J → ℝ) :
    Matrix J J ℝ :=
  Matrix.of fun i j => W i j * (B p q (x i) (x j)).det

theorem diagonal [DecidableEq J] (inj : Function.Injective x)
    (roots : ∀ j, Equilibrium p q (x j)) (W : J → J → ℝ) :
    sample p q x W =
      Matrix.diagonal fun i => W i i * (fderiv ℝ (field p q) (x i)).det := by
  ext i j
  rw [sample,Matrix.of_apply,Matrix.diagonal_apply]
  by_cases eq : i = j
  · subst j
    rw [if_pos rfl,derivative (roots i).1]
  rw [if_neg eq,singular (roots i) (roots j) (inj.ne eq),mul_zero]

theorem rank [Fintype J] (inj : Function.Injective x)
    (roots : ∀ j, Nondegenerate p q (x j))
    {W : J → J → ℝ} (live : ∀ i, W i i ≠ 0) :
    (sample p q x W).rank = Fintype.card J := by
  classical
  apply Matrix.rank_of_isUnit
  rw [diagonal inj (fun j => (roots j).1),Matrix.isUnit_iff_isUnit_det,
    Matrix.det_diagonal,isUnit_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun j _ => mul_ne_zero (live j) ?_
  rw [← derivative (roots j).1.1]
  exact regular (roots j)

theorem exact_rank [Fintype J] (inj : Function.Injective x)
    (roots : ∀ j, Nondegenerate p q (x j)) :
    (Matrix.of fun i j => (B p q (x i) (x j)).det).rank = Fintype.card J := by
  simpa [sample] using rank inj roots (W := fun _ _ => 1) (fun _ => one_ne_zero)

/-- A certificate on all pairs of observations, with no root enumeration. -/
def Certificate (p : I → Space) (q : I → ℝ) (k : ℕ) : Prop :=
  ∃ W : Domain p → Domain p → ℝ, (∀ z, W z z ≠ 0) ∧
    Fits k (fun z w => W z w * kernel p q z w)

theorem count [Fintype J] {k : ℕ} (cert : Certificate p q k)
    (inj : Function.Injective x) (roots : ∀ j, Nondegenerate p q (x j)) :
    Fintype.card J ≤ k := by
  obtain ⟨W,live,h⟩ := cert
  let f (j : J) : Domain p := ⟨x j,(roots j).1.1⟩
  let A (i j : J) := W (f i) (f j)
  rw [← rank inj roots (W := A) (fun i => live (f i))]
  exact matrix h f f

/-- The uniform compression problem, parameterized by the proposed bound. -/
def Budget (k : ℕ → ℕ) : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (p : I → Space) (q : I → ℝ),
    Function.Injective p → (∀ i, q i ≠ 0) → Certificate p q (k (Fintype.card I))

variable {k : ℕ → ℕ}

theorem regular_bound (h : Budget k) : RegularBound k := by
  intro I J _ _ _ p q x inj signs
  exact count (h p q inj signs)

theorem isolated (h : Budget k) : IsolatedBound k :=
  (isolated_iff_regular k).mpr (regular_bound h)

theorem physical (h : Budget k) : Challenge.Bound k :=
  (Challenge.bound_iff_regular k).mpr (regular_bound h)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.Roots
