import Max.Hypotheses.PolyMax.Scratch.Diagonal.Slices
import Max.Hypotheses.PolyMax.Scratch.Diagonal.Roots

/-! # A three-index counting witness on real Maxwell roots

Normalize each secant determinant by its diagonal at the first argument.
The product on a path of length two is exactly the unit diagonal tensor
on any injective regular sample. A total squared error of half the
population suffices for counting up to a factor of two. The sum is over
all triples, including repetitions.

The open task is a quantitative construction of the cheap blocks. An
unconstrained existence statement only restates a counting bound up to
constants. In particular fast evaluation of individual entries gives
no such bound.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.SliceRoots

open Electrostatics Secant Tensor SliceEnergy Slices

set_option autoImplicit false
noncomputable section

variable {I J : Type*} [Fintype I] {p : I → Space} {q : I → ℝ} {x : J → Space}

def pair (p : I → Space) (q : I → ℝ) (x y : Space) : ℝ :=
  (B p q x y).det / (B p q x x).det

def chain (p : I → Space) (q : I → ℝ) (x : J → Space) : Cube J :=
  fun i j k => pair p q (x i) (x j) * pair p q (x j) (x k)

theorem unit [DecidableEq J] (inj : Function.Injective x)
    (roots : ∀ j, Nondegenerate p q (x j)) (i j : J) :
    pair p q (x i) (x j) = if i = j then 1 else 0 := by
  by_cases eq : i = j
  · subst j
    rw [pair,div_self (regular (roots i)),if_pos rfl]
  rw [pair,singular (roots i).1 (roots j).1 (inj.ne eq),zero_div,if_neg eq]

theorem diagonal [DecidableEq J] (inj : Function.Injective x)
    (roots : ∀ j, Nondegenerate p q (x j)) : chain p q x = delta := by
  funext i j k
  rw [chain,unit inj roots,unit inj roots,entry]
  split_ifs <;> simp_all only [one_mul,zero_mul] <;> tauto

variable [Fintype J] {r : ℕ} {T : Cube J}

theorem count (inj : Function.Injective x) (roots : ∀ j, Nondegenerate p q (x j))
    (cheap : Has r T) : (Fintype.card J : ℝ) ≤ mass (chain p q x - T) + r := by
  classical
  rw [diagonal inj roots]
  exact robust cheap

theorem half (inj : Function.Injective x) (roots : ∀ j, Nondegenerate p q (x j))
    (cheap : Has r T) (err : 2 * mass (chain p q x - T) ≤ Fintype.card J) :
    Fintype.card J ≤ 2 * r := by
  have bd : (Fintype.card J : ℝ) ≤ 2 * (r : ℝ) := by
    linarith only [count inj roots cheap,err]
  exact_mod_cast bd

theorem strict (inj : Function.Injective x) (roots : ∀ j, Nondegenerate p q (x j))
    (cheap : Has r T) (err : mass (chain p q x - T) < 1) : Fintype.card J ≤ r := by
  classical
  rw [diagonal inj roots] at err
  exact integer cheap err

/-- A sufficient approximation criterion for the isolated and potential problems. -/
def Budget (b : ℕ → ℕ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    (p : I → Space) (q : I → ℝ) (x : J → Space),
    Function.Injective p → (∀ i, q i ≠ 0) → Function.Injective x →
    (∀ j, Nondegenerate p q (x j)) →
    ∃ T, Has (b (Fintype.card I)) T ∧ 2 * mass (chain p q x - T) ≤ Fintype.card J

variable {b : ℕ → ℕ}

theorem regular_bound (h : Budget b) : RegularBound (fun n => 2 * b n) := by
  intro I J _ _ _ p q x hp hq inj roots
  obtain ⟨_,cheap,err⟩ := h p q x hp hq inj roots
  exact half inj roots cheap err

theorem isolated (h : Budget b) : IsolatedBound (fun n => 2 * b n) :=
  (isolated_iff_regular _).mpr (regular_bound h)

theorem physical (h : Budget b) : Challenge.Bound (fun n => 2 * b n) :=
  (Challenge.bound_iff_regular _).mpr (regular_bound h)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.SliceRoots
