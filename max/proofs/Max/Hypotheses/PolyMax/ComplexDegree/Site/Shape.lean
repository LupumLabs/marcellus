import Max.Hypotheses.PolyMax.ComplexDegree.Site.Basic

/-! # Independent square roots and the fourth-root coordinate of a weak site -/

namespace Max.Hypotheses.PolyMax.ComplexDegree

open Annulus ComplexRoots Filter Topology

set_option autoImplicit false
noncomputable section

namespace Site

variable {n : ℕ} {p : Fin n → Space} {i j : Fin n} {x : V} {u : Fin n → ℂ}

/-- The scaled displacement is fixed once the inverse distances are chosen. -/
def atSite (p : Fin n → Space) (j i : Fin n) (u : Fin n → ℂ) : V :=
  ((u i) ^ 3)⁻¹ • (-((u j) ^ 3) • vector p i j)

def target (p : Fin n → Space) (j i : Fin n) (k : Fin n) : ℂ :=
  if k = i then ((square (vector p i j))⁻¹)^2 else (square (vector p i k))⁻¹

theorem target_ne (hp : Function.Injective p) (ne : j ≠ i) (k) : target p j i k ≠ 0 := by
  unfold target
  split
  · exact pow_ne_zero 2 (inv_ne_zero (square_ne hp ne))
  next hk => exact inv_ne_zero (square_ne hp hk)

def Powers (p : Fin n → Space) (j i : Fin n) (u : Fin n → ℂ) : Prop :=
  ∀ k, u k ^ (if k ∈ ({i} : Finset (Fin n)) then 4 else 2) = target p j i k

private theorem balance_square
    (bal : (u j ^ 3) • vector p i j + (u i ^ 3) • x = 0)
    (anchor : u j ^ 2 * square (vector p i j) = 1) :
    u i ^ 4 * (u i ^ 2 * square x) = u j ^ 4 := by
  have h := congrArg square (eq_neg_of_add_eq_zero_left bal)
  rw [show -(u i ^ 3 • x) = (-(u i ^ 3)) • x from (neg_smul _ _).symm,
    square_smul, square_smul] at h
  linear_combination u j ^ 4 * anchor - h

theorem Solution.shape (h : Solution p j i x u) (ne : j ≠ i) :
    Powers p j i u ∧ x = atSite p j i u := by
  have dist (k) (hk : k ≠ i) : u k ^ 2 = (square (vector p i k))⁻¹ :=
    eq_inv_of_mul_eq_one_left (h.outside k hk)
  constructor
  · intro k
    by_cases e : k = i
    · subst k
      have a := balance_square h.balance (h.outside j ne)
      rw [h.self, mul_one] at a
      simp only [Finset.mem_singleton, if_true, target, a, ← dist j ne]
      ring
    simpa [target, e] using dist k e
  · have a := eq_neg_of_add_eq_zero_right h.balance
    rw [← neg_smul] at a
    rw [atSite, ← a, inv_smul_smul₀ (pow_ne_zero _ (h.nz i))]

theorem Powers.solution (h : Powers p j i u) (hp : Function.Injective p) (ne : j ≠ i) :
    Solution p j i (atSite p j i u) u := by
  have nz : u i ≠ 0 := by
    intro e
    apply target_ne hp ne i
    rw [← h i, e]
    simp
  have dist (k) (hk : k ≠ i) : u k ^ 2 = (square (vector p i k))⁻¹ := by
    simpa [target, hk] using h k
  have outside (k) (hk : k ≠ i) : u k ^ 2 * square (vector p i k) = 1 := by
    rw [dist k hk, inv_mul_cancel₀ (square_ne hp hk)]
  have bal : u j ^ 3 • vector p i j + u i ^ 3 • atSite p j i u = 0 := by
    rw [atSite, smul_inv_smul₀ (pow_ne_zero _ nz), neg_smul, add_neg_cancel]
  refine ⟨bal, ?_, outside⟩
  have e : u i ^ 4 = u j ^ 4 := by
    have a := h i
    simp only [Finset.mem_singleton, target, if_true, ← dist j ne] at a
    exact a.trans (by ring)
  apply mul_left_cancel₀ (pow_ne_zero 4 nz)
  rw [balance_square bal (outside j ne), mul_one, e]

end Site

end
end Max.Hypotheses.PolyMax.ComplexDegree
