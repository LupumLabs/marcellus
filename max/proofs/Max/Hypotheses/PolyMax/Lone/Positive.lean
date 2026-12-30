import Max.Hypotheses.PolyMax.Lone.Count

/-! # One positive charge among negative charges at arbitrary sites

Negating every charge negates the potential and the weights and keeps
the equilibria. `Lone.heavy` is the set of equilibria at which the
weights have nonnegative sum. The statements of `Lone.light` for every
charge but one positive therefore hold for `Lone.heavy` with every
charge but one negative.
-/

namespace Max.Hypotheses.PolyMax.Lone

open Electrostatics Finset Challenge
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v x x' : Space} {b : ℝ} {k : Fin n}

/-- The equilibria at which the weights have nonnegative sum. -/
def heavy (p : Fin n → Space) (q : Fin n → ℝ) : Set Space :=
  {x ∈ equilibria q p | 0 ≤ ∑ j, weight p q x j}

theorem equilibria_neg : equilibria (-q) p = equilibria q p := by
  ext x
  simp only [mem_iff,Equilibrium,field,weight,Pi.neg_apply,neg_div,neg_smul,sum_neg_distrib,
    neg_eq_zero]

theorem light_neg : light p (-q) = heavy p q := by
  ext x
  simp only [light,heavy,Set.mem_setOf_eq,equilibria_neg,weight,Pi.neg_apply,neg_div,
    sum_neg_distrib,neg_nonpos]

/-- For nonzero charges of any signs at sites that are not coplanar, two equilibria whose
weights have nonnegative sum and which are at equal distances from every site of positive
charge are equal. -/
theorem eq_of_positive (space : ¬Coplanar ℝ (Set.range p)) (nz : ∀ j, q j ≠ 0)
    (hx : x ∈ heavy p q) (hx' : x' ∈ heavy p q)
    (same : ∀ j, 0 < q j → dist x (p j) = dist x' (p j)) : x = x' := by
  rw [← light_neg] at hx hx'
  exact eq_of_negative space (fun j => neg_ne_zero.mpr (nz j)) hx hx'
    fun j neg => same j (by simpa using neg)

/-- With every charge but one negative, at sites not on one line, all equilibria whose
weights have nonnegative sum are at one distance from each site. -/
theorem heavy_dist (line : ¬Collinear ℝ (Set.range p)) (neg : ∀ j, j ≠ k → q j < 0)
    (hx : x ∈ heavy p q) (hx' : x' ∈ heavy p q) (j : Fin n) :
    dist x (p j) = dist x' (p j) := by
  rw [← light_neg] at hx hx'
  exact light_dist line (q := -q) (fun j jk => neg_pos.mpr (neg j jk)) hx hx' j

/-- With every charge but one negative, at sites that are not coplanar, at most one
equilibrium has weights of nonnegative sum. -/
theorem heavy_subsingleton (space : ¬Coplanar ℝ (Set.range p))
    (neg : ∀ j, j ≠ k → q j < 0) : (heavy p q).Subsingleton := by
  rw [← light_neg]
  exact light_subsingleton space (q := -q) fun j jk => neg_pos.mpr (neg j jk)

/-- With every charge but one negative, at sites not on one line, at most two equilibria
have weights of nonnegative sum. -/
theorem heavy_encard (line : ¬Collinear ℝ (Set.range p)) (neg : ∀ j, j ≠ k → q j < 0) :
    (heavy p q).encard ≤ 2 := by
  rw [← light_neg]
  exact light_encard line (q := -q) fun j jk => neg_pos.mpr (neg j jk)

/-- With every charge but one negative, at sites of a plane that are not on one line, an
equilibrium in the plane whose weights have nonnegative sum is the only equilibrium whose
weights have nonnegative sum. -/
theorem heavy_plane (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (neg : ∀ j, j ≠ k → q j < 0) (hx : x ∈ heavy p q)
    (on : ⟪v, x⟫ = b) (hx' : x' ∈ heavy p q) : x' = x := by
  rw [← light_neg] at hx hx'
  exact light_plane hv level line (q := -q) (fun j jk => neg_pos.mpr (neg j jk)) hx on hx'

/-- With every charge but one negative, at sites not on one line, an equilibrium whose
weights have positive sum is nondegenerate, and so is one whose weights have zero sum and
which is not coplanar with the sites. -/
theorem heavy_regular (line : ¬Collinear ℝ (Set.range p)) (neg : ∀ j, j ≠ k → q j < 0)
    (hx : x ∈ heavy p q)
    (off : 0 < ∑ j, weight p q x j ∨ ¬Coplanar ℝ (insert x (Set.range p))) :
    HasNondegenerateHessianAt (potential q p) x := by
  intro a ne
  rw [← light_neg] at hx
  have flip : ∑ j, weight p (-q) x j < 0 ∨ ¬Coplanar ℝ (insert x (Set.range p)) :=
    off.imp_left fun h => by
      simpa only [weight,Pi.neg_apply,neg_div,sum_neg_distrib,neg_neg_iff_pos] using h
  obtain ⟨w,hw⟩ := light_regular line (q := -q) (fun j jk => neg_pos.mpr (neg j jk)) hx flip
    a ne
  rw [potential_neg,iteratedFDeriv_neg,Pi.neg_apply,ContinuousMultilinearMap.neg_apply,
    neg_ne_zero] at hw
  exact ⟨w,hw⟩

end
end Max.Hypotheses.PolyMax.Lone
