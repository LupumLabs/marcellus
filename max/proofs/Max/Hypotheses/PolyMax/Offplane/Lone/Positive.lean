import Max.Hypotheses.PolyMax.Offplane.Lone.Count

/-! # One positive charge among coplanar negative charges

Negating every charge negates the potential and keeps the equilibria.
The regularity and the count of the equilibria off the plane for one
negative charge among positive ones therefore hold with the signs
exchanged.
-/

namespace Max.Hypotheses.PolyMax.Offplane

open Electrostatics Finset Challenge
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v x : Space} {b : ℝ} {k : Fin n}

private theorem equilibria_neg : equilibria (-q) p = equilibria q p := by
  ext x
  simp only [mem_iff,Equilibrium,field,weight,Pi.neg_apply,neg_div,neg_smul,sum_neg_distrib,
    neg_eq_zero]

private theorem potential_neg : potential (-q) p = -potential q p := by
  funext x
  simp only [potential,Kelvin.potential,Pi.neg_apply,neg_div,sum_neg_distrib]

/-- With every charge but one negative, an equilibrium off the plane of the sites is
nondegenerate, unless the sites are on one line. -/
theorem lone_regular_pos (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (neg : ∀ j, j ≠ k → q j < 0)
    (hx : x ∈ equilibria q p) (off : ⟪v, x⟫ ≠ b) :
    HasNondegenerateHessianAt (potential q p) x := by
  intro a ne
  obtain ⟨w,hw⟩ := lone_regular hv level line (q := -q) (fun j jk => neg_pos.mpr (neg j jk))
    (by rwa [equilibria_neg]) off a ne
  rw [potential_neg,iteratedFDeriv_neg,Pi.neg_apply,ContinuousMultilinearMap.neg_apply,
    neg_ne_zero] at hw
  exact ⟨w,hw⟩

/-- With one positive charge and every other charge negative, at sites of a plane that are
not on one line, each side of the plane holds at most one equilibrium. -/
theorem lone_side_pos (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (pos : 0 < q k) (neg : ∀ j, j ≠ k → q j < 0)
    (s : ℝ) : (side p q v b s).Subsingleton := by
  have h := lone_side hv level line (q := -q) (neg_neg_of_pos pos)
    (fun j jk => neg_pos.mpr (neg j jk)) s
  rwa [side,equilibria_neg] at h

/-- One positive charge and negative charges otherwise, at coplanar sites that are not on
one line, have at most two equilibria off the plane of the sites. -/
theorem lone_outside_pos (plane : Coplanar ℝ (Set.range p))
    (line : ¬Collinear ℝ (Set.range p)) (pos : 0 < q k) (neg : ∀ j, j ≠ k → q j < 0) :
    (outside p q).encard ≤ 2 := by
  have h := lone_outside plane line (q := -q) (neg_neg_of_pos pos)
    fun j jk => neg_pos.mpr (neg j jk)
  rwa [outside,equilibria_neg] at h

end
end Max.Hypotheses.PolyMax.Offplane
