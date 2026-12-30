import Max.Hypotheses.PolyMax.Offplane.Twin.Count.Shell

/-! # At most one equilibrium of negative potential in the plane

Sites of space lie in a plane ⟪v, x⟫ = b, with v a unit vector, and not
on one line. Two points of the plane at equal distances from all sites
are equal (`Count.eq_of_plane`).

Let two sites at distinct points carry negative charges and every other
charge be positive. By `Count.low_dist` at most one equilibrium in the
plane has weights of negative sum and negative potential
(`Count.low_plane`). `Count.low_side` is the statement for each side of
the plane.
-/

namespace Max.Hypotheses.PolyMax.Offplane.Twin.Count

open Electrostatics Finset Challenge Lone
open scoped RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {v x x' : Space} {b : ℝ} {k l : Fin n}

/-- Two points of a plane through all the sites, at equal distances from every site, are
equal, unless the sites are on one line. -/
theorem eq_of_plane (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (on : ⟪v, x⟫ = b) (on' : ⟪v, x'⟫ = b)
    (h : ∀ j, dist x (p j) = dist x' (p j)) : x = x' := by
  have cut (j : Fin n) : ⟪x - x', p j⟫ = (‖x‖ ^ 2 - ‖x'‖ ^ 2) / 2 := by
    have e := congrArg (· ^ 2) (h j)
    simp only [dist_eq_norm,norm_sub_sq_real] at e
    rw [inner_sub_left]
    linarith
  have skew : x - x' = ⟪v, x - x'⟫ • v :=
    of_not_not fun skew => line (collinear_of_level hv level skew cut)
  rw [inner_sub_right,on,on',sub_self,zero_smul,sub_eq_zero] at skew
  exact skew

/-- With two negative charges at distinct sites and every other charge positive, at sites
of a plane that are not on one line, at most one equilibrium in the plane has weights of
negative sum and negative potential. -/
theorem low_plane (hv : ‖v‖ = 1) (level : ∀ j, ⟪v, p j⟫ = b)
    (line : ¬Collinear ℝ (Set.range p)) (kl : p k ≠ p l) (hk : q k < 0) (hl : q l < 0)
    (pos : ∀ j, j ≠ k → j ≠ l → 0 < q j) :
    {x ∈ light p q | ⟪v, x⟫ = b ∧ ∑ j, weight p q x j < 0 ∧
      potential q p x < 0}.Subsingleton :=
  fun _ hx _ hx' => eq_of_plane hv level line hx.2.1 hx'.2.1
    (low_dist kl hk hl pos hx.1 hx'.1 hx.2.2.2 hx'.2.2.2 (Or.inl hx.2.2.1)
      (Or.inl hx'.2.2.1))

end
end Max.Hypotheses.PolyMax.Offplane.Twin.Count
