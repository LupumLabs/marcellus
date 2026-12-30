import Max.Hypotheses.PolyMax.Conditioned.Adaptive.Residual

/-! # Adaptive conditioning in spatial gaps

For an equilibrium at observation radius t about a site, suppose every
site lies at distance ≤ a or ≥ b from that center. The relative gain
threshold may drop as the Lth power of max(a/t, t/b)/2. Both endpoints
and the center can be chosen afresh at each root. The bound remains
linear in the site count and cubic in L+1.

The intrinsic version is `Adaptive.count`, its dyadic counterpart is
`Adaptive.count_dyadic`, and `polynomial_iff_residual` isolates exactly
the roots missed by the adaptive estimate.
-/

namespace Max.Hypotheses.PolyMax.Conditioned

open Electrostatics

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

theorem theta_self (p : Fin n → Space) (j : Fin n) : theta p (p j) j = 0 := by
  apply le_antisymm _ (theta_nonneg _ _ _)
  exact Finset.sup'_le _ _ fun i _ => by simp

/-- Only distance ratios enter the gap factor. This also covers the
zero-distance conventions at the center and at coincident sites. -/
theorem theta_similarity {f : Space → Space} {s : ℝ} (hs : 0 < s)
    (scale : ∀ x y, dist (f x) (f y) = s * dist x y) (x : Space) (j : Fin n) :
    theta (f ∘ p) (f x) j = theta p x j := by
  simp only [theta,Function.comp_apply,scale,mul_div_mul_left _ _ hs.ne']

/-- No prescribed list of annuli, common center or common partition of
the sites is required. The hypotheses apply only at the counted roots. -/
theorem Adaptive.count_annuli (active : ∃ i, q i ≠ 0) (T : Finset Space)
    (good : ∀ x ∈ T, Equilibrium p q x ∧
      ∃ (j : Fin n) (a b : ℝ), (∃ i, p j ≠ p i) ∧ 0 ≤ a ∧ 0 < b ∧
        (∀ i, dist (p j) (p i) ≤ a ∨ b ≤ dist (p j) (p i)) ∧
        ∀ v : Space, (max (a / dist x (p j)) (dist x (p j) / b) / 2)^L *
          (slope p q x * ‖v‖) ≤ ‖fderiv ℝ (field p q) x v‖) :
    T.card ≤ Adaptive.constant * n * (L+1)^3 := by
  refine Adaptive.count (p := p) active T fun x hx => ?_
  obtain ⟨root,j,a,b,other,ha,hb,split,gain⟩ := good x hx
  have hr := dist_pos.mpr (root.1 j)
  refine Adaptive.of_split root other (by positivity) ?_ gain
  intro i
  rcases split i with near|far
  · exact Or.inl (near.trans ((div_le_iff₀ hr).mp (le_max_left _ _)))
  · exact Or.inr ((show dist x (p j) ≤ dist x (p j) / b * dist (p j) (p i) from
      (div_mul_cancel₀ _ hb.ne').symm.le.trans (mul_le_mul_of_nonneg_left far (by positivity))).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))

end
end Max.Hypotheses.PolyMax.Conditioned
