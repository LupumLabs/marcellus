import Max.Hypotheses.Electrostatics.OddSphereHarmonic
import Max.Hypotheses.Electrostatics.TwoShell

/-! # Strict improvement with a second radius

Both results use exactly the same Cartesian harmonic tests. In particular
the eighteen nodes cannot be moved to a common sphere, even allowing an
arbitrary new choice of directions and positive weights.
-/

namespace Max.Hypotheses.Electrostatics.TwoShell

set_option autoImplicit false

/-- A positive degree-seven formula on two spheres with eighteen distinct
sites, together with the universal twenty-site bound on one sphere. -/
theorem eighteen_beats_one_sphere :
    Fintype.card Site = 18 ∧
    Function.Injective (node (2 / 13)) ∧
    (∀ i, node (2 / 13) i ≠ 0) ∧
    Set.range (radiusSq ∘ node (2 / 13)) = {1, 2 / 13} ∧
    (∀ i, 0 < weight (1 / 170) i) ∧
    (∑ i, weight (1 / 170) i) = 1 ∧
    Reproduces (node (2 / 13)) (weight (1 / 170)) 7 ∧
    ∀ {ι : Type*} [Fintype ι] (p : ι → Point) (w : ι → ℝ) (R : ℝ),
      0 < R → (∀ i, radiusSq (p i) = R) → (∀ i, 0 < w i) →
      Reproduces p w 7 → 20 ≤ Fintype.card ι := by
  obtain ⟨card, inj, nz, radii', pos, mass', exact', _⟩ := eighteen
  refine ⟨card, inj, nz, radii', pos, mass', exact', ?_⟩
  intro ι _ p w R hr sphere hw rule
  exact rule.seven_card_bound sphere hr hw

/-- In particular, normalizing the directions cannot preserve degree seven
on the same index set, even if all the weights can change. -/
theorem no_single_sphere_on_site {p : Site → Point} {w : Site → ℝ} {R : ℝ}
    (hr : 0 < R) (sphere : ∀ i, radiusSq (p i) = R) (pos : ∀ i, 0 < w i) :
    ¬ Reproduces p w 7 := by
  intro rule
  have h := rule.seven_card_bound sphere hr pos
  rw [site_card] at h
  omega

end Max.Hypotheses.Electrostatics.TwoShell
