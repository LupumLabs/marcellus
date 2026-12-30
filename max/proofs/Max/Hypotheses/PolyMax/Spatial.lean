import Max.Hypotheses.PolyMax.Planar.Order
import Max.Hypotheses.PolyMax.Spatial.Support

/-! # The quarter-order bound off the site plane

For noncoplanar support on the inverted sphere, field order k requires
at least 4k nonzero masses, and at least five at an equilibrium. The
balancing mass at zero contributes exactly when the potential is nonzero.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics EuclideanGeometry Planar

set_option autoImplicit false

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

private theorem away_of_off (plane : Coplanar ℝ (Set.range p))
    (off : ¬Coplanar ℝ (insert x (Set.range p))) : ∀ i, x ≠ p i := by
  rintro i rfl
  exact off (by rwa [Set.insert_eq_of_mem (Set.mem_range_self i)])

/-- Number of masses needed for the field jets of orders below d to vanish. -/
theorem Spatial.order_bound (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (plane : Coplanar ℝ (Set.range p)) (off : ¬Coplanar ℝ (insert x (Set.range p)))
    (nc : Kelvin.potential p q x = 0 → ¬Concyclic (Set.range p))
    {d : ℕ} (zero : ∀ k < d, iteratedFDeriv ℝ k (field p q) x = 0) :
    max (3 * d + 2) (4 * d) ≤ Planar.count p q x := by
  have away := away_of_off plane off
  obtain ⟨w, c, hw, rel, sub, origin, sphere, size⟩ := transfer hp hq away plane zero
  have cosph := (inverted_sphere away off plane).subset sphere
  have np : ¬Coplanar ℝ (w '' (supp c : Set (Option (Fin n)))) := by
    intro flat
    by_cases hz : Kelvin.potential p q x = 0
    · exact nc hz (circle_of_plane away off plane (flat.subset sub))
    exact inverted_nonplane away off (flat.subset (Set.insert_subset (origin hz) sub))
  exact (max_le (rel.triple_le hw cosph np) (Spatial.quarter_le hw cosph rel np)).trans size

/-- A nonvanishing field jet of order k and potential jet of order k+1.
The field order is at most ⌊N/4⌋, where N counts the inverted support.
The extra three-point estimate rules out a zero field when N = 4. -/
theorem exists_quarter_jet_off_plane (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (plane : Coplanar ℝ (Set.range p)) (off : ¬Coplanar ℝ (insert x (Set.range p)))
    (nc : Kelvin.potential p q x = 0 → ¬Concyclic (Set.range p)) :
    ∃ k < min ((Planar.count p q x + 1) / 3) (Planar.count p q x / 4 + 1),
      iteratedFDeriv ℝ k (field p q) x ≠ 0 ∧
      iteratedFDeriv ℝ (k + 1) (Kelvin.potential p q) x ≠ 0 := by
  have away := away_of_off plane off
  have h : ¬ ∀ k < min ((Planar.count p q x + 1) / 3) (Planar.count p q x / 4 + 1),
      iteratedFDeriv ℝ k (field p q) x = 0 := by
    intro hz
    have le := Spatial.order_bound hp hq plane off nc hz
    omega
  push Not at h
  obtain ⟨k, hk, hne⟩ := h
  exact ⟨k, hk, hne, (potential_jet_succ_eq_zero_iff away q k).not.mpr hne⟩

end Max.Hypotheses.PolyMax
