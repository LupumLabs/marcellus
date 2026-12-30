import Max.Hypotheses.PolyMax.Planar.Order

/-! # The half-order bound for planar Coulomb configurations

For n distinct sites in a plane with every strength nonzero, a
nonconstant potential term occurs by degree
⌈n/2⌉, or by ⌊n/2⌋ at zero potential, subject to two exceptions. The
sites and observation point must not all be on one line, and at zero
potential they must not all lie on one circle. Neither exception can
occur outside the site plane. There the degree bound improves to
⌈n/3⌉ at nonzero potential and ⌊(n+1)/3⌋ at zero potential, with the
latter improvement requiring the sites themselves to be nonconcyclic.
-/

namespace Max.Hypotheses.PolyMax

open Electrostatics EuclideanGeometry

set_option autoImplicit false

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}

/-- The effective count is n at zero potential and n + 1 otherwise. -/
theorem exists_planar_jet (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (away : ∀ i, x ≠ p i) (plane : Coplanar ℝ (Set.range p))
    (nl : ¬Collinear ℝ (insert x (Set.range p)))
    (nc : Kelvin.potential p q x = 0 → ¬Concyclic (insert x (Set.range p))) :
    ∃ k < Planar.count p q x / 2, iteratedFDeriv ℝ k (field p q) x ≠ 0 ∧
      iteratedFDeriv ℝ (k + 1) (Kelvin.potential p q) x ≠ 0 := by
  have h : ¬ ∀ k < Planar.count p q x / 2, iteratedFDeriv ℝ k (field p q) x = 0 := by
    intro hz
    have le := Planar.order_bound hp hq away plane nl nc hz
    omega
  push Not at h
  obtain ⟨k, hk, hne⟩ := h
  exact ⟨k, hk, hne, (potential_jet_succ_eq_zero_iff away q k).not.mpr hne⟩

private theorem away_of_off_plane (plane : Coplanar ℝ (Set.range p))
    (off : ¬Coplanar ℝ (insert x (Set.range p))) :
    ∀ i, x ≠ p i := by
  rintro i rfl
  exact off (by rwa [Set.insert_eq_of_mem (Set.mem_range_self i)])

/-- Off the site plane the bound has no geometric exceptions. -/
theorem exists_planar_jet_off_plane (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (plane : Coplanar ℝ (Set.range p)) (off : ¬Coplanar ℝ (insert x (Set.range p))) :
    ∃ k < Planar.count p q x / 2, iteratedFDeriv ℝ k (field p q) x ≠ 0 ∧
      iteratedFDeriv ℝ (k + 1) (Kelvin.potential p q) x ≠ 0 := by
  exact exists_planar_jet hp hq (away_of_off_plane plane off) plane
    (fun h => off h.coplanar) (fun _ h => off h.2)

/-- Vanishing through order d−1 requires at least 3d+2 points of
noncoplanar inverted support. The potential jet is one degree higher. -/
theorem exists_spatial_jet_off_plane (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (plane : Coplanar ℝ (Set.range p)) (off : ¬Coplanar ℝ (insert x (Set.range p)))
    (nc : Kelvin.potential p q x = 0 → ¬Concyclic (Set.range p)) :
    ∃ k < (Planar.count p q x + 1) / 3, iteratedFDeriv ℝ k (field p q) x ≠ 0 ∧
      iteratedFDeriv ℝ (k + 1) (Kelvin.potential p q) x ≠ 0 := by
  have away := away_of_off_plane plane off
  have h : ¬ ∀ k < (Planar.count p q x + 1) / 3, iteratedFDeriv ℝ k (field p q) x = 0 := by
    intro hz
    have le := Planar.spatial_order_bound hp hq away plane off nc hz
    omega
  push Not at h
  obtain ⟨k, hk, hne⟩ := h
  exact ⟨k, hk, hne, (potential_jet_succ_eq_zero_iff away q k).not.mpr hne⟩

end Max.Hypotheses.PolyMax
