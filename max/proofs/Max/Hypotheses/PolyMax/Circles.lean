import Max.Hypotheses.PolyMax.Circles.Prescription
import Max.Hypotheses.PolyMax.Circles.Order

/-! # Prescribing equilibrium circles on a perpendicular plane

For opposite pairs of point charges on the unit circle the equilibrium
test on the plane is one scalar function. `Circles.prescribe` realizes any
m distinct parameter values with 2m+2 sites, including zero for the line.
`Circles.prescribe_spatial` gives arbitrary multiplicities, counting a
collapsed endpoint with twice its scalar order in space. The equality of
loci is restricted to the testing plane.
-/

namespace Max.Hypotheses.PolyMax.Circles

open Electrostatics Finset
open scoped ENat

set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] {u c : ι → ℝ} {s : Finset ℝ} {k : ℝ → ℕ}

/-- Even one equilibrium per parameter forces at least one more pair of
sites than parameters in this family. -/
theorem card_bound (hu : ∀ i, u i ∈ Set.Ioo (-1 : ℝ) 1)
    (inj : Function.Injective u) (nz : c ≠ 0)
    (hits : ∀ t ∈ s, ∃ x ∈ fiber t, Equilibrium (site u) (charge c) x) :
    s.card + 1 ≤ Fintype.card ι := by
  have hs (t) (ht : t ∈ s) : t ∈ Set.Icc (-1 : ℝ) 1 := by
    obtain ⟨x, ⟨_, rfl⟩, _⟩ := hits t ht
    exact parameter_mem x
  have le : s.card ≤ Fintype.card ι - 1 := by
    refine ENat.coe_le_coe.mp ((Axial.card_le_sum_order ?_).trans (test_order_bound hu inj nz s hs))
    intro t ht
    obtain ⟨x, ⟨hx, rfl⟩, eq⟩ := hits t ht
    exact ⟨analytic_profile hu _ _ (parameter_mem x), (equilibrium_iff hu hx _).mp eq⟩
  obtain ⟨i, _⟩ := Function.ne_iff.mp nz
  have pos := Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨i⟩)
  omega

/-- Prescribe the exact equilibrium set and its full spatial orders on
the testing plane. The chosen charges alternate and are all nonzero.
A parameter t consumes k(t) units of the budget, and gives spatial order
k(t) in the interior or 2k(t) at a collapsed endpoint. -/
theorem prescribe_spatial (hu : ∀ i, u i ∈ Set.Ioo (-1 : ℝ) 1)
    (inj : Function.Injective u) (hs : ∀ t ∈ s, t ∈ Set.Icc (-1 : ℝ) 1)
    (hk : ∀ t ∈ s, 0 < k t) (size : (∑ t ∈ s, k t) + 1 = Fintype.card ι) :
    ∃ c : ι → ℝ, (∀ j, charge c j ≠ 0) ∧ Alternating u c ∧
      (∀ x : Space, x 1 = 0 →
        (Equilibrium (site u) (charge c) x ↔ parameter x ∈ s) ∧
        (Exceptional (site u) (charge c) x ↔ parameter x ∈ s)) ∧
      ∀ t ∈ s, ∀ x ∈ fiber t,
        (∀ j < contact t * k t, iteratedFDeriv ℝ j (field (site u) (charge c)) x = 0) ∧
        iteratedFDeriv ℝ (contact t * k t) (field (site u) (charge c)) x ≠ 0 := by
  obtain ⟨c, nz, alt, ord, locus⟩ := prescribe_test hu inj hs hk size
  refine ⟨c, nz, alt, locus, ?_⟩
  rintro t ht x ⟨hx, rfl⟩
  apply test_order_spatial hu hx
  rw [ord _ (parameter_mem x), if_pos ht]

end
end Max.Hypotheses.PolyMax.Circles
