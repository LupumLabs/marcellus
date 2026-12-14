import Navier.HangingFaceFlux.NineCell.Excess.Hierarchy.Coarsening

/-! The trace charge for child cubes. An active quarter-face has two
incidences. A child-axis pair is charged at most once. -/

namespace Navier.HangingFaceFlux.NineCell.Excess.Hierarchy

/-- `quarter` indexes the active quarter-faces and `slots` the child-axis
pairs. The incidence map selects one endpoint of a slot for each side of each
quarter-face. Strong matching supplies the same normal value on its two
sides. With a common child volume on both sides, the trace charge is two. -/
theorem trace_cost_of_incidence {α σ : Type*} (quarter : Finset α) (slots : Finset σ)
    (inc : α × Fin 2 → σ)
    (inside : ∀ p ∈ quarter ×ˢ (Finset.univ : Finset (Fin 2)), inc p ∈ slots)
    (unique : Set.InjOn inc ↑(quarter ×ˢ (Finset.univ : Finset (Fin 2))))
    (vol : σ → ℝ) (nonneg : ∀ k ∈ slots, 0 ≤ vol k) (lo hi : σ → ℝ)
    (g weight : α → ℝ)
    (hvol : ∀ p ∈ quarter ×ˢ (Finset.univ : Finset (Fin 2)), vol (inc p) = weight p.1)
    (matching : ∀ p ∈ quarter ×ˢ (Finset.univ : Finset (Fin 2)),
      g p.1 = lo (inc p) ∨ g p.1 = hi (inc p)) :
    (∑ i ∈ quarter, weight i * (g i) ^ 2) ≤
      2 * ∑ k ∈ slots, vol k * segmentMass (lo k) (hi k) := by
  classical
  let I := quarter ×ˢ (Finset.univ : Finset (Fin 2))
  let mass (k : σ) := vol k * segmentMass (lo k) (hi k)
  have per (p : α × Fin 2) (hp : p ∈ I) : weight p.1 * (g p.1) ^ 2 ≤ 4 * mass (inc p) := by
    have hend := endpoint_sq_le_four_mass (lo (inc p)) (hi (inc p))
    have hg : (g p.1) ^ 2 ≤ 4 * segmentMass (lo (inc p)) (hi (inc p)) := by
      rcases matching p hp with h | h
      · simpa only [h] using hend.1
      · simpa only [h] using hend.2
    rw [← hvol p hp]
    simpa only [mass, mul_left_comm (vol (inc p))] using
      mul_le_mul_of_nonneg_left hg (nonneg _ (inside p hp))
  have count : (∑ p ∈ I, weight p.1 * (g p.1) ^ 2) =
      2 * (∑ i ∈ quarter, weight i * (g i) ^ 2) := by
    simp [I, Finset.sum_product, two_mul, Finset.sum_add_distrib]
  have sub : I.image inc ⊆ slots := by
    rintro _ hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    exact inside p hp
  have field : (∑ p ∈ I, mass (inc p)) ≤ ∑ k ∈ slots, mass k :=
    calc
      _ = ∑ k ∈ I.image inc, mass k := (Finset.sum_image unique).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub fun k hk _ =>
        mul_nonneg (nonneg k hk) (segmentMass_nonneg _ _)
  have all := Finset.sum_le_sum per
  rw [count, ← Finset.mul_sum] at all
  change _ ≤ 2 * ∑ k ∈ slots, mass k
  linarith

end Navier.HangingFaceFlux.NineCell.Excess.Hierarchy
