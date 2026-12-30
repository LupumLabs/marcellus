import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Variation
import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Split

/-! # Covering real mass by groups with one point per signing -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Angular

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset Sheet Lift Electrostatics
open scoped Classical

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {ι : Type*} {s : Finset (Fin n)}

/-- The chosen points may include extra off-shell samples. The covering
condition requires a separate slot for each position of the same signing. -/
theorem mass_cover (slots : Finset ι) (x : ι → Signs n → Space)
    (cover : ∀ u z, Nondegenerate p (charges q u) z → ∃ j ∈ slots, x j u = z)
    (e : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (y : Space) :
    realMass p q e s y ≤ ∑ j ∈ slots, ∑ u, (kernel p e s y (signed p u (x j u))).re := by
  let f : ι × Signs n → Point n := fun a => signed p a.2 (x a.1 a.2)
  let T := slots ×ˢ (univ : Finset (Signs n))
  let w (z) := (kernel p e s y z).re
  have sub : realLifts p q ⊆ T.image f := by
    intro z hz
    obtain ⟨root,real⟩ := mem_realLifts.mp hz
    obtain ⟨u,v,rfl⟩ := lift_of_real root.root real
    obtain ⟨j,hj,rfl⟩ := cover u v (signed_iff.mp root)
    exact mem_image.mpr ⟨(j,u),mem_product.mpr ⟨hj,mem_univ _⟩,rfl⟩
  have pos : ∀ z ∈ T.image f, 0 ≤ w z := by
    intro z hz
    obtain ⟨⟨j,u⟩,_,rfl⟩ := mem_image.mp hz
    change 0 ≤ (kernel p e s y (signed p u (x j u))).re
    rw [signed_value,Complex.ofReal_re]
    exact prod_nonneg fun i _ => (weight_bounds ..).1
  calc
    _ ≤ ∑ z ∈ T.image f, w z := sum_le_sum_of_subset_of_nonneg sub (fun z hz _ => pos z hz)
    _ ≤ ∑ a ∈ T, w (f a) := sum_image_le_of_nonneg pos
    _ = _ := sum_product _ _ _

/-- The signs may be chosen adversarially within each group. -/
theorem mass_of_variation (slots : Finset ι) (x : ι → Signs n → Space)
    (cover : ∀ u z, Nondegenerate p (charges q u) z → ∃ j ∈ slots, x j u = z)
    (e : Equiv.Perm (Fin n)) (cut : s ≠ univ) (y : Space)
    (t : ι → Finset (Fin n)) (v δ : ι → Fin n → ℝ) (sub : ∀ j ∈ slots, t j ⊆ s)
    (nonneg : ∀ j ∈ slots, ∀ i ∈ t j, 0 ≤ δ j i)
    (err : ∀ j ∈ slots, ∀ u i, i ∈ t j → |angle p e (x j u) y i - v j i| ≤ δ j i) :
    realMass p q e s y ≤ ∑ j ∈ slots, (∏ i ∈ t j, (1+δ j i)) * 2^(n-(t j).card) :=
  (mass_cover slots x cover e s y).trans (sum_le_sum fun j hj =>
    variation cut (sub j hj) (nonneg j hj) (err j hj))

end
end Max.Hypotheses.PolyMax.ComplexDegree.Angular
