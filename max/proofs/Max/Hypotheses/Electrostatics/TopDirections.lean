import Max.Hypotheses.Electrostatics.SphereBalance
import Max.Hypotheses.Electrostatics.SpherePadding
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Directions that change only the highest prescribed degree -/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial

set_option autoImplicit false
noncomputable section

open Module

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {D : ℕ}

variable (V D) in
private def lower : restrictions V (D - 1) →ₗ[ℝ] restrictions V D :=
  Submodule.inclusion (Submodule.map_mono (mono (Nat.sub_le D 1)))

variable (V D) in
def topDirections : Submodule ℝ (Dual ℝ (restrictions V D)) :=
  (LinearMap.range (lower V D)).dualAnnihilator

theorem topDirections_finrank [FiniteDimensional ℝ V] (dim : finrank ℝ V = 3) (hd : 1 ≤ D) :
    finrank ℝ (topDirections V D) = 2 * D + 1 := by
  haveI := (restrictions_dimension dim D).1
  haveI := (restrictions_dimension dim (D - 1)).1
  have inj : Function.Injective (lower V D) := Submodule.inclusion_injective _
  have rank := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range (lower V D))
  rw [LinearMap.finrank_range_of_inj inj, restrictions_finrank dim, restrictions_finrank dim,
    Nat.sub_add_cancel hd] at rank
  unfold topDirections
  exact Nat.add_left_cancel (rank.trans (by ring))

theorem vanishes_lower (L : topDirections V D) {f : V → ℝ}
    (hf : f ∈ space V (D - 1)) (h : f ∈ space V D) : L.val (restrict h) = 0 :=
  (Submodule.mem_dualAnnihilator L.val).mp L.property _
    (LinearMap.mem_range_self (lower V D) (restrict hf))

/-- Lift one prescribed direction before imposing positivity or regularity. -/
theorem Unisolvent.lift_direction {ι : Type*} [Fintype ι] {p : ι → V}
    (grid : Unisolvent p (2 * D + 3)) (L : topDirections V D) :
    ∃ a : ι → ℝ, ∀ f : V → ℝ, ∀ hf : f ∈ space V D,
      ∑ i, a i * f (p i) = L.val (restrict hf) := by
  have small : Unisolvent p D := fun f hf => grid f (mono (by omega : D ≤ 2 * D + 3) hf)
  let R : space V D →ₗ[ℝ] restrictions V D :=
    (LinearMap.funLeft ℝ ℝ Subtype.val).restrict (fun _ hf => Submodule.mem_map_of_mem hf)
  obtain ⟨a, ha⟩ := small.represent (L.val.comp R) (by
    intro f hz
    have eq : R f = 0 := Subtype.ext (funext fun x => hz x.val x.property)
    rw [LinearMap.comp_apply, eq, map_zero])
  exact ⟨a, fun f hf => ha ⟨f, hf⟩⟩

end
end Max.Hypotheses.Electrostatics.SpherePolynomial
