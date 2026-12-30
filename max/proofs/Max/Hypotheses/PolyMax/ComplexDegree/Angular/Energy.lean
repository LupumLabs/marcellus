import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Cells
import Mathlib.Algebra.Order.Chebyshev

/-! # Counting equal labels on a finite list -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Angular

open Filter Topology
open Annulus

set_option autoImplicit false
noncomputable section

open Finset

variable {m : ℕ} {β : Type*} [DecidableEq β]

def collisions (f : Fin m → β) : ℝ :=
  ∑ u : Fin m × Fin m, if f u.1 = f u.2 then 1 else 0

private def size (f : Fin m → β) (b : β) := (univ.filter fun i => f i = b).card

private theorem fibers (f : Fin m → β) :
    collisions f = ∑ b ∈ univ.image f, (size f b : ℝ)^2 := by
  have sub : ∀ i ∈ (univ : Finset (Fin m)), f i ∈ univ.image f :=
    fun i hi => mem_image_of_mem _ hi
  have each (i) : (∑ j, if f i = f j then (1:ℝ) else 0) = size f (f i) := by
    simp_rw [eq_comm (a := f i)]
    exact sum_boole _ _
  rw [collisions,Fintype.sum_prod_type]
  simp_rw [each]
  rw [← sum_fiberwise_of_maps_to' sub (fun b => (size f b : ℝ))]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_const,nsmul_eq_mul,sq]
  rfl

theorem collision_bound (f : Fin m → β) {K : ℕ} (bound : (univ.image f).card ≤ K) :
    (m:ℝ)^2 ≤ K * collisions f := by
  have total : (∑ b ∈ univ.image f, (size f b : ℝ)) = m := by
    rw [← Nat.cast_sum]
    simp only [size,← card_eq_sum_card_image,card_univ,Fintype.card_fin]
  rw [fibers,← total]
  exact (sq_sum_le_card_mul_sum_sq (s := univ.image f) (f := fun b => (size f b : ℝ))).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bound) (sum_nonneg fun _ _ => sq_nonneg _))

end
end Max.Hypotheses.PolyMax.ComplexDegree.Angular
