import Navier.FreeSurfaceResponseCurl.Projection.Load

/-! Linearity of the physical weak pairing for smooth finite velocity fields. -/

namespace Navier.FreeSurfaceResponseCurl.Projection

open Navier.FreeSurfaceResponse Transport
open scoped BigOperators

set_option autoImplicit false
set_option warningAsError true

noncomputable section

private theorem kineticPair_comm (p : Parameters) (u v : SlabVelocity) : kineticPair p u v = kineticPair p v u := by
  simp only [kineticPair, mul_comm]

theorem kineticPair_sum_left {ι : Type} [Fintype ι] (p : Parameters) (weight : ι → ℝ)
    (v : ι → SlabVelocity) (a : SlabVelocity) (sv : ∀ k, SmoothVelocity (v k)) (sa : SmoothVelocity a) :
    kineticPair p (fun z x i => ∑ k, weight k * v k z x i) a =
      ∑ k, weight k * kineticPair p (v k) a := by
  let f (k : ι) : SlabScalar := fun z x => weight k * ∑ i, v k z x i * a z x i
  have expand : (fun z x => ∑ i, (∑ k, weight k * v k z x i) * a z x i) =
      fun z x => ∑ k, f k z x := by
    funext z x
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [f, Finset.mul_sum, mul_assoc]
  have smooth (k : ι) : Continuous (packed (f k)) := by
    change Continuous (fun q => weight k * ∑ i, packed (fun z x => v k z x i) q * packed (fun z x => a z x i) q)
    exact (continuous_finsetSum _ fun i _ => ((sv k i).mul (sa i)).continuous).const_mul _
  rw [kineticPair, expand, columnMean_sum p f smooth]
  exact Finset.sum_congr rfl fun k _ => columnMean_const_mul p (weight k) _

theorem kineticPair_sum_right {ι : Type} [Fintype ι] (p : Parameters) (weight : ι → ℝ)
    (v : ι → SlabVelocity) (a : SlabVelocity) (sv : ∀ k, SmoothVelocity (v k)) (sa : SmoothVelocity a) :
    kineticPair p a (fun z x i => ∑ k, weight k * v k z x i) =
      ∑ k, weight k * kineticPair p a (v k) := by
  rw [kineticPair_comm, kineticPair_sum_left p weight v a sv sa]
  exact Finset.sum_congr rfl fun k _ => by rw [kineticPair_comm]

theorem basisVelocity_smooth (p : Parameters) (s : FreeSurfaceResponseDetail.Sector) (m : Fin 3)
    (ph : Fin 2) (i : Fin 8) : SmoothVelocity (basisVelocity p s m ph i) :=
  physicalVelocity_smooth p _ _

theorem activeVelocity_smooth (p : Parameters) (order : Order) (rate : RealRate) :
    SmoothVelocity (activeVelocity p order rate) := physicalVelocity_smooth p _ _

end
end Navier.FreeSurfaceResponseCurl.Projection
