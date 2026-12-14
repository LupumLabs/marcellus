import Navier.Semantics.FreeSurfaceGraphStressRows

/-! The actual physical tensor is defined rowwise through the concrete vector
Piola formula. On the admitted chart it is exactly J^-1 A Z A^T. The extension
at zero-depth points is immaterial and receives no symmetry/equilibrium claim. -/
namespace Navier.Semantics.FreeSurfaceGraphStressTransport
open FreeSurfaceGraphStressChart FreeSurfaceGraphStressDifferential
open FreeSurfaceGraphStressAlgebra FreeSurfaceGraphStressPiola FreeSurfaceGraphStressRows
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
noncomputable section

local instance realGroup : AddCommGroup ℝ :=
  (inferInstance : NontriviallyNormedField ℝ).toNormedField.toNormedCommRing.toAddCommGroup

def uncorrected (g : Chart) (Z : Point → Tensor) (p : Point) : Tensor :=
  fun i j => vectorPiola g (fun y => seedRow g Z y i) p j

theorem uncorrected_representation (g : Chart) (Z : Point → Tensor) (x : Point)
    (hj : jacobian g x≠0) : uncorrected g Z (phi g x)=pushforward g Z x := by
  ext i j
  change vectorPiola g (fun y => seedRow g Z y i) (phi g x) j=
    (jacobian g x)⁻¹*(∑ k, (∑ a, A g x i a*Z x a k)*A g x j k)
  fin_cases j <;>
    simp [vectorPiola,seedRow,psi_phi g x hj,jacobian_phi,phi_horizontal,A,Fin.sum_univ_succ]
  all_goals field_simp [hj]
  all_goals ring

theorem uncorrected_symmetric (g : Chart) (Z : Point → Tensor) (x : Point)
    (hj : jacobian g x≠0) (symmetric : (Z x).transpose=Z x) :
    (uncorrected g Z (phi g x)).transpose=uncorrected g Z (phi g x) := by
  rw [uncorrected_representation g Z x hj]
  exact pushforward_symmetric g Z x symmetric

theorem uncorrected_divergence (g : Chart) (Z : Point → Tensor)
    (dZ : Fin 3 → Fin 3 → Point →L[ℝ] ℝ) (x : Point)
    (hZ : ∀ a b, HasFDerivAt (fun y => Z y a b) (dZ a b) x)
    (hj : jacobian g x≠0) (i : Fin 3) :
    tensorDivergence (uncorrected g Z) (phi g x) i=
      ((∑ a, A g x i a*tensorDivergence Z x a)+
        (if i=2 then defect g Z x else 0))/jacobian g x := by
  have regular := fun b => (seedRow_differentiableAt g Z dZ x hZ i b).hasFDerivAt
  have transported := vectorPiola_divergence g (fun y => seedRow g Z y i)
    (fun b => fderiv ℝ (fun y => seedRow g Z y i b) x) x regular hj
  change vectorDivergence (vectorPiola g (fun y => seedRow g Z y i)) (phi g x)=_
  rw [transported,seedRow_divergence g Z dZ x hZ i]

theorem uncorrected_top_traction (g : Chart) (Z : Point → Tensor) (X : Horizontal)
    (hj : jacobian g (point X 0)≠0) :
    (uncorrected g Z (phi g (point X 0))).mulVec (normal g X)=
      (A g (point X 0)).mulVec ((Z (point X 0)).mulVec (basis 2)) := by
  rw [uncorrected_representation g Z (point X 0) hj]
  exact pushforward_top_traction g Z X hj

theorem uncorrected_vertical_differentiableAt (g : Chart) (Z : Point → Tensor)
    (dZ : Fin 3 → Fin 3 → Point →L[ℝ] ℝ) (x : Point)
    (hZ : ∀ a b, HasFDerivAt (fun y => Z y a b) (dZ a b) x)
    (hj : jacobian g x≠0) :
    DifferentiableAt ℝ (fun u => uncorrected g Z (line (phi g x) 2 u) 2 2) ((phi g x) 2) := by
  exact vectorPiola_vertical_differentiableAt g (fun y => seedRow g Z y 2)
    (fun b => fderiv ℝ (fun y => seedRow g Z y 2 b) x) x
    (fun b => (seedRow_differentiableAt g Z dZ x hZ 2 b).hasFDerivAt) hj

end
end Navier.Semantics.FreeSurfaceGraphStressTransport
