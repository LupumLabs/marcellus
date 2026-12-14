import Navier.Semantics.FreeSurfaceGraphStressDifferential

/-! The rowwise vector Piola identity derived by scalar chain/product rules
for the concrete graph. This is an intermediate identity; symmetry of tensor
transport and its curvature defect require the separate tensor argument. -/
namespace Navier.Semantics.FreeSurfaceGraphStressPiola
open FreeSurfaceGraphStressChart FreeSurfaceGraphStressDifferential
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
noncomputable section

local instance realGroup : AddCommGroup ℝ :=
  (inferInstance : NontriviallyNormedField ℝ).toNormedField.toNormedCommRing.toAddCommGroup

def vectorPiola (g : Chart) (q : Point → Point) (p : Point) : Point :=
  ![q (psi g p) 0/jacobian g p,
    q (psi g p) 1/jacobian g p,
    q (psi g p) 2+r g (psi g p)/jacobian g p*
      (g.slope (horizontal p) 0*q (psi g p) 0+
        g.slope (horizontal p) 1*q (psi g p) 1)]

def vectorDivergence (q : Point → Point) (x : Point) : ℝ :=
  ∑ i, coordinatePartial (fun y => q y i) i x

theorem vectorPiola_divergence (g : Chart) (q : Point → Point)
    (dq : Fin 3 → Point →L[ℝ] ℝ) (x : Point)
    (hq : ∀ i, HasFDerivAt (fun y => q y i) (dq i) x) (hj : jacobian g x≠0) :
    vectorDivergence (vectorPiola g q) (phi g x)=vectorDivergence q x/jacobian g x := by
  have qline := fun i j => pullback_line_hasDerivAt g (fun y => q y i) (dq i) x (hq i) hj j
  have denominator (j : Fin 3) : jacobian g (line (phi g x) j ((phi g x) j))≠0 := by
    simpa only [line_self,jacobian_phi] using hj
  have first := (qline 0 0).div (jacobian_line_hasDerivAt g (phi g x) 0) (denominator 0)
  have second := (qline 1 1).div (jacobian_line_hasDerivAt g (phi g x) 1) (denominator 1)
  have jv : HasDerivAt (fun u => jacobian g (line (phi g x) 2 u)) 0 ((phi g x) 2) := by
    simpa [slope3] using jacobian_line_hasDerivAt g (phi g x) 2
  have radial := inverse_depth_line_hasDerivAt g x hj
  have dotLine := ((qline 0 2).const_mul (g.slope (horizontal x) 0)).add
    ((qline 1 2).const_mul (g.slope (horizontal x) 1))
  have third := (qline 2 2).add ((radial.div jv (denominator 2)).mul dotLine)
  let d := fun i j => ∑ k, inverseA g x k j*coordinatePartial (fun y => q y i) k x
  have row0 : coordinatePartial (fun p => vectorPiola g q p 0) 0 (phi g x)=
      (d 0 0*jacobian g x-q x 0*(g.slope (horizontal x) 0/g.depth))/(jacobian g x)^2 := by
    simpa [coordinatePartial,vectorPiola,fromReference,line_self,psi_phi g x hj,
      jacobian_phi,phi_horizontal,slope3,d] using! first.deriv
  have row1 : coordinatePartial (fun p => vectorPiola g q p 1) 1 (phi g x)=
      (d 1 1*jacobian g x-q x 1*(g.slope (horizontal x) 1/g.depth))/(jacobian g x)^2 := by
    simpa [coordinatePartial,vectorPiola,fromReference,line_self,psi_phi g x hj,
      jacobian_phi,phi_horizontal,slope3,d] using! second.deriv
  have row2 : coordinatePartial (fun p => vectorPiola g q p 2) 2 (phi g x)=
      d 2 2+(1/(jacobian g x*g.depth)*jacobian g x/(jacobian g x)^2*
        (g.slope (horizontal x) 0*q x 0+g.slope (horizontal x) 1*q x 1)+
        r g x/jacobian g x*(g.slope (horizontal x) 0*d 0 2+g.slope (horizontal x) 1*d 1 2)) := by
    simpa [coordinatePartial,vectorPiola,fromReference,horizontal_line_vertical,
      phi_horizontal,line_self,psi_phi g x hj,jacobian_phi,d] using! third.deriv
  simp [vectorDivergence,Fin.sum_univ_succ]
  rw [row0,row1,row2]
  simp [inverseA,Fin.sum_univ_succ,d]
  field_simp [hj,ne_of_gt g.depth_pos]
  ring

theorem vectorPiola_vertical_differentiableAt (g : Chart) (q : Point → Point)
    (dq : Fin 3 → Point →L[ℝ] ℝ) (x : Point)
    (hq : ∀ i, HasFDerivAt (fun y => q y i) (dq i) x) (hj : jacobian g x≠0) :
    DifferentiableAt ℝ (fun u => vectorPiola g q (line (phi g x) 2 u) 2) ((phi g x) 2) := by
  have qline := fun i => pullback_line_hasDerivAt g (fun y => q y i) (dq i) x (hq i) hj 2
  have denominator : jacobian g (line (phi g x) 2 ((phi g x) 2))≠0 := by
    simpa only [line_self,jacobian_phi] using hj
  have jv : HasDerivAt (fun u => jacobian g (line (phi g x) 2 u)) 0 ((phi g x) 2) := by
    simpa [slope3] using jacobian_line_hasDerivAt g (phi g x) 2
  have radial := inverse_depth_line_hasDerivAt g x hj
  have dotLine := ((qline 0).const_mul (g.slope (horizontal x) 0)).add
    ((qline 1).const_mul (g.slope (horizontal x) 1))
  have third := (qline 2).add ((radial.div jv denominator).mul dotLine)
  simpa only [vectorPiola,fromReference,horizontal_line_vertical,phi_horizontal] using!
    third.differentiableAt

end
end Navier.Semantics.FreeSurfaceGraphStressPiola
