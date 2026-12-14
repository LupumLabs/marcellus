import Navier.Semantics.FreeSurfaceGraphStressChart

/-! Exact tensor algebra for this chart and the physical top traction density.
The determinant power is minus one. The vertical correction is separate from
the vector Piola map and from a pressure-null work projection. -/
namespace Navier.Semantics.FreeSurfaceGraphStressAlgebra
open FreeSurfaceGraphStressChart Matrix
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
noncomputable section

def pushforward (g : Chart) (Z : Point → Tensor) (x : Point) : Tensor :=
  (jacobian g x)⁻¹ • (A g x*Z x*(A g x).transpose)

def mapHessian (g : Chart) (x : Point) : Tensor :=
  !![r g x*g.hessian (horizontal x) 0 0,r g x*g.hessian (horizontal x) 0 1,
      g.slope (horizontal x) 0/g.depth;
    r g x*g.hessian (horizontal x) 1 0,r g x*g.hessian (horizontal x) 1 1,
      g.slope (horizontal x) 1/g.depth;
    g.slope (horizontal x) 0/g.depth,g.slope (horizontal x) 1/g.depth,0]

def defect (g : Chart) (Z : Point → Tensor) (x : Point) : ℝ :=
  ∑ i, ∑ j, mapHessian g x i j*Z x i j

def verticalTensor (c : ℝ) : Tensor := fun i j => if i=2 ∧ j=2 then c else 0

theorem pushforward_symmetric (g : Chart) (Z : Point → Tensor) (x : Point)
    (symmetric : (Z x).transpose=Z x) :
    (pushforward g Z x).transpose=pushforward g Z x := by
  simp only [pushforward,transpose_smul,transpose_mul,transpose_transpose,symmetric]
  rw [Matrix.mul_assoc]

theorem verticalTensor_symmetric (c : ℝ) : (verticalTensor c).transpose=verticalTensor c := by
  ext i j
  simp only [verticalTensor,transpose_apply,and_comm]

theorem verticalTensor_zero : verticalTensor 0=0 := by
  ext i j
  simp [verticalTensor]

/-- Traction is force per horizontal area here: multiplication by the
unnormalized physical normal retains the actual-area factor. -/
theorem pushforward_top_traction (g : Chart) (Z : Point → Tensor) (X : Horizontal)
    (hj : jacobian g (point X 0)≠0) :
    (pushforward g Z (point X 0)).mulVec (normal g X)=
      (A g (point X 0)).mulVec ((Z (point X 0)).mulVec (basis 2)) := by
  funext i
  change (∑ j, ((jacobian g (point X 0))⁻¹*
      (∑ k, (∑ a, A g (point X 0) i a*Z (point X 0) a k)*A g (point X 0) j k))*
        normal g X j)=
    ∑ k, A g (point X 0) i k*(∑ j, Z (point X 0) k j*basis 2 j)
  simp only [Fin.sum_univ_succ,A,r,horizontal_point]
  fin_cases i <;>
    simp [normal,point,basis]
  all_goals dsimp [point] at hj
  all_goals field_simp [hj]
  all_goals ring

theorem corrected_top_traction (g : Chart) (Z : Point → Tensor) (X : Horizontal)
    (hj : jacobian g (point X 0)≠0) :
    (pushforward g Z (point X 0)+verticalTensor 0).mulVec (normal g X)=
      (A g (point X 0)).mulVec ((Z (point X 0)).mulVec (basis 2)) := by
  rw [verticalTensor_zero,add_zero]
  exact pushforward_top_traction g Z X hj

theorem defect_expansion (g : Chart) (Z : Point → Tensor) (x : Point)
    (symmetric : (Z x).transpose=Z x) :
    defect g Z x=
      r g x*(g.hessian (horizontal x) 0 0*Z x 0 0+
        g.hessian (horizontal x) 0 1*Z x 0 1+
        g.hessian (horizontal x) 1 0*Z x 1 0+
        g.hessian (horizontal x) 1 1*Z x 1 1)+
      (2/g.depth)*(g.slope (horizontal x) 0*Z x 0 2+
        g.slope (horizontal x) 1*Z x 1 2) := by
  have z20 : Z x 2 0=Z x 0 2 := congrFun (congrFun symmetric 0) 2
  have z21 : Z x 2 1=Z x 1 2 := congrFun (congrFun symmetric 1) 2
  simp [defect,mapHessian,Fin.sum_univ_succ,z20,z21]
  ring

end
end Navier.Semantics.FreeSurfaceGraphStressAlgebra
