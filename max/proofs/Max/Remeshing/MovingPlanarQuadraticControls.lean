import Max.Remeshing.MovingPlanarQuadratic

namespace Max.MovingPlanar.QuadraticControls

set_option autoImplicit false


private def fixedOrigin : Trajectory := ⟨(0, 0), (0, 0)⟩
private def reverseX : Trajectory := ⟨(1, 0), (-1, 0)⟩
private def reverseY : Trajectory := ⟨(0, 1), (0, -1)⟩
private def flipTriangle : Quadratic := orientPoly fixedOrigin reverseX reverseY

theorem coincidentInteriorRoot :
    flipTriangle.eval (0 : ℚ) = 1 ∧ flipTriangle.eval (1 : ℚ) = 1 ∧
      flipTriangle.eval (1 / 2 : ℚ) = 0 ∧ flipTriangle.checkPositiveOn 0 1 = false := by
  decide +kernel

theorem intervalEndpoints :
    flipTriangle.checkPositiveOn 0 0 = true ∧
      flipTriangle.checkPositiveOn (1 / 2) (1 / 2) = false ∧
      flipTriangle.checkPositiveOn 1 0 = false := by decide +kernel

theorem passingDegrees :
    (Quadratic.mk 1 0 0).checkPositiveOn (-3) 3 = true ∧
      (Quadratic.mk 2 1 0).checkPositiveOn (-1) 3 = true ∧
      (Quadratic.mk 1 1 (-1)).checkPositiveOn 0 1 = true ∧
      (Quadratic.mk (9 / 8) (-4) 4).checkPositiveOn 0 1 = true := by decide +kernel

theorem convexExteriorVertexAndZero :
    (Quadratic.mk 0 0 1).checkPositiveOn 1 2 = true ∧
      (Quadratic.mk 0 0 1).checkPositiveOn 0 2 = false ∧
      (Quadratic.mk 0 0 0).checkIdenticallyZero = true ∧
      flipTriangle.checkIdenticallyZero = false := by decide +kernel

theorem negativeControls :
    (Quadratic.mk (-1) (-1) 1).checkNegativeOn 0 1 = true ∧
      flipTriangle.neg.checkNegativeOn 0 1 = false ∧
      (Quadratic.mk (-1) 0 0).checkNegativeOn 1 0 = false := by decide +kernel


end Max.MovingPlanar.QuadraticControls
