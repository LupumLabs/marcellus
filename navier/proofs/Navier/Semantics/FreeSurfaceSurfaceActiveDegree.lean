import Navier.Semantics.FreeSurfaceSurfaceActiveStress
import Navier.Semantics.FreeSurfacePoloidalTriadTensorPolynomial

/-! Constructive degree bounds for the fixed-reference auxiliary stress.
The moving-graph evaluation is outside this finite polynomial interface. -/
namespace Navier.Semantics.FreeSurfaceSurfaceActiveDegree
open FreeSurfaceSurfaceActiveAlgebra FreeSurfaceSurfaceActiveConvection
open FreeSurfaceSurfaceActiveProfiles FreeSurfaceSurfaceActiveStress FreeSurfaceSurfaceActiveWork
open FreeSurfacePoloidalTriadStress (Profile evaluate primitive doublePrimitive depthPolynomial
  primitiveCoefficients doublePrimitiveCoefficients primitive_depth_polynomial doublePrimitive_depth_polynomial)
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

def constantDepth (x : ℝ) : Fin 7 → ℝ := fun d => if d.val=0 then x else 0
def meanDepth (a : Coeff) : Fin 7 → ℝ :=
  ![(a 4^2+a 5^2)/2,0,0,0,-((a 4-a 3)^2+a 5^2)/2,-a 3*(a 4-a 3),-a 3^2/2]
def profileDepth (a b : Coeff) (z n : Height) (s : Shear) (i j : Fin 3) : Mode → Fin 7 → ℝ
  | none => fun d => if i=2 ∧ j=2 then meanDepth a d else 0
  | some m => fun d =>
    if i=2 ∧ j=2 then primitiveCoefficients (verticalCoefficients a b m) d+
      ∑ h : Fin 2,(FreeSurfaceSurfaceActiveSpectrum.wave m.castSucc h:ℝ)*
        doublePrimitiveCoefficients (horizontalCoefficients a b m h.castSucc) d-
          constantDepth (boundaryCosine z n m) d
    else if j=2 then primitiveCoefficients (horizontalCoefficients a b m i) d-
      constantDepth (boundarySine s m i) d
    else if i=2 then primitiveCoefficients (horizontalCoefficients a b m j) d-
      constantDepth (boundarySine s m j) d else 0

theorem profile_depth_polynomial (a b : Coeff) (z n : Height) (s : Shear)
    (i j : Fin 3) (m : Mode) (r : ℝ) :
    profile a b z n s i j m r=depthPolynomial (profileDepth a b z n s i j m) r := by
  cases m <;> fin_cases i <;> fin_cases j <;>
    simp [profile,profileDepth,verticalProfile,primitive_depth_polynomial,doublePrimitive_depth_polynomial,
      depthPolynomial,constantDepth,meanDepth,meanPotential,firstVertical,secondVertical,
      FreeSurfacePoloidalTriadAlgebra.f,Fin.sum_univ_succ] <;> ring

theorem horizontal_affine_quadratic (a b c : Coeff) (m : Fin 8) (i : Fin 3) (d : Fin 5) (t : ℝ) :
    horizontalCoefficients (a+t • c) b m i d=horizontalCoefficients a b m i d+
      t*(horizontalCoefficients (a+c) b m i d-horizontalCoefficients (a-c) b m i d)/2+
      t^2*(horizontalCoefficients (a+c) b m i d+horizontalCoefficients (a-c) b m i d-
        2*horizontalCoefficients a b m i d)/2 := by
  fin_cases m <;> fin_cases i <;> fin_cases d <;>
    simp [horizontalCoefficients] <;> ring <;> simp
theorem vertical_affine_quadratic (a b c : Coeff) (m : Fin 8) (d : Fin 5) (t : ℝ) :
    verticalCoefficients (a+t • c) b m d=verticalCoefficients a b m d+
      t*(verticalCoefficients (a+c) b m d-verticalCoefficients (a-c) b m d)/2+
      t^2*(verticalCoefficients (a+c) b m d+verticalCoefficients (a-c) b m d-
        2*verticalCoefficients a b m d)/2 := by
  fin_cases m <;> fin_cases d <;> simp [verticalCoefficients] <;> ring <;> simp

theorem primitive_quadratic (P : ℝ → Profile)
    (hP : ∀ t d,P t d=P 0 d+t*(P 1 d-P (-1) d)/2+t^2*(P 1 d+P (-1) d-2*P 0 d)/2)
    (t r : ℝ) :
    primitive (P t) r=primitive (P 0) r+t*(primitive (P 1) r-primitive (P (-1)) r)/2+
      t^2*(primitive (P 1) r+primitive (P (-1)) r-2*primitive (P 0) r)/2 := by
  unfold primitive
  simp_rw [hP t]
  simp [Fin.sum_univ_succ]
  ring
theorem doublePrimitive_quadratic (P : ℝ → Profile)
    (hP : ∀ t d,P t d=P 0 d+t*(P 1 d-P (-1) d)/2+t^2*(P 1 d+P (-1) d-2*P 0 d)/2)
    (t r : ℝ) :
    doublePrimitive (P t) r=doublePrimitive (P 0) r+t*(doublePrimitive (P 1) r-doublePrimitive (P (-1)) r)/2+
      t^2*(doublePrimitive (P 1) r+doublePrimitive (P (-1)) r-2*doublePrimitive (P 0) r)/2 := by
  unfold doublePrimitive
  simp_rw [hP t]
  simp [Fin.sum_univ_succ]
  ring

theorem horizontal_primitive_quadratic (a b c : Coeff) (m : Fin 8) (i : Fin 3) (t r : ℝ) :
    primitive (horizontalCoefficients (a+t • c) b m i) r=
      primitive (horizontalCoefficients a b m i) r+
        t*(primitive (horizontalCoefficients (a+c) b m i) r-
          primitive (horizontalCoefficients (a-c) b m i) r)/2+
        t^2*(primitive (horizontalCoefficients (a+c) b m i) r+
          primitive (horizontalCoefficients (a-c) b m i) r-
          2*primitive (horizontalCoefficients a b m i) r)/2 := by
  have h := primitive_quadratic (fun t => horizontalCoefficients (a+t • c) b m i)
    (by intro t d; simpa [sub_eq_add_neg] using horizontal_affine_quadratic a b c m i d t) t r
  simpa [sub_eq_add_neg] using h
theorem horizontal_doublePrimitive_quadratic (a b c : Coeff) (m : Fin 8) (i : Fin 3) (t r : ℝ) :
    doublePrimitive (horizontalCoefficients (a+t • c) b m i) r=
      doublePrimitive (horizontalCoefficients a b m i) r+
        t*(doublePrimitive (horizontalCoefficients (a+c) b m i) r-
          doublePrimitive (horizontalCoefficients (a-c) b m i) r)/2+
        t^2*(doublePrimitive (horizontalCoefficients (a+c) b m i) r+
          doublePrimitive (horizontalCoefficients (a-c) b m i) r-
          2*doublePrimitive (horizontalCoefficients a b m i) r)/2 := by
  have h := doublePrimitive_quadratic (fun t => horizontalCoefficients (a+t • c) b m i)
    (by intro t d; simpa [sub_eq_add_neg] using horizontal_affine_quadratic a b c m i d t) t r
  simpa [sub_eq_add_neg] using h
theorem vertical_primitive_quadratic (a b c : Coeff) (m : Fin 8) (t r : ℝ) :
    primitive (verticalCoefficients (a+t • c) b m) r=primitive (verticalCoefficients a b m) r+
      t*(primitive (verticalCoefficients (a+c) b m) r-primitive (verticalCoefficients (a-c) b m) r)/2+
      t^2*(primitive (verticalCoefficients (a+c) b m) r+primitive (verticalCoefficients (a-c) b m) r-
        2*primitive (verticalCoefficients a b m) r)/2 := by
  have h := primitive_quadratic (fun t => verticalCoefficients (a+t • c) b m)
    (by intro t d; simpa [sub_eq_add_neg] using vertical_affine_quadratic a b c m d t) t r
  simpa [sub_eq_add_neg] using h

/-- Height is quadratic independently; the prescribed loads and velocity rate
are fixed. No assertion about an actual moving graph is encoded here. -/
theorem profile_time_quadratic (a b c : Coeff) (z v w n : Height) (s : Shear)
    (i j : Fin 3) (m : Mode) (t r : ℝ) :
    profile (a+t • c) b (z+t • v+t^2 • w) n s i j m r=profile a b z n s i j m r+
      t*(profile (a+c) b (z+v+w) n s i j m r-profile (a-c) b (z-v+w) n s i j m r)/2+
      t^2*(profile (a+c) b (z+v+w) n s i j m r+profile (a-c) b (z-v+w) n s i j m r-
        2*profile a b z n s i j m r)/2 := by
  cases m with
  | none =>
    fin_cases i <;> fin_cases j <;>
      simp [profile,meanPotential,firstVertical,secondVertical]
    ring
  | some m =>
    have boundary : boundaryCosine (z+t • v+t^2 • w) n m=boundaryCosine z n m+
        t*(boundaryCosine (z+v+w) n m-boundaryCosine (z-v+w) n m)/2+
        t^2*(boundaryCosine (z+v+w) n m+boundaryCosine (z-v+w) n m-2*boundaryCosine z n m)/2 := by
      fin_cases m <;> simp [boundaryCosine] <;> ring
    fin_cases i <;> fin_cases j <;>
      simp [profile,verticalProfile,horizontal_primitive_quadratic,horizontal_doublePrimitive_quadratic,
        vertical_primitive_quadratic,boundary,Fin.sum_univ_succ] <;> ring

def profilePolynomial (a b c : Coeff) (z v w n : Height) (s : Shear)
    (i j : Fin 3) (m : Mode) : FreeSurfacePoloidalTriadTensorPolynomial.Polynomial :=
  ![profileDepth a b z n s i j m,
    fun d => (profileDepth (a+c) b (z+v+w) n s i j m d-
      profileDepth (a-c) b (z-v+w) n s i j m d)/2,
    fun d => (profileDepth (a+c) b (z+v+w) n s i j m d+
      profileDepth (a-c) b (z-v+w) n s i j m d-2*profileDepth a b z n s i j m d)/2]

/-- An actual 3×7 polynomial, retaining its constant shifted-mean coefficient. -/
theorem profilePolynomial_meaning (a b c : Coeff) (z v w n : Height) (s : Shear)
    (i j : Fin 3) (m : Mode) (t r : ℝ) :
    FreeSurfacePoloidalTriadTensorPolynomial.evaluate (profilePolynomial a b c z v w n s i j m) t r=
      profile (a+t • c) b (z+t • v+t^2 • w) n s i j m r := by
  rw [profile_time_quadratic]
  simp_rw [profile_depth_polynomial]
  simp [FreeSurfacePoloidalTriadTensorPolynomial.evaluate,profilePolynomial,depthPolynomial,Fin.sum_univ_succ]
  ring

end
end Navier.Semantics.FreeSurfaceSurfaceActiveDegree
