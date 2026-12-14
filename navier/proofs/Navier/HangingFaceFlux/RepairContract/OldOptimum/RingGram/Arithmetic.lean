import Navier.HangingFaceFlux.RepairContract.FiniteComparison.SplitRT0.Moments

/-! Exact Gram and coupling matrices for five tensor curl tests on the parent square.
The cost matrix includes the physical change on all four pairs of half-size neighbors. -/

open scoped Matrix

namespace Navier.HangingFaceFlux.RepairContract.OldOptimum.RingGram

/-- The one-dimensional factor of a tensor test. -/
def axisShape {A : Type*} [CommRing A] (m : Fin 3) (x : A) : A :=
  x^3 * (1-x)^3 * (2*x-1)^m.val

/-- The coefficients of the three axis polynomials, in ascending degree. -/
def axisCoefficients : Fin 3 → Fin 9 → ℚ :=
  ![![0, 0, 0, 1, -3, 3, -1, 0, 0],
    ![0, 0, 0, -1, 5, -9, 7, -2, 0],
    ![0, 0, 0, 1, -7, 19, -25, 16, -4]]

def slopeCoefficients (m : Fin 3) (i : Fin 8) : ℚ :=
  (i.val + 1 : ℚ) * axisCoefficients m i.succ

/-- Exact integral of the product of coefficient polynomials between rational endpoints. -/
def axisProductMoment (a b : ℚ) {m n : ℕ} (p : Fin m → ℚ) (q : Fin n → ℚ) : ℚ :=
  ∑ i, ∑ j, p i * q j *
    ((b^(i.val+j.val+1) - a^(i.val+j.val+1)) / (i.val+j.val+1 : ℚ))

/-- The x and y degrees specify the order (0,0), (1,0), (0,1), (2,0), (0,2). -/
def testX : Fin 5 → Fin 3 := ![0, 1, 0, 2, 0]

def testY : Fin 5 → Fin 3 := ![0, 0, 1, 0, 2]

/-- The x-index of the half-square supporting a broken RT₀ basis function. -/
def cellX (j : Fin 16) : Fin 2 := ⟨j.val / 8, by omega⟩

/-- The y-index of the half-square supporting a broken RT₀ basis function. -/
def cellY (j : Fin 16) : Fin 2 := ⟨j.val / 4 % 2, by omega⟩

/-- Pairwise moments of the factors on the unit interval. -/
def axisMass : Matrix (Fin 3) (Fin 3) ℚ :=
  ![![1/12012, 0, 1/180180], ![0, 1/180180, 0], ![1/180180, 0, 1/1021020]]

/-- Pairwise moments of the derivatives on the unit interval. -/
def axisStiffness : Matrix (Fin 3) (Fin 3) ℚ :=
  ![![1/770, 0, -1/30030], ![0, 3/10010, 0], ![-1/30030, 0, 1/18018]]

/-- Moments of the factors on each half-interval. -/
def axisMean : Matrix (Fin 2) (Fin 3) ℚ :=
  ![![1/280, -1/1024, 1/2520], ![1/280, 1/1024, 1/2520]]

/-- Moments weighted by the local RT₀ slope coordinate on each half-interval. -/
def axisCentered : Matrix (Fin 2) (Fin 3) ℚ :=
  ![![29/17920, -59/322560, 1/161280], ![-29/17920, -59/322560, -1/161280]]

/-- Moments of the derivatives on each half-interval. -/
def axisDerivative : Matrix (Fin 2) (Fin 3) ℚ :=
  ![![1/64, 0, 0], ![-1/64, 0, 0]]

/-- The Gram matrix of the tensor curls. -/
def S : Matrix (Fin 5) (Fin 5) ℚ := fun i j =>
  axisStiffness (testX i) (testX j) * axisMass (testY i) (testY j) +
    axisMass (testX i) (testX j) * axisStiffness (testY i) (testY j)

/-- Coupling of the curls (∂y ψ, -∂x ψ) with the broken RT₀ basis. -/
def B : Matrix (Fin 5) (Fin 16) ℚ := fun i j =>
  match j.val % 4 with
  | 0 => axisMean (cellX j) (testX i) * axisDerivative (cellY j) (testY i)
  | 1 => axisCentered (cellX j) (testX i) * axisDerivative (cellY j) (testY i)
  | 2 => -(axisDerivative (cellX j) (testX i) * axisMean (cellY j) (testY i))
  | _ => -(axisDerivative (cellX j) (testX i) * axisCentered (cellY j) (testY i))

/-- The face data of the quotient coordinates, converted to local RT₀ coefficients. -/
private def quotientCoefficients (y : Fin 5 → ℚ) (j : Fin 16) : ℚ :=
  let a := y 1 + y 2 - y 3
  let b := y 1 + y 2 + y 3
  let c := -y 1 + y 2 + y 4
  let d := -y 1 + y 2 - y 4
  let e := y 0 + c
  let sides : Fin 2 → Fin 2 → Fin 4 → ℚ :=
    ![![![a, e, c, a+c-e], ![-a, c-d-e, a+c-e, d]],
      ![![e, b, -c, e-b-c], ![c-d-e, -b, e-b-c, -d]]]
  let s := sides (cellX j) (cellY j)
  match j.val % 4 with
  | 0 => (s 0 + s 1) / 2
  | 1 => (s 1 - s 0) / 2
  | 2 => (s 2 + s 3) / 2
  | _ => (s 3 - s 2) / 2

/-- Columns for the center, symmetric midpoints, even difference, odd vertical sides,
and odd horizontal sides, in this order. -/
def R : Matrix (Fin 16) (Fin 5) ℚ :=
  ![![1/2, 0, 1, -1/2, 1/2],
    ![1/2, -1, 0, 1/2, 1/2],
    ![-1/2, 0, 1, -1/2, 1/2],
    ![-1/2, 1, 0, -1/2, -1/2],
    ![-1/2, 0, -1, 1/2, 1/2],
    ![-1/2, 1, 0, -1/2, 1/2],
    ![-1/2, 0, 1, -1/2, -1/2],
    ![1/2, -1, 0, 1/2, -1/2],
    ![1/2, 0, 1, 1/2, 1/2],
    ![-1/2, 1, 0, 1/2, -1/2],
    ![1/2, 0, -1, -1/2, -1/2],
    ![1/2, -1, 0, -1/2, 1/2],
    ![-1/2, 0, -1, -1/2, 1/2],
    ![1/2, -1, 0, -1/2, -1/2],
    ![1/2, 0, -1, -1/2, 1/2],
    ![-1/2, 1, 0, 1/2, 1/2]]

/-- Coupling of the tensor curls with the quotient coordinates. -/
def J : Matrix (Fin 5) (Fin 5) ℚ := B * R

/-- Cost on all four pairs of half-size neighbors in quotient coordinates. -/
def neighborDiagonal : Fin 5 → ℚ := ![0, 4/3, 4/3, 2/3, 2/3]

/-- Parent and neighbor cost in quotient coordinates. -/
def N : Matrix (Fin 5) (Fin 5) ℚ :=
  Rᵀ * FiniteComparison.SplitRT0.G * R + Matrix.diagonal neighborDiagonal

/-- Coefficients of the curl test projection for each quotient direction. -/
def Y : Matrix (Fin 5) (Fin 5) ℚ :=
  ![![23778199445/16349184, -7883600725/8174592, 0, 0, 0],
    ![0, 0, 0, 715715/928, 0],
    ![0, 0, 0, 0, 715715/928],
    ![24249139915/21798912, 7677474805/10899456, 12167155/3072, 0, 0],
    ![24249139915/21798912, 7677474805/10899456, -12167155/3072, 0, 0]]

/-- The squared constant for the physical one-ring cost. -/
def comparisonConstant : ℚ := 100

/-- The upper triangular factor of the rational comparison matrix. -/
def F : Matrix (Fin 5) (Fin 5) ℚ :=
  ![![1, -11721871122922/19812609737269, 0, 0, 0],
    ![0, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0],
    ![0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 1]]

/-- The five rational pivots of the factorization. -/
def D : Fin 5 → ℚ :=
  ![19812609737269/401797545984, 61483001048051/317001755796304,
    7216265/442368, 154873/267264, 154873/267264]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem axisMass_eq_moment : ∀ i j, axisMass i j =
    axisProductMoment 0 1 (axisCoefficients i) (axisCoefficients j) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem axisStiffness_eq_moment : ∀ i j, axisStiffness i j =
    axisProductMoment 0 1 (slopeCoefficients i) (slopeCoefficients j) := by
  decide +kernel

theorem axisMean_eq_moment : ∀ c i, axisMean c i =
    axisProductMoment ((c.val : ℚ) / 2) ((c.val : ℚ) / 2 + 1/2)
      (axisCoefficients i) (![1] : Fin 1 → ℚ) := by
  decide +kernel

theorem axisCentered_eq_moment : ∀ c i, axisCentered c i =
    axisProductMoment ((c.val : ℚ) / 2) ((c.val : ℚ) / 2 + 1/2)
      (axisCoefficients i) (![-4 * ((c.val : ℚ) / 2) - 1, 4] : Fin 2 → ℚ) := by
  decide +kernel

theorem axisDerivative_eq_moment : ∀ c i, axisDerivative c i =
    axisProductMoment ((c.val : ℚ) / 2) ((c.val : ℚ) / 2 + 1/2)
      (slopeCoefficients i) (![1] : Fin 1 → ℚ) := by
  decide +kernel

theorem R_column : ∀ j k, R j k = quotientCoefficients (Pi.single k (1 : ℚ)) j := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem normal_equation : S * Y = J := by
  apply Matrix.ext
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem comparison_factor :
    comparisonConstant • (Jᵀ * Y) - N = Fᵀ * Matrix.diagonal D * F := by
  apply Matrix.ext
  decide +kernel

theorem pivots_positive : ∀ i, 0 < D i := by
  decide +kernel

end Navier.HangingFaceFlux.RepairContract.OldOptimum.RingGram
