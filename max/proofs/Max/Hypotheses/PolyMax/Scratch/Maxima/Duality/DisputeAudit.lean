import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DisputeData
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Basic

/-! # Direct rational verification of the ten-site example

These checks use the unscaled coordinates. They evaluate the Cartesian
gradient and Hessian of q / r directly at each of the two observations.
The integer checker and the symmetric moment change of variables are
independent of this calculation.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DisputeAudit

open DisputeData

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

/-- Oriented side of (t, 0) measured from the two negative sites in order. -/
def side (t : ℚ) :=
  ((site 1).1 - (site 0).1) * (0 - (site 0).2) -
  ((site 1).2 - (site 0).2) * (t - (site 0).1)

def parametrized (a b : ℚ) :=
  let p (x : ℚ) := (x - 1 / x) / 2
  (p a / (p a - p b), 1 / (p a - p b))

def params : Fin 10 → ℚ × ℚ :=
  let h : ℚ := 1 / 1024
  ![(4, 13), (1, 21), (4/5, 1/60), (3/5, 1/60), (4-h, 13), (4, 13-h),
    (1+h, 21), (1, 21-h), (1+h, 1), (2-h, 2)]

theorem reproduce : ∀ i, site i = parametrized (params i).1 (params i).2 := by decide +kernel

theorem geometry :
    (∀ i, 0 < (data i).den ∧ 0 < (distances i).1 ∧ 0 < (distances i).2 ∧
      (site i).1 ^ 2 + (site i).2 ^ 2 = (distances i).1 ^ 2 ∧
      ((site i).1 - 1) ^ 2 + (site i).2 ^ 2 = (distances i).2 ^ 2) ∧
    (∀ i j, i ≠ j → site i ≠ site j) ∧
    (∀ i, if i.val ≤ 1 then strength i < 0 else 0 < strength i) ∧
    0 < side 0 ∧ side 1 < 0 := by decide +kernel

/-- The two components of the gradient vanish and the Hessian is −I. -/
def jets (a : ℚ) (r : Fin 10 → ℚ) : Prop :=
  let x i := (site i).1 - a
  let y i := (site i).2
  (∑ i, strength i * (x i / r i ^ 3)) = 0 ∧
  (∑ i, strength i * (y i / r i ^ 3)) = 0 ∧
  (∑ i, strength i * ((3 * x i ^ 2 - r i ^ 2) / r i ^ 5)) = -1 ∧
  (∑ i, strength i * ((3 * x i * y i) / r i ^ 5)) = 0 ∧
  (∑ i, strength i * ((3 * y i ^ 2 - r i ^ 2) / r i ^ 5)) = -1

theorem at_first : jets 0 (fun i => (distances i).1) := by unfold jets; decide +kernel

theorem at_second : jets 1 (fun i => (distances i).2) := by unfold jets; decide +kernel

end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.DisputeAudit
