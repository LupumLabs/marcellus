import Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallData
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Basic

/-! # Exact arithmetic of the six-site example

All tests here use rationals. Positive distances, all four force equations,
both Hessian traces and both strict principal minor inequalities are checked
at the given coordinates. The interpretation in the real jet space follows
separately.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallCheck

open SmallData

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

def params : Fin 6 → ℚ × ℚ :=
  ![(4,13),(1,21),(4/5,1/60),(359/90,701/54),(1 + 1/22617,3779/180),(1084/75,723/50)]

def point (z : ℚ × ℚ) :=
  let f (a : ℚ) := (a - 1 / a) / 2
  let d := f z.1 - f z.2
  (f z.1 / d,1 / d)

theorem reproduce : ∀ i, 0 < (data i).den ∧ point (params i) = site i := by decide +kernel

theorem signs :
    strength 0 < 0 ∧ strength 1 < 0 ∧ ∀ i, i ≠ 0 → i ≠ 1 → 0 < strength i := by decide +kernel

theorem injective : ∀ i j, site i = site j → i = j := by decide +kernel

/-- Projection along a fixed normal to the marked line. -/
def score (x y : ℚ) := -12863 * x + 42900 * y

theorem orientation :
    score (site 0).1 (site 0).2 = -4095 ∧ score (site 1).1 (site 1).2 = -4095 ∧
    score 0 0 = 0 ∧ score 1 0 = -12863 := by decide +kernel

def dx (t : ℚ) (i : Fin 6) := (site i).1 - t
def dy (i : Fin 6) := (site i).2

def gradX (t : ℚ) (r : Fin 6 → ℚ) := ∑ i, strength i * (dx t i / r i ^ 3)
def gradY (r : Fin 6 → ℚ) := ∑ i, strength i * (dy i / r i ^ 3)

def xx (t : ℚ) (r : Fin 6 → ℚ) := ∑ i, strength i * (dx t i ^ 2 / r i ^ 5)
def xy (t : ℚ) (r : Fin 6 → ℚ) := ∑ i, strength i * (dx t i * dy i / r i ^ 5)
def yy (r : Fin 6 → ℚ) := ∑ i, strength i * (dy i ^ 2 / r i ^ 5)

/-- For S in the last three entries, the actual Hessian is 3S − tr(S) I. -/
def Pass (t : ℚ) (r : Fin 6 → ℚ) (trace : ℚ) : Prop :=
  (∀ i, 0 < r i ∧ r i ^ 2 = dx t i ^ 2 + dy i ^ 2) ∧
    gradX t r = 0 ∧ gradY r = 0 ∧ xx t r + yy r = trace ∧
    2 * xx t r - yy r < 0 ∧
    (3 * xy t r) ^ 2 < (2 * xx t r - yy r) * (2 * yy r - xx t r)

theorem first : Pass 0 (fun i => (distances i).1) (-4400) := by unfold Pass; decide +kernel

theorem second : Pass 1 (fun i => (distances i).2) (-2) := by unfold Pass; decide +kernel

end Max.Hypotheses.PolyMax.Scratch.Maxima.Duality.SmallCheck
