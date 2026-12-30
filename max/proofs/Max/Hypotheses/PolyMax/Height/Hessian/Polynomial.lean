import Max.Hypotheses.PolyMax.Height.Hessian.Physical
import Max.Hypotheses.PolyMax.Height.Incidence.Basic

/-! # The Hessian equation in incidence coordinates

The field contribution at label zero is eliminated using equilibrium.
A collinear specialization of the remaining contributions witnesses
that this extra equation is nontrivial for every array size at least two.
-/

namespace Max.Hypotheses.PolyMax.Height.Hessian

open Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} [NeZero n]

open Incidence Electrostatics

/-- The spatial field determinant with one common denominator cleared
from each row. -/
def poly (n : ℕ) [NeZero n] : Poly (Slot n) := (cleared (@w n) v Z).det

theorem evaluate (z : Slot n → ℝ) :
    value (poly n) z = (cleared (fun i => value (w i) z) (fun i a => value (v i a) z)
      (fun i => ∑ a, value (v i a) z ^ 2)).det := by
  have eq : value (poly n) z = (cleared (fun i => value (w i) z)
      (fun i a => value (v i a) z) (fun i => value (Z i) z)).det :=
    map_cleared (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) z) w v Z
  simpa only [Z,value_sum,value_pow] using eq

theorem poly_zero {p : Fin n → Space} {q : Fin n → ℝ} {x : Space}
    (hx : Equilibrium p q x) (deg : ¬ Nondegenerate p q x) {z : Slot n → ℝ}
    (hw : ∀ i, value (w i) z = Electrostatics.weight p q x i)
    (hv : ∀ i a, value (v i a) z = Electrostatics.weight p q x i * (x - p i) a) :
    value (poly n) z = 0 := by
  rw [evaluate,funext hw]
  exact physical_zero hx deg hv

theorem poly_ne (hn : 2 ≤ n) : poly n ≠ 0 := by
  let z : Slot n → ℝ := fun s => if s.2 = some 0 ∨ s.2 = none then 1 else 0
  let Y (i : Fin n) : ℝ := if i = 0 then -((n-1 : ℕ) : ℝ) else 1
  have nonzero (i) : Y i ≠ 0 := by
    unfold Y
    split
    · exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
    exact one_ne_zero
  have W (i) : value (w i) z = 1 := by simp [w,z]
  have V (i a) : value (v i a) z = if a = 0 then Y i else 0 := by
    by_cases hi : i = 0 <;> by_cases ha : a = 0 <;> simp [v,z,Y,hi,ha]
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,neg_sub]
  have sum (i) : (∑ a, value (v i a) z ^ 2) = Y i ^ 2 := by
    simp [V]
  intro h
  have hz : value (poly n) z = 0 := by rw [h,value_zero]
  rw [evaluate,funext W,funext sum,funext (fun i => funext (V i))] at hz
  exact axis Y nonzero hz

end
end Max.Hypotheses.PolyMax.Height.Hessian
