import Max.Hypotheses.PolyMax.Height.Dependence.Basic
import Max.Hypotheses.PolyMax.Basic

/-! # Squared-strength coordinates for the incidence map

At an equilibrium let `w i` be the signed inverse-cube weight and
`v i` its contribution to the field. Eliminate the zeroth contribution
using the zero sum. The three vacated slots hold the equilibrium point.
-/

namespace Max.Hypotheses.PolyMax.Height

open Electrostatics Finset MvPolynomial

set_option autoImplicit false
noncomputable section

abbrev Slot (n : ℕ) := Fin n × Option (Fin 3)

variable {n : ℕ}

def parameters (p : Fin n → Space) (q : Fin n → ℝ) (a : Slot n) : ℝ :=
  a.2.elim (q a.1) (fun k => p a.1 k)

@[simp] theorem card_slot (n : ℕ) : Fintype.card (Slot n) = 4*n := by
  simp [Slot,mul_comm]

namespace Incidence

def w (i : Fin n) : Poly (Slot n) := X (i,none)

theorem degree_w (i : Fin n) : (w i).totalDegree ≤ 1 := (totalDegree_X _).le

theorem weight_w (i : Fin n) : Height.weight (w i) ≤ 1 := (weight_X _).le

variable [NeZero n]

def v (i : Fin n) (k : Fin 3) : Poly (Slot n) :=
  if i = 0 then -∑ j ∈ univ.erase (0 : Fin n), X (j,some k) else X (i,some k)

def Z (i : Fin n) : Poly (Slot n) := ∑ k, v i k ^ 2

theorem degree_v (i : Fin n) (k : Fin 3) : (v i k).totalDegree ≤ 1 := by
  unfold v
  split
  · rw [totalDegree_neg]
    exact totalDegree_finsetSum_le (fun _ _ => (totalDegree_X _).le)
  exact (totalDegree_X _).le

theorem weight_v (i : Fin n) (k : Fin 3) : Height.weight (v i k) ≤ n := by
  unfold v
  split
  · rw [weight_neg]
    refine (weight_sum_le _ _).trans ?_
    simp
  rw [weight_X]
  exact NeZero.one_le

theorem degree_Z (i : Fin n) : (Z i).totalDegree ≤ 2 := by
  refine totalDegree_finsetSum_le fun k _ => (totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left 2 (degree_v i k)

theorem weight_Z (i : Fin n) : Height.weight (Z i) ≤ 3*n^2 := by
  refine (weight_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 3, n^2 := sum_le_sum fun k _ =>
      (weight_pow_le _ _).trans (Nat.pow_le_pow_left (weight_v i k) _)
    _ = _ := by simp

end Incidence
end
end Max.Hypotheses.PolyMax.Height
