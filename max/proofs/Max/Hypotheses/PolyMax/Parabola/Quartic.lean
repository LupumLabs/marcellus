import Max.Hypotheses.PolyMax.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Squared distances to a parabola in three dimensions -/

namespace Max.Hypotheses.PolyMax.Parabola

open Electrostatics Polynomial Set
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {x y : Space}

def site (t : ℝ) : Space := !₂[t,t^2,0]

theorem site_injective : Function.Injective site :=
  fun _ _ h => congrArg (fun p : Space => p 0) h

theorem away (off : x 2 ≠ 0) (t : ℝ) : x ≠ site t := by
  intro h
  exact off (congrArg (fun p : Space => p 2) h)

def quartic (x : Space) : ℝ[X] :=
  X^4 + (C (1-2*x 1) * X^2 + C (-2*x 0) * X + C (x 0^2+x 1^2+x 2^2))

theorem shape (x : Space) : (quartic x).Monic ∧ (quartic x).natDegree = 4 := by
  unfold quartic
  have lt : (C (1-2*x 1) * X^2 + C (-2*x 0) * X + C (x 0^2+x 1^2+x 2^2)).natDegree <
      (X^4 : ℝ[X]).natDegree := by
    rw [natDegree_X_pow]
    compute_degree!
  exact ⟨(monic_X_pow 4).add_of_left (degree_lt_degree lt),
    (natDegree_add_eq_left_of_natDegree_lt lt).trans (natDegree_X_pow _)⟩

theorem cubic_zero (x : Space) : (quartic x).coeff 3 = 0 := by
  simp only [quartic,coeff_add,coeff_C_mul,coeff_X,coeff_X_pow,coeff_C]
  norm_num

theorem eval_quartic (x : Space) (t : ℝ) : (quartic x).eval t = dist x (site t)^2 := by
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq]
  simp [quartic,Fin.sum_univ_three,site,Matrix.cons_val_two]
  ring

theorem positive (off : x 2 ≠ 0) (t : ℝ) : 0 < (quartic x).eval t := by
  rw [eval_quartic]
  exact pow_pos (dist_pos.mpr (away off t)) _

theorem cube (x : Space) (t : ℝ) : (quartic x).eval t ^ (3/2 : ℝ) = dist x (site t)^3 := by
  rw [eval_quartic,← Real.rpow_natCast_mul dist_nonneg]
  norm_num

/-- The only ambiguity of the polynomial is reflection in the plane of the sites. -/
theorem quartic_eq_iff : quartic x = quartic y ↔
    x 0 = y 0 ∧ x 1 = y 1 ∧ (x 2 = y 2 ∨ x 2 = -y 2) := by
  constructor
  · intro h
    have eq (t : ℝ) := congrArg (eval t) h
    have z := eq 0
    have a := eq 1
    have b := eq (-1)
    simp only [quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C] at z a b
    have f : x 0 = y 0 := by linarith
    have g : x 1 = y 1 := by linarith
    rw [f,g] at z
    exact ⟨f,g,sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)⟩
  rintro ⟨f,g,h⟩
  rw [quartic,quartic,f,g,sq_eq_sq_iff_eq_or_eq_neg.mpr h]

end
end Max.Hypotheses.PolyMax.Parabola
