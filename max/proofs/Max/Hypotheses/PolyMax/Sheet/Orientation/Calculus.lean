import Max.Hypotheses.PolyMax.Sheet.Orientation.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Directional derivatives for the cleared ratio system

Only the force rows need the three special directions. The auxiliary
rows have simple formulas for arbitrary directions.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Orientation

open Relative Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {j : Fin n} {p : Fin n → Space} {q : Fin n → ℝ}
  {t : ℝ} {z : Point j}

private theorem scalar (u w : ℝ) :
    HasDerivAt (fun r : ℝ => u + r * w) w 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const w).const_add u

theorem norm_deriv (p : Fin n → Space) (q : Fin n → ℝ) (t : ℝ) (z w : Point j) :
    HasDerivAt (fun r : ℝ => system p q j t (z + r • w) (.inl none))
      (w.1 none - ∑ k, 2 * z.1 (some k) * w.1 (some k)) 0 := by
  have h := HasDerivAt.fun_sum (u := univ) fun k _ =>
    (scalar (z.1 (some k)) (w.1 (some k))).pow 2
  simpa using! (scalar (z.1 none) (w.1 none)).sub h

private def step (p : Fin n → Space) (w : Point j) (i : Fin n) : ℝ :=
  w.1 none - 2 * ∑ k, w.1 (some k) * p i k

private theorem D_deriv (p : Fin n → Space) (t : ℝ) (z w : Point j) (i : Fin n) :
    HasDerivAt (fun r : ℝ => D p j t (z + r • w) i) (step p w i) 0 := by
  have h := HasDerivAt.fun_sum (u := univ) fun k _ =>
    (scalar (z.1 (some k)) (w.1 (some k))).mul_const (p i k)
  exact (((scalar (z.1 none) (w.1 none)).add_const (‖p i‖ ^ 2)).add_const (t^2)).sub
    (h.const_mul 2)

private theorem step_column (p : Fin n → Space) (t : ℝ) (z : Point j) (b : Fin 3) (i : Fin n) :
    step p (column p t z b) i = 2 * D p j t z j * delta p z i b := by
  simp [step,column,delta,ite_mul]
  ring

theorem ratio_column (p : Fin n → Space) (q : Fin n → ℝ) (t : ℝ) (z : Point j)
    (b : Fin 3) (i : Ratio j) (eq : z.2 i ^ 2 * D p j t z i.val = D p j t z j) :
    HasDerivAt (fun r : ℝ => system p q j t (z + r • column p t z b) (.inr i)) 0 0 := by
  have h := (((scalar (z.2 i) ((column p t z b).2 i)).pow 2).mul
    (D_deriv p t z (column p t z b) i.val)).sub (D_deriv p t z (column p t z b) j)
  convert! h using 1
  simp only [Pi.pow_apply,step_column,zero_smul,add_zero,zero_mul, Nat.cast_ofNat,Nat.reduceSub,pow_one]
  rw [show (column p t z b).2 i = z.2 i * (delta p z j b - z.2 i ^ 2 * delta p z i.val b)
    by simp [column,turn,v,i.property],← eq]
  ring

theorem ratio_vertical (p : Fin n → Space) (q : Fin n → ℝ) (t : ℝ) (z w : Point j)
    (zero : w.1 = 0) (i : Ratio j) :
    HasDerivAt (fun r : ℝ => system p q j t (z + r • w) (.inr i))
      (2 * z.2 i * w.2 i * D p j t z i.val) 0 := by
  have h := (((scalar (z.2 i) (w.2 i)).pow 2).mul (D_deriv p t z w i.val)).sub
    (D_deriv p t z w j)
  convert! h using 1
  simp [step,zero]

private theorem ratio_deriv (p : Fin n → Space) (t : ℝ) (z : Point j) (b : Fin 3) (i : Fin n) :
    HasDerivAt (fun r : ℝ => v j (z + r • column p t z b) i)
      (v j z i * turn p z i b) 0 := by
  by_cases hij : i = j
  · subst i
    simp [turn,v]
    exact hasDerivAt_const _ _
  simp only [v,dif_neg hij]
  exact scalar _ _

private theorem term (p : Fin n → Space) (q : Fin n → ℝ) (t : ℝ) (z : Point j)
    (a b : Fin 3) (i : Fin n) :
    HasDerivAt (fun r : ℝ => q i * v j (z + r • column p t z b) i ^ 3 *
      ((z + r • column p t z b).1 (some a) - p i a))
      (q i * v j z i ^ 3 *
        ((if a = b then D p j t z j else 0) + 3 * turn p z i b * delta p z i a)) 0 := by
  have h := (((ratio_deriv p t z b i).pow 3).const_mul (q i)).mul
    ((scalar (z.1 (some a)) ((column p t z b).1 (some a))).sub_const (p i a))
  convert! h using 1
  simp only [Pi.pow_apply,zero_smul,add_zero,zero_mul,Nat.cast_ofNat,Nat.reduceSub,delta]
  rw [show (column p t z b).1 (some a) = (if a = b then D p j t z j else 0) from rfl]
  ring

theorem force_column (p : Fin n → Space) (q : Fin n → ℝ) (t : ℝ) (z : Point j)
    (a b : Fin 3) :
    HasDerivAt (fun r : ℝ => system p q j t (z + r • column p t z b) (.inl (some a)))
      (spatial p q t z a b) 0 := by
  have h := HasDerivAt.fun_sum (u := univ) fun i _ => term p q t z a b i
  have d := (((D_deriv p t z (column p t z b) j).sub_const (t^2)).const_mul t).mul_const
    ((EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Space) a)
  rw [step_column] at d
  exact h.sub d

end
end Max.Hypotheses.PolyMax.Sheet.Orientation
