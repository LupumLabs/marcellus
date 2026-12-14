import Navier.Analysis.ShearJetScalarDefs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Interpretation of the scalar jet replay

The seed records the coefficient of the fixed terminal time in the exponent.
An independent terminal power handles resonances involving T - t. At the
terminal point both rates and both powers combine.
-/

namespace Navier.Shear.Nonlinear.Fourier.Jet

set_option autoImplicit false
noncomputable section

def Mon.eval (m : Mon) (T t : ℝ) : ℝ :=
  (m.num : ℝ) / m.den * Real.exp (-(m.seed : ℝ) * T - m.rate * t) * t ^ m.degree * T ^ m.terminalDegree

def eval (p : Poly) (T t : ℝ) : ℝ := (p.map fun m => m.eval T t).sum

@[simp] theorem eval_nil (T t : ℝ) : eval [] T t = 0 := by simp [eval]

theorem eval_cons (m : Mon) (p : Poly) (T t : ℝ) :
    eval (m :: p) T t = m.eval T t + eval p T t := by simp [eval]

theorem eval_append (p q : Poly) (T t : ℝ) :
    eval (p ++ q) T t = eval p T t + eval q T t := by simp [eval]

theorem eval_scale (n : ℤ) (p : Poly) (T t : ℝ) :
    eval (scale n p) T t = (n : ℝ) * eval p T t := by
  induction p with
  | nil => simp [scale]
  | cons m p ih =>
    rw [scale, List.map_cons, eval_cons, ← scale, ih, eval_cons]
    simp only [Mon.eval, Int.cast_mul]
    ring

private theorem eval_mul_left (a : Mon) (q : Poly) (T t : ℝ) :
    eval (q.map a.mul) T t = a.eval T t * eval q T t := by
  induction q with
  | nil => simp
  | cons b q ih =>
    rw [List.map_cons, eval_cons, ih, eval_cons, mul_add]
    congr 1
    simp only [Mon.eval, Mon.mul, Int.cast_mul, Nat.cast_mul, Int.cast_add, pow_add]
    rw [show -((a.seed : ℝ) + b.seed) * T - (a.rate + (b.rate : ℝ)) * t =
      (-(a.seed : ℝ) * T - a.rate * t) + (-(b.seed : ℝ) * T - b.rate * t) by ring,
      Real.exp_add, div_mul_eq_div_div]
    ring

theorem eval_mul (p q : Poly) (T t : ℝ) :
    eval (mul p q) T t = eval p T t * eval q T t := by
  induction p with
  | nil => simp [mul]
  | cons m p ih =>
    rw [mul, List.flatMap_cons, eval_append, ← mul, ih, eval_mul_left, eval_cons, add_mul]

private theorem eval_mon_diff (m : Mon) (T t : ℝ) :
    HasDerivAt (m.eval T) (eval m.diff T t) t := by
  have h := ((hasDerivAt_id' t).const_mul (m.rate : ℝ)).const_sub (-(m.seed : ℝ) * T)
  have he := h.exp.const_mul ((m.num : ℝ) / m.den)
  have hp := (he.fun_mul (hasDerivAt_pow m.degree t)).mul_const (T ^ m.terminalDegree)
  refine hp.congr_deriv ?_
  by_cases hd : m.degree = 0 <;> simp [Mon.diff, hd, eval_cons, Mon.eval] <;> ring

theorem eval_diff (p : Poly) (T t : ℝ) :
    HasDerivAt (eval p T) (eval (diff p) T t) t := by
  induction p with
  | nil => exact hasDerivAt_const t (0 : ℝ)
  | cons m p ih =>
    rw [diff, List.flatMap_cons, eval_append, ← diff]
    simpa only [show eval (m :: p) T = fun s => m.eval T s + eval p T s from
      funext (eval_cons m p T)] using (eval_mon_diff m T t).fun_add ih

theorem eval_start (p : Poly) (T t : ℝ) : eval (start p) T t = eval p T 0 := by
  induction p with
  | nil => simp [start]
  | cons m p ih =>
    by_cases hd : m.degree = 0 <;>
      simpa [start, hd, eval_cons, Mon.eval, zero_pow] using ih

theorem eval_finish (p : Poly) (T : ℝ) : eval (finish p) T T = eval p T T := by
  induction p with
  | nil => simp [finish]
  | cons m p ih =>
    rw [finish, List.map_cons, eval_cons, ← finish, ih, eval_cons]
    simp only [Mon.eval, Int.cast_add, Int.cast_zero, pow_add, pow_zero]
    ring_nf

private theorem eval_collect (m : Mon) (hm : m.den ≠ 0) (p : Poly) (T t : ℝ) :
    eval (collect m p) T t = m.eval T t + eval p T t := by
  induction p with
  | nil => rw [collect, eval_cons]
  | cons a p ih =>
    rw [collect, eval_cons a]
    split
    next h =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      by_cases ha : a.den = 0
      · simp [ha, eval_cons, Mon.eval]
      · rw [if_neg (by simpa using ha), eval_cons, ← add_assoc]
        congr 1
        simp only [Mon.merge, Mon.eval, Int.cast_add, Int.cast_mul, Int.cast_natCast,
          Nat.cast_mul, h.1.1.1, h.1.1.2, h.1.2, h.2]
        field_simp
    next =>
      rw [eval_cons, ih, add_left_comm]

theorem eval_normalize (p : Poly) (T t : ℝ) : eval (normalize p) T t = eval p T t := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    rw [normalize, List.foldr_cons, ← normalize, eval_cons]
    split
    next h =>
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h | h <;> simp [ih, Mon.eval, h]
    next h =>
      rw [eval_collect m (by intro hd; simp [hd] at h), ih]

theorem eval_zero {p : Poly} (h : zero p = true) (T t : ℝ) : eval p T t = 0 := by
  rw [← eval_normalize]
  unfold zero at h
  generalize normalize p = q at *
  induction q with
  | nil => exact eval_nil T t
  | cons m q ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [eval_cons, ih h.2, Mon.eval, h.1]

end
end Navier.Shear.Nonlinear.Fourier.Jet

/-- info: 'Navier.Shear.Nonlinear.Fourier.Jet.eval_diff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.Jet.eval_diff

/-- info: 'Navier.Shear.Nonlinear.Fourier.Jet.eval_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Navier.Shear.Nonlinear.Fourier.Jet.eval_zero
