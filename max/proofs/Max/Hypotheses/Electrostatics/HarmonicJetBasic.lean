import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv

/-! # Two intersecting complex planes

The real polynomial and its first two derivatives. The determinant identity
uses the common real value of the two gradient amplitudes at a critical point.
-/

namespace Max.Hypotheses.Electrostatics.HarmonicJet

set_option autoImplicit false
noncomputable section

open Complex Matrix
open scoped Real

abbrev V := Fin 3 → ℝ

def α : ℂ := Complex.exp (π / 4 * I)

def plane (i j : Fin 3) : V →L[ℝ] ℂ :=
  ofRealCLM.comp (ContinuousLinearMap.proj i) +
    I • ofRealCLM.comp (ContinuousLinearMap.proj j)

theorem plane_apply (i j : Fin 3) (u : V) :
    plane i j u = u i + I * u j := rfl

def potential (p q : ℕ) (u : V) : ℝ :=
  (α * plane 0 1 u ^ p).re + (α * plane 1 2 u ^ q).re

def first (n : ℕ) (w : ℂ) : ℂ := n * α * w ^ (n - 1)

def second (n : ℕ) (w : ℂ) : ℂ :=
  n * α * ((n - 1 : ℕ) * w ^ (n - 1 - 1))

def grad (p q : ℕ) (u : V) : V :=
  let g := first p (plane 0 1 u)
  let h := first q (plane 1 2 u)
  ![g.re, h.re - g.im, -h.im]

def block (A B : ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![A.re, -A.im, 0; -A.im, -A.re + B.re, -B.im; 0, -B.im, -B.re]

def hessian (p q : ℕ) (u : V) : Matrix (Fin 3) (Fin 3) ℝ :=
  block (second p (plane 0 1 u)) (second q (plane 1 2 u))

theorem trace_hessian (p q : ℕ) (u : V) : (hessian p q u).trace = 0 := by
  simp [hessian, block, Matrix.trace_fin_three]

theorem det_block (A B : ℂ) :
    (block A B).det = normSq A * B.re - normSq B * A.re := by
  simp [block, Matrix.det_fin_three, normSq_apply]
  ring

theorem second_mul {n : ℕ} (hn : 2 ≤ n) (w : ℂ) :
    second n w * w = ((n - 1 : ℕ) : ℂ) * first n w := by
  unfold second first
  have e : w ^ (n - 1 - 1) * w = w ^ (n - 1) := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ n - 1 by omega)]
  rw [← e]
  ring

variable {p q : ℕ} {u : V} {M : ℝ}

theorem grad_eq_zero (hg : first p (plane 0 1 u) = I * M)
    (hh : first q (plane 1 2 u) = M) : grad p q u = 0 := by
  funext i
  fin_cases i <;> simp [grad, hg, hh]

private theorem re_mul_normSq (A w : ℂ) :
    A.re * normSq w = (A * w * starRingEnd ℂ w).re := by
  rw [mul_assoc, mul_conj]
  simp

/-- A denominator-free form, also valid at zero. -/
theorem det_hessian_mul (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hg : first p (plane 0 1 u) = I * M) (hh : first q (plane 1 2 u) = M) :
    (hessian p q u).det * (normSq (plane 0 1 u) * normSq (plane 1 2 u)) =
      (p - 1 : ℝ) * (q - 1 : ℝ) * (p - q : ℝ) * M ^ 3 * u 1 := by
  have hA := second_mul hp (plane 0 1 u)
  have hB := second_mul hq (plane 1 2 u)
  rw [hg, Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one] at hA
  rw [hh, Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_one] at hB
  let w := plane 0 1 u
  let z := plane 1 2 u
  let A := second p w
  let B := second q z
  rw [hessian, det_block]
  calc
    _ = normSq (A * w) * (B.re * normSq z) - normSq (B * z) * (A.re * normSq w) := by
      rw [normSq_mul, normSq_mul]
      unfold A B w z
      ring
    _ = _ := by
      rw [re_mul_normSq, re_mul_normSq]
      unfold A B w z
      rw [hA, hB]
      simp [plane_apply, normSq_apply]
      ring

theorem det_hessian_ne_zero (hp : 2 ≤ p) (hq : 2 ≤ q) (hne : p ≠ q)
    (hg : first p (plane 0 1 u) = I * M) (hh : first q (plane 1 2 u) = M)
    (hM : M ≠ 0) (hy : u 1 ≠ 0) : (hessian p q u).det ≠ 0 := by
  have hp' : (p : ℝ) - 1 ≠ 0 := by exact sub_ne_zero.mpr (by exact_mod_cast (show p ≠ 1 by omega))
  have hq' : (q : ℝ) - 1 ≠ 0 := by exact sub_ne_zero.mpr (by exact_mod_cast (show q ≠ 1 by omega))
  have hpq : (p : ℝ) - q ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  intro h
  have e := det_hessian_mul hp hq hg hh
  rw [h, zero_mul] at e
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hp' hq') hpq)
    (pow_ne_zero 3 hM)) hy) e.symm

end
end Max.Hypotheses.Electrostatics.HarmonicJet
