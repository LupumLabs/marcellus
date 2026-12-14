import Mathlib.Analysis.Calculus.ContDiff.Operations
import Max.Hypotheses.Electrostatics.HarmonicJetDeriv

/-! # Alternating homogeneous terms -/

namespace Max.Hypotheses.Electrostatics.HarmonicJet

set_option autoImplicit false
noncomputable section

open Complex Matrix

def piece (n : ℕ) (u : V) : ℝ :=
  if Even n then (α * plane 0 1 u ^ n).re else (α * plane 1 2 u ^ n).re

def term (n : ℕ) (u : V) : V :=
  if Even n then grad n 0 u else grad 0 n u

theorem first_zero (w : ℂ) : first 0 w = 0 := by simp [first]

theorem first_smul (n : ℕ) (t : ℝ) (w : ℂ) :
    first n (t • w) = t ^ (n - 1) • first n w := by
  rw [first, first, real_smul, real_smul, Complex.ofReal_pow, mul_pow]
  ring

theorem term_smul (n : ℕ) (t : ℝ) (u : V) : term n (t • u) = t ^ (n - 1) • term n u := by
  funext i
  by_cases h : Even n <;> fin_cases i <;>
    simp only [term, grad, map_smul, first_smul n, first_zero] <;> simp [h, -Complex.ofReal_pow]

theorem term_add {p q : ℕ} (hp : Even p) (hq : Odd q) (u : V) :
    term p u + term q u = grad p q u := by
  funext i
  fin_cases i <;> simp [term, hp, Nat.not_even_iff_odd.mpr hq, grad, first_zero, sub_eq_neg_add]

theorem contDiff_grad (p q : ℕ) : ContDiff ℝ 1 (grad p q) := by
  have hl : ContDiff ℝ 1 (fun u => first p (plane 0 1 u)) := by
    unfold first
    fun_prop
  have hr : ContDiff ℝ 1 (fun u => first q (plane 1 2 u)) := by
    unfold first
    fun_prop
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact reCLM.contDiff.comp hl
  · exact (reCLM.contDiff.comp hr).sub (imCLM.contDiff.comp hl)
  · exact (imCLM.contDiff.comp hr).neg

theorem contDiff_term (n : ℕ) : ContDiff ℝ 1 (term n) := by
  unfold term
  by_cases h : Even n
  · simpa only [if_pos h] using contDiff_grad n 0
  · simpa only [if_neg h] using contDiff_grad 0 n

theorem piece_even {n : ℕ} (h : Even n) : piece n = fun u => potential n 0 u - α.re := by
  funext u
  simp [piece, h, potential]

theorem piece_odd {n : ℕ} (h : ¬Even n) : piece n = fun u => potential 0 n u - α.re := by
  funext u
  simp [piece, h, potential]

theorem differentiable_piece (n : ℕ) : Differentiable ℝ (piece n) := by
  intro u
  by_cases h : Even n
  · rw [piece_even h]
    exact (hasFDerivAt_potential n 0 u).differentiableAt.sub_const _
  · rw [piece_odd h]
    exact (hasFDerivAt_potential 0 n u).differentiableAt.sub_const _

theorem fderiv_piece (n : ℕ) (u v : V) :
    fderiv ℝ (piece n) u v = term n u ⬝ᵥ v := by
  by_cases h : Even n
  · rw [piece_even h, fderiv_sub_const, fderiv_potential, term, if_pos h]
  · rw [piece_odd h, fderiv_sub_const, fderiv_potential, term, if_neg h]

end
end Max.Hypotheses.Electrostatics.HarmonicJet
