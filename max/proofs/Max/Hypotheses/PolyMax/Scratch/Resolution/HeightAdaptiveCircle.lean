import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveFourier

/-! # A scalar circle identity for every Legendre order

On a transverse circle write z = −a−i(b cos θ+c sin θ), with
a²+b²+c² = 1. The derivative of z^(k+1) z' has zero circular
average. Expanding it gives the three-term recurrence of the
signed Legendre polynomials without a loss depending on k.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveCircle

open Angular Complex

set_option autoImplicit false
noncomputable section

def Z (a b c : ℝ) (ζ : ℂ) := -(a + I*(ζ.re*(b:ℂ)+ζ.im*(c:ℂ)))

def V (b c : ℝ) (ζ : ℂ) := -I*(-ζ.im*(b:ℂ)+ζ.re*(c:ℂ))

def turn (t : ℝ) := circleMap 0 1 t

theorem average {f g : ℂ → ℂ} (cont : Continuous f)
    (d : ∀ t, HasDerivAt (fun s => g (turn s)) (f (turn t)) t) : mean f = 0 := by
  have ci : Continuous (fun t => f (turn t)) := by unfold turn; fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => d t) (ci.intervalIntegrable 0 (2*Real.pi))
  have back : turn (2*Real.pi) = turn 0 := by
    simpa only [turn,zero_add] using periodic_circleMap 0 1 0
  rw [back,sub_self] at h
  rw [mean,Real.circleAverage]
  exact (congrArg ((2*Real.pi)⁻¹ • ·) h).trans (smul_zero _)

theorem real_part (t : ℝ) :
    HasDerivAt (fun s => ((turn s).re : ℂ)) (-(turn t).im) t := by
  have h := reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_circleMap 0 1 t)
  simpa [turn,Function.comp_def] using h.ofReal_comp

theorem imag_part (t : ℝ) :
    HasDerivAt (fun s => ((turn s).im : ℂ)) ((turn t).re : ℂ) t := by
  have h := imCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_circleMap 0 1 t)
  simpa [turn,Function.comp_def] using h.ofReal_comp

theorem position (a b c t : ℝ) :
    HasDerivAt (fun s => Z a b c (turn s)) (V b c (turn t)) t := by
  have h := (((real_part t).mul_const (b:ℂ)).fun_add
    ((imag_part t).mul_const (c:ℂ))).const_mul I
  exact (h.const_add (a:ℂ)).neg.congr_deriv (by unfold V; ring)

theorem velocity (a b c t : ℝ) :
    HasDerivAt (fun s => V b c (turn s)) (-(a:ℂ) - Z a b c (turn t)) t := by
  have h := (((imag_part t).neg.mul_const (b:ℂ)).fun_add
    ((real_part t).mul_const (c:ℂ))).const_mul (-I)
  simp only [V,Z]
  exact h.congr_deriv (by ring)

theorem speed {a b c : ℝ} (one : a^2+b^2+c^2 = 1) {ζ : ℂ} (unit : ‖ζ‖ = 1) :
    V b c ζ ^ 2 = -(Z a b c ζ)^2 - 2*a*Z a b c ζ - 1 := by
  have h := Complex.sq_norm ζ
  rw [unit,one_pow,normSq_apply] at h
  have p : (a:ℂ)^2 + (b:ℂ)^2 + (c:ℂ)^2 = 1 := by exact_mod_cast one
  have q : (ζ.re:ℂ)^2 + (ζ.im:ℂ)^2 = 1 := by
    exact_mod_cast (show ζ.re^2 + ζ.im^2 = 1 by linarith only [h])
  have e : V b c ζ ^ 2 + (Z a b c ζ + a)^2 =
      I^2 * (((ζ.re:ℂ)^2 + (ζ.im:ℂ)^2) * ((b:ℂ)^2 + (c:ℂ)^2)) := by
    simp only [Z,V]
    ring
  rw [I_sq,q] at e
  linear_combination e - p

def combination (a b c : ℝ) (k : ℕ) (ζ : ℂ) :=
  -((k:ℂ)+2)*Z a b c ζ^(k+2) - (2*(k:ℂ)+3)*a*Z a b c ζ^(k+1) -
    ((k:ℂ)+1)*Z a b c ζ^k

theorem recurrence {a b c : ℝ} (one : a^2+b^2+c^2 = 1) (k : ℕ) :
    mean (combination a b c k) = 0 := by
  apply average (g := fun ζ => Z a b c ζ^(k+1) * V b c ζ)
  · unfold combination Z
    fun_prop
  intro t
  apply (((position a b c t).fun_pow (k+1)).fun_mul (velocity a b c t)).congr_deriv
  simp only [combination,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  have e := speed one (ζ := turn t) (by simp [turn])
  linear_combination ((k:ℂ)+1)*Z a b c (turn t)^k * e

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightAdaptiveCircle
