import Max.Hypotheses.Electrostatics.KernelJetsTail
import Max.Hypotheses.Electrostatics.KernelLegendrePoissonRecurrence

/-! # Equatorial values for the two angular modes

Lowering twice relates consecutive even degrees. Two derivatives of
the Legendre equation identify the normalized fourth mode at zero.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Tail

set_option autoImplicit false
noncomputable section

open Polynomial Latitude.Circle.Legendre

variable {n : ℕ} {p : ℝ[X]}

private def descend (m : ℕ) (p : ℝ[X]) := flux p + (m:ℝ[X])*X*p

private theorem descend_one (m : ℕ) (p : ℝ[X]) :
    (descend m p).eval 1 = m * p.eval 1 := by
  simp [descend, flux]

private theorem descend_deriv (hp : Eigen n p) :
    derivative (descend n p) = (n:ℝ[X])*(X*derivative p - (n:ℝ[X])*p) := by
  unfold Eigen at hp
  rw [descend, map_add, hp, derivative_mul, derivative_mul, derivative_X, derivative_natCast]
  ring

private theorem descend_eigen (hp : Eigen (n+1) p) : Eigen n (descend (n+1) p) := by
  have eq : flux (descend (n+1) p) =
      ((n:ℝ[X])+1)*(X*descend (n+1) p - ((n:ℝ[X])+1)*p) := by
    rw [flux, descend_deriv hp]
    unfold descend flux
    push_cast
    ring
  unfold Eigen
  rw [eq, derivative_mul, map_add, derivative_natCast, derivative_one, map_sub,
    derivative_mul, derivative_X, descend_deriv hp, derivative_mul, map_add,
    derivative_natCast, derivative_one]
  unfold descend flux
  push_cast
  ring

private theorem descend_twice (hp : Eigen n p) (m : ℕ) :
    (descend m (descend n p)).eval 0 = -(n:ℝ)^2 * p.eval 0 := by
  rw [descend, flux, descend_deriv hp]
  simp
  ring

private theorem degree_zero (hp : Eigen 0 p) : p.eval 0 = p.eval 1 := by
  unfold Eigen at hp
  have d : derivative (flux p) = 0 := by simpa using hp
  have f := eq_C_of_derivative_eq_zero d
  have h := congrArg (eval 1) f
  rw [eval_C] at h
  have hz : (1-X^2)*derivative p = 0 := by rw [← flux, f, ← h]; simp [flux]
  have nonzero : (1-X^2 : ℝ[X]) ≠ 0 := fun eq => by
    have e := congrArg (eval 0) eq
    norm_num at e
  rw [eq_C_of_derivative_eq_zero ((mul_eq_zero.mp hz).resolve_left nonzero)]
  simp

theorem even_value (k : ℕ) (hp : Eigen (2*k) p) :
    p.eval 0 = (-1:ℝ)^k * amplitude k * p.eval 1 := by
  induction k generalizing p with
  | zero => simpa [amplitude] using degree_zero hp
  | succ k ih =>
    rw [show 2*(k+1) = (2*k+1)+1 by omega] at hp
    have prev := ih (descend_eigen (descend_eigen hp))
    rw [descend_twice hp, descend_one, descend_one] at prev
    push_cast at prev
    rw [pow_succ]
    apply mul_left_cancel₀ (show ((2:ℝ)*k+2)^2 ≠ 0 by positivity)
    linear_combination -prev + ((2:ℝ)*k+2)*(-1:ℝ)^k*p.eval 1 * amplitude_step k

/-- Ferrers order four divided by λ(λ-6), with λ = n(n+1). -/
def fourth (n : ℕ) (p : ℝ[X]) (x : ℝ) : ℝ :=
  (1-x^2)^2 * (derivative (derivative (derivative (derivative p)))).eval x /
    ((n:ℝ)*(n+1)*((n:ℝ)*(n+1)-6))

theorem fourth_zero (hn : 3 ≤ n) (hp : Eigen n p) : fourth n p 0 = p.eval 0 := by
  unfold Eigen flux at hp
  have h₂ := congrArg (eval 0) hp
  have h₄ := congrArg (fun q : ℝ[X] => (derivative (derivative q)).eval 0) hp
  norm_num [derivative_mul, derivative_pow] at h₂ h₄
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n:ℝ)*(n+1)*((n:ℝ)*(n+1)-6) :=
    mul_pos (by nlinarith) (by nlinarith)
  rw [fourth, div_eq_iff hpos.ne']
  linear_combination h₄ + (6-(n:ℝ)*(n+1))*h₂

theorem legendre_data (hn : 3 ≤ n) (hp : Eigen n p) (norm : p.eval 1 = 1)
    (plus : Cap n (fun x => p.eval x) (fourth n p) 1 10)
    (minus : Cap n (fun x => p.eval x) (fourth n p) (-1) (85/4)) :
    CircleData n (fun x => p.eval x) (fourth n p) := by
  refine ⟨?_, fourth_zero hn hp, plus, minus⟩
  intro he
  have h : Eigen (2*(n/2)) p := by rw [Nat.two_mul_div_two_of_even he]; exact hp
  simpa only [norm, mul_one, sign] using even_value (n/2) h

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Tail
