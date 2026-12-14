import Max.Hypotheses.Electrostatics.KernelJetsCertificate
import Max.Hypotheses.Electrostatics.KernelJetsCertificatePolynomial
import Max.Hypotheses.Electrostatics.KernelJetsSymmetryBasic

/-! # Interpreting the integer Legendre recurrence

Multiplication by `A + B + C` exchanges the even and odd square-free bases
after reducing the squares of the radicals to integers. Subtracting the
two coefficient vectors at stage `n` gives the Legendre value scaled by
`n! * 5120^n`. In even degree the sign sum extracts its constant term.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Certificate

set_option autoImplicit false
noncomputable section

open Cubic.Orbit

/-- Evaluate the square-free monomials of parity `k` at the three radicals. -/
private def value (A B C : ℝ) (k : ℕ) (v : Vec) : ℝ :=
  if k % 2 = 1 then v.x*A + v.y*B + v.z*C + v.t*A*B*C
  else v.x + v.y*A*B + v.z*A*C + v.t*B*C

private theorem value_step (a b c k : ℕ) (A B C : ℝ)
    (ha : A^2 = a) (hb : B^2 = b) (hc : C^2 = c) (old cur : Vec) :
    value A B C (k+2) (step a b c (k+1) old cur) =
      (2*k+3) * (A+B+C) * value A B C (k+1) cur +
      ((k:ℝ)+1)^2 * 5120^2 * value A B C k old := by
  have h₁ : (k+1) % 2 = 1 ↔ k % 2 ≠ 1 := by omega
  have h₂ : (k+2) % 2 = k % 2 := by omega
  by_cases h : k % 2 = 1 <;>
    simp [step, Nat.add_eq, Nat.mul_eq, value, h₁, h₂, h] <;>
    rw [← ha, ← hb, ← hc] <;>
    ring

private def scaled (k : ℕ) (u : ℝ) : ℝ :=
  k.factorial * 5120^k * (poly k).eval u

private theorem scaled_step (k : ℕ) (u : ℝ) :
    scaled (k+2) u = (2*k+3) * (5120*u) * scaled (k+1) u -
      ((k:ℝ)+1)^2 * 5120^2 * scaled k u := by
  simp only [scaled, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  linear_combination ((k:ℝ)+1) * k.factorial * 5120^k * 5120^2 * poly_step k u

private theorem value_stages (a b c : ℕ) (A B C u : ℝ)
    (ha : A^2 = a) (hb : B^2 = b) (hc : C^2 = c) (hu : A+B+C = 5120*u) (n : ℕ) :
    value A B C n (stages a b c n).pos - value A B C n (stages a b c n).neg =
      scaled n u := by
  induction n using Nat.twoStepInduction with
  | zero => simp [stages, value, scaled, poly_zero]
  | one =>
    norm_num [stages, advance, step, Nat.add_eq, Nat.mul_eq, value, scaled, poly_first]
    exact hu
  | more k ih ih₁ =>
    change value A B C (k+2)
        (step a b c (k+1) (stages a b c k).neg (stages a b c (k+1)).pos) -
      value A B C (k+2) (step a b c (k+1) (stages a b c k).pos (stages a b c (k+1)).neg) = _
    rw [value_step a b c k A B C ha hb hc, value_step a b c k A B C ha hb hc,
      scaled_step, ← ih, ← ih₁, hu]
    ring

private theorem radical_sq (a : ℕ) (x : ℝ) (hx : x^2 = (a:ℝ)/5120^2) (s : Bool) :
    (5120 * (Cubic.Orbit.sign s * x))^2 = a := by
  rw [mul_pow, mul_pow, Cubic.Orbit.sign_sq, hx]
  ring

/-- In even degree only the constant coefficient survives summing over signs. -/
theorem signed_spec {n : ℕ} (hn : Even n) (a b c : ℕ) (x y z : ℝ)
    (hx : x^2 = (a:ℝ)/5120^2) (hy : y^2 = (b:ℝ)/5120^2) (hz : z^2 = (c:ℝ)/5120^2) :
    (n.factorial : ℝ) * 5120^n * signedSum (fun u => (poly n).eval u) x y z =
      8 * (signed n a b c : ℝ) := by
  let f (s : Signs) :=
    value (5120 * (Cubic.Orbit.sign s.1 * x)) (5120 * (Cubic.Orbit.sign s.2.1 * y))
      (5120 * (Cubic.Orbit.sign s.2.2 * z)) n
  rw [signedSum, Finset.mul_sum]
  trans ∑ s : Signs, (f s (stages a b c n).pos - f s (stages a b c n).neg)
  · apply Finset.sum_congr rfl
    intro s _
    exact (value_stages a b c _ _ _ _ (radical_sq a x hx s.1)
      (radical_sq b y hy s.2.1) (radical_sq c z hz s.2.2) (by ring) n).symm
  · simp [f, value, Nat.even_iff.mp hn, Signs, Fintype.sum_prod_type, Cubic.Orbit.sign, signed]
    ring

end
end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel.Meridian.Certificate
