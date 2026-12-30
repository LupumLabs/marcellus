import Max.Hypotheses.PolyMax.Conditioned.Polynomial.Kernel

/-! # A polynomial test for small relative field

The sign of one real polynomial compares the norm of the vector
approximation with a multiple of the scalar one on the whole chart.
-/

namespace Max.Hypotheses.PolyMax.Conditioned

open Electrostatics Packing.Charts Parabolic

set_option autoImplicit false
noncomputable section

variable {n m : ℕ} (c : Chart Space) (P : Polynomial ℝ)
    (p : Fin n → Space) (q : Fin n → ℝ)

def vector (y : Space) := ∑ i, (q i * kernel c P (p i) y) • (y - p i)

def size (y : Space) := dist y c.center * ∑ i, |q i| * kernel c P (p i) y

private theorem degree_size (deg : P.natDegree ≤ m) :
    Degree (8*m+10) (fun z => multiplier c m (point c.center z) * size c P p q (point c.center z)) := by
  let f (i : Fin n) (z : Parameter) :=
    |q i| * (multiplier c m (point c.center z) * kernel c P (p i) (point c.center z))
  have h := Degree.sum (g := f) Finset.univ fun i _ => (degree_kernel c P deg (p i)).scale |q i|
  refine (((Degree.radial c.center).mul h).mono (by omega)).congr fun z => ?_
  simp only [size, f, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A common multiplier clears all three coordinate approximations. -/
theorem degree_vector (deg : P.natDegree ≤ m) (j : Fin 3) :
    Degree (8*m+10) (fun z => multiplier c m (point c.center z) *
      vector c P p q (point c.center z) j) := by
  let f (i : Fin n) (z : Parameter) :=
    q i * (multiplier c m (point c.center z) * kernel c P (p i) (point c.center z)) *
      (point c.center z j - p i j)
  have h := Degree.sum (g := f) Finset.univ fun i _ =>
    ((degree_kernel c P deg (p i)).scale (q i)).mul
      ((Degree.point_coord c.center j).sub ((Degree.const (p i j)).mono (by decide)))
  refine (h.mono (by omega)).congr fun z => ?_
  simp only [vector, f, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The same polynomial serves every scale covered by the chart. -/
theorem test (deg : P.natDegree ≤ m) (τ : ℝ) :
    ∃ Q : MvPolynomial (Fin 3) ℝ, Q.totalDegree ≤ 2*(8*m+10) ∧
      ∀ z, let y := point c.center z
        0 < dist y c.center → 0 < τ * size c P p q y →
        (0 < MvPolynomial.eval z Q ↔ ‖vector c P p q y‖ < τ * size c P p q y) := by
  have h := ((degree_size c P p q deg).scale τ).pow 2
  have g := Degree.sum (g := fun j z => (multiplier c m (point c.center z) *
    vector c P p q (point c.center z) j)^2) Finset.univ fun j _ =>
      (degree_vector c P p q deg j).pow 2
  obtain ⟨Q,degree,ev⟩ := h.sub g
  refine ⟨Q,degree,?_⟩
  intro z y ht hs
  have pos : 0 < multiplier c m y := pow_pos ht _
  have eq : MvPolynomial.eval z Q = multiplier c m y ^ 2 *
      ((τ * size c P p q y)^2 - ‖vector c P p q y‖^2) := by
    rw [ev,EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum, y]
    ring
  rw [eq, mul_pos_iff_of_pos_left (pow_pos pos _), sub_pos]
  exact sq_lt_sq₀ (norm_nonneg _) hs.le

end
end Max.Hypotheses.PolyMax.Conditioned
