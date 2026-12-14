import Max.Hypotheses.Electrostatics.KernelMomentRule

/-! # Separation by two harmonic layers

The smaller degree controls the sign near the center. Interpolating
between that layer and the sum covers every intermediate radius.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

open Finset

set_option autoImplicit false

variable {V : Type*} [NormedAddCommGroup V]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {x : κ → UnitNode V} {y : ι → UnitNode V} {w : κ → ℝ} {v : ι → ℝ}
  {r b : ℝ} {n m D : ℕ} {g h : V → ℝ}

/-- No rule can balance tests separated from zero on both active supports. -/
theorem no_positive_balance (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (mass : (∑ i, w i) + (∑ i, v i) = 1)
    (balance : evaluate x w g + evaluate y v h = 0) (hb : 0 < b)
    (outer : ∀ i, 0 < w i → b ≤ g (x i).val)
    (inner : ∀ i, 0 < v i → b ≤ h (y i).val) : False := by
  have lower {a t : ℝ} (ha : 0 ≤ a) (h : 0 < a → b ≤ t) : a*b ≤ a*t := by
    rcases ha.eq_or_lt with eq | pos
    · simp [← eq]
    · exact mul_le_mul_of_nonneg_left (h pos) ha
  apply hb.not_ge
  calc
    b = (∑ i, w i)*b + (∑ i, v i)*b := by rw [← add_mul, mass, one_mul]
    _ ≤ evaluate x w g + evaluate y v h := by
      rw [sum_mul, sum_mul]
      exact add_le_add (sum_le_sum fun i _ => lower (hw i) (outer i))
        (sum_le_sum fun i _ => lower (hv i) (inner i))
    _ = 0 := balance

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The leading layer only needs to be nonnegative on inner directions.
The uniform margin there can shrink to b times the higher radial power. -/
theorem TwoRadius.two_layer_obstruction (mom : TwoRadius x y w v r D)
    (hg : Band.Layer n g) (hh : Band.Layer m h) (order : n ≤ m) (budget : m < D)
    (hb : 0 < b) (outer : ∀ i, 0 < w i → b ≤ g (x i).val + h (x i).val)
    (inner : ∀ i, 0 < v i → 0 ≤ g (y i).val ∧ b ≤ g (y i).val + h (y i).val) : False := by
  have scale : r^(m+1) ≤ r^(n+1) :=
    pow_le_pow_of_le_one mom.radius.1.le mom.radius.2 (by omega)
  have pos := pow_pos mom.radius.1 (m+1)
  refine no_positive_balance (x := x) (y := y) (g := g+h)
    (h := fun z => r^(n+1)*g z + r^(m+1)*h z)
    mom.outer mom.inner mom.mass ?_ (mul_pos pos hb) ?_ ?_
  · have lo := mom.balance n (order.trans_lt budget) g hg
    have hi := mom.balance m budget h hh
    simp only [evaluate, Pi.add_apply, mul_add, sum_add_distrib, mul_sum,
      mul_left_comm (v _) (r^_)] at lo hi ⊢
    linarith
  · intro i hi
    exact (mul_le_of_le_one_left hb.le (pow_le_one₀ mom.radius.1.le mom.radius.2)).trans (outer i hi)
  · intro i hi
    obtain ⟨nonneg, sum⟩ := inner i hi
    have lower := mul_le_mul_of_nonneg_right scale nonneg
    exact (mul_le_mul_of_nonneg_left sum pos.le).trans (by rw [mul_add]; gcongr)

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
