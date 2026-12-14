import Max.Hypotheses.Electrostatics.KernelTwoLayer

/-! # Separation by three ordered harmonic layers

On the inner sphere, the radial powers are decreasing with the degree.
Summation by parts therefore gives a lower bound from the two partial
sums and the full sum, with no restrictions on the degree gaps.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

open Finset

set_option autoImplicit false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {x : κ → UnitNode V} {y : ι → UnitNode V} {w : κ → ℝ} {v : ι → ℝ}
  {r b : ℝ} {n m l D : ℕ} {g h k : V → ℝ}

/-- The full sum has a positive margin on both active supports. The
shorter partial sums need only be nonnegative on the inner support. -/
theorem TwoRadius.three_layer_obstruction (mom : TwoRadius x y w v r D)
    (hg : Band.Layer n g) (hh : Band.Layer m h) (hk : Band.Layer l k)
    (nm : n ≤ m) (ml : m ≤ l) (budget : l < D) (hb : 0 < b)
    (outer : ∀ i, 0 < w i → b ≤ g (x i).val + h (x i).val + k (x i).val)
    (inner : ∀ i, 0 < v i → 0 ≤ g (y i).val ∧ 0 ≤ g (y i).val + h (y i).val ∧
      b ≤ g (y i).val + h (y i).val + k (y i).val) : False := by
  have pos := pow_pos mom.radius.1 (l+1)
  refine no_positive_balance (x := x) (y := y) (g := g+h+k)
    (h := fun z => r^(n+1)*g z + r^(m+1)*h z + r^(l+1)*k z)
    mom.outer mom.inner mom.mass ?_ (mul_pos pos hb) ?_ ?_
  · have lo := mom.balance n ((nm.trans ml).trans_lt budget) g hg
    have mid := mom.balance m (ml.trans_lt budget) h hh
    have hi := mom.balance l budget k hk
    simp only [evaluate, Pi.add_apply, mul_add, sum_add_distrib, mul_sum,
      mul_left_comm (v _) (r^_)] at lo mid hi ⊢
    linarith only [lo, mid, hi]
  · intro i hi
    exact (mul_le_of_le_one_left hb.le (pow_le_one₀ mom.radius.1.le mom.radius.2)).trans (outer i hi)
  · intro i hi
    obtain ⟨first, second, total⟩ := inner i hi
    have a : r^(m+1) ≤ r^(n+1) := pow_le_pow_of_le_one mom.radius.1.le mom.radius.2 (by omega)
    have c : r^(l+1) ≤ r^(m+1) := pow_le_pow_of_le_one mom.radius.1.le mom.radius.2 (by omega)
    linarith only [mul_le_mul_of_nonneg_right a first, mul_le_mul_of_nonneg_right c second,
      mul_le_mul_of_nonneg_left total pos.le]

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
