import Max.Hypotheses.Electrostatics.KernelEnergy
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Smallness after bounded multiplication

For the spherical application z is the product F h. The outer functional
annihilates z and has moment density h + v through the degree of z.
The multiplier is allowed to vanish.
-/

namespace Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel

set_option autoImplicit false

open Finset MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Abstract form of the product estimate. -/
theorem product_norm_le {h v z : E} (bound : ‖z‖^2 ≤ inner ℝ h z)
    (cancel : inner ℝ (h + v) z = 0) : ‖z‖ ≤ ‖v‖ := by
  rw [inner_add_left] at cancel
  have hv := norm_add_sq_real v z
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith only [hv, cancel, bound, sq_nonneg ‖v + z‖]

/-- In integral form the only order assumption is 0 ≤ F ≤ 1.
Complete the square pointwise before integrating the cancellation. -/
theorem product_integral_le {Ω : Type*} [MeasurableSpace Ω] {σ : Measure Ω}
    {F h v : Ω → ℝ} (bound : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hz : Integrable (fun x => (F x * h x)^2) σ)
    (hv : Integrable (fun x => v x ^ 2) σ)
    (hc : Integrable (fun x => (h x + v x) * (F x * h x)) σ)
    (cancel : ∫ x, (h x + v x) * (F x * h x) ∂σ = 0) :
    √(∫ x, (F x * h x)^2 ∂σ) ≤ √(∫ x, v x ^ 2 ∂σ) := by
  apply Real.sqrt_le_sqrt
  have le := integral_mono hz (hv.add (hc.const_mul 2)) (by
    intro x
    simp only [Pi.add_apply]
    have hp := mul_nonneg (mul_nonneg (bound x).1 (sub_nonneg.mpr (bound x).2))
      (sq_nonneg (h x))
    linarith only [hp, sq_nonneg (v x + F x * h x)])
  simp only [Pi.add_apply] at le
  rw [integral_add hv (hc.const_mul 2), integral_const_mul, cancel, mul_zero, add_zero] at le
  exact le

/-- A product annihilated by the outer functional inherits the tail decay. -/
theorem product_decay {m L b : ℕ} {r α : ℝ} {μ ν : ℕ → E} {B : E →ₗ[ℝ] E}
    (layers : KernelLayers m r α μ ν B) (hr : r ≤ 1) (hL : L ≤ b) (hb : b ≤ 2*m/3)
    (orth : ∀ i ∈ Icc (L+1) b, ∀ j ∈ Icc (L+1) b, i ≠ j → inner ℝ (μ i) (μ j) = 0)
    {z : E} (bound : ‖z‖^2 ≤ inner ℝ (∑ i ∈ Icc 0 L, μ i) z)
    (cancel : inner ℝ (∑ i ∈ Icc 0 b, μ i) z = 0) :
    ‖z‖ ≤ 3 * √(r^L) := by
  have split : Icc 0 b = Icc 0 L ∪ Icc (L+1) b := by
    ext i
    simp only [mem_union, mem_Icc]
    omega
  have disj : Disjoint (Icc 0 L) (Icc (L+1) b) := by
    simp only [disjoint_left, mem_Icc]
    omega
  rw [split, sum_union disj] at cancel
  exact (product_norm_le bound cancel).trans (tail_decay layers hr hb orth)

/-- Recover the retained-row identity of `KernelLayers.rows` from
Parseval on each product and constancy of the smaller diagonal. -/
theorem retained_of_diagonal {Ω : Type*} [MeasurableSpace Ω] {σ : Measure Ω}
    {n N : ℕ} {f : Ω → ℝ} {a : ℕ → Ω → ℝ} {c : ℕ → ℕ → ℝ}
    (diagonal : ∀ x, ∑ i ∈ range n, a i x ^ 2 = (n : ℝ))
    (integrable : ∀ i ∈ range n, Integrable (fun x => (f x * a i x)^2) σ)
    (parseval : ∀ i ∈ range n, ∫ x, (f x * a i x)^2 ∂σ = ∑ j ∈ range N, c i j ^ 2) :
    (n : ℝ) * (∫ x, f x ^ 2 ∂σ) = ∑ i ∈ range n, ∑ j ∈ range N, c i j ^ 2 := by
  rw [← sum_congr rfl parseval, ← integral_finsetSum (range n) integrable,
    ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [mul_pow, ← mul_sum, diagonal, mul_comm]

end Max.Hypotheses.Electrostatics.SpherePolynomial.RepresentedKernel
