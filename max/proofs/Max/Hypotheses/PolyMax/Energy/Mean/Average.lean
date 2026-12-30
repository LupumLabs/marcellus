import Max.Hypotheses.PolyMax.Energy.Mean.Average.Comparison
import Max.Hypotheses.PolyMax.Energy.Mean.Kernel

/-! # Local averages of a function with a flux law

If the ball misses the poles, the smoothed Newton kernel equals the
original one at every pole. Subtraction leaves only the nonnegative
density, with a kernel difference supported in the open ball.
-/

namespace Max.Hypotheses.PolyMax.Energy.Mean

open Electrostatics MeasureTheory Filter Metric Topology Laplacian
open scoped Real RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q m : Fin n → ℝ} {M : ℝ}
  {x y z : Space} {R s B : ℝ} {f g : Space → ℝ}

private theorem integrable_kernel (h : Flux.Law p m M f g) (x : Space) (hr : 0 < R) :
    Integrable (fun z => g z * kernel x R z) :=
  h.integrable.mul_bdd (smooth x hr).continuous.aestronglyMeasurable
    (Eventually.of_forall fun z => (Real.norm_of_nonneg (nonneg x hr z)).trans_le (le_const x hr z))

private theorem kernel_balance (h : Flux.Law p m M f g) (hr : 0 < R)
    (far : ∀ i, R < dist x (p i)) :
    (∫ z, g z * kernel x R z) = 4 * π * ((∑ i, m i / dist x (p i)) - average f x R) := by
  have int : Integrable (fun z => f z * (Δ (kernel x R)) z) := by
    simp only [laplacian_kernel x hr, mul_neg]
    exact (average_integrable h.locallyIntegrable x hr).neg
  have eq := h.weighted (kernel_weight p x hr) int
  have pole (i) : m i * kernel x R (p i) = m i / dist x (p i) := by
    rw [outside x hr _ (far i).le, mul_one_div]
  simp only [laplacian_kernel x hr, mul_neg, integral_neg, pole, mul_zero, sub_zero] at eq
  rw [eq, average]
  field_simp
  ring

/-- The nonnegative density makes every mean dominate its center value. -/
theorem submean (h : Flux.Law p m M f g) (hr : 0 < R)
    (far : ∀ i, R < dist x (p i)) : f x ≤ average f x R := by
  obtain ⟨int, eq⟩ := h.representation (x := x) fun i => dist_pos.mp (hr.trans (far i))
  have cmp : (∫ z, g z * kernel x R z) ≤ ∫ z, g z / dist x z := by
    refine integral_mono_ae (integrable_kernel h x hr) int ?_
    filter_upwards [volume.ae_ne x] with z hz
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (le_inv x hr z hz.symm) (h.nonneg z)
  rw [kernel_balance h hr far, eq] at cmp
  linarith only [(mul_le_mul_iff_right₀ (by positivity : 0 < 4*π)).mp cmp]

private theorem average_difference (h : Flux.Law p m M f g) (hs : 0 < s)
    (le : s ≤ R) (far : ∀ i, R < dist x (p i)) :
    average f x R - average f x s =
      (∫ z, (g z * kernel x s z - g z * kernel x R z)) / (4 * π) := by
  have hr := hs.trans_le le
  rw [integral_sub (integrable_kernel h x hs) (integrable_kernel h x hr),
    kernel_balance h hs (fun i => le.trans_lt (far i)), kernel_balance h hr far]
  field_simp
  ring

theorem average_mono (h : Flux.Law p m M f g) (hs : 0 < s) (le : s ≤ R)
    (far : ∀ i, R < dist x (p i)) : average f x s ≤ average f x R := by
  rw [← sub_nonneg, average_difference h hs le far]
  exact div_nonneg (integral_nonneg fun z =>
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left (antitone x hs le z) (h.nonneg z))) (by positivity)

/-- Only the flux inside the open outer ball is needed. -/
theorem mean_gap (h : Flux.Law p m M f g) (hs : 0 < s) (le : s ≤ R)
    (far : ∀ i, R < dist x (p i)) :
    average f x R - average f x s ≤
      (15 / (8*s)) * ((∫ z in ball x R, g z) / (4*π)) := by
  rw [average_difference h hs le far, ← mul_div_assoc, ← integral_indicator measurableSet_ball,
    ← integral_const_mul]
  refine div_le_div_of_nonneg_right (integral_mono
    ((integrable_kernel h x hs).sub (integrable_kernel h x (hs.trans_le le)))
    ((h.integrable.indicator measurableSet_ball).const_mul _) ?_) (by positivity)
  intro z
  dsimp only
  by_cases hz : z ∈ ball x R
  · rw [Set.indicator_of_mem hz]
    exact (sub_le_self _ (mul_nonneg (h.nonneg z) (nonneg x (hs.trans_le le) z))).trans
      ((mul_le_mul_of_nonneg_left (le_const x hs z) (h.nonneg z)).trans_eq (mul_comm _ _))
  have out : R ≤ dist x z := by simpa only [mem_ball, dist_comm, not_lt] using hz
  rw [Set.indicator_of_notMem hz, outside x hs z (le.trans out),
    outside x (hs.trans_le le) z out, sub_self, mul_zero]

/-- A common average controls every point of the concentric half ball. -/
theorem interior (h : Flux.Law p m M f g) (nn : ∀ z, 0 ≤ f z) (hr : 0 < R)
    (far : ∀ i, R < dist x (p i)) (hy : dist x y ≤ R/2) :
    f y ≤ 256 * average f x R :=
  (submean h (by positivity : 0 < R/4) (x := y)
    (fun i => by linarith [dist_triangle x y (p i), far i])).trans
      (average_quarter h.locallyIntegrable nn hr hy)

end
end Max.Hypotheses.PolyMax.Energy.Mean
