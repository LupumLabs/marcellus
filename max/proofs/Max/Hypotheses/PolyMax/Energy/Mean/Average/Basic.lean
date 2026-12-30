import Max.Hypotheses.PolyMax.Energy.Mean.Mass
import Max.Hypotheses.PolyMax.Energy.Weighted

/-! # Normalized scalar means over a ball -/

namespace Max.Hypotheses.PolyMax.Energy.Mean

open Electrostatics MeasureTheory Filter Metric Topology Laplacian
open scoped Real RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q m : Fin n → ℝ} {M : ℝ}
  {x y z : Space} {R s B : ℝ} {f g : Space → ℝ}

/-- The weight used here has total integral 4π. -/
def average (f : Space → ℝ) (x : Space) (R : ℝ) : ℝ :=
  (∫ z, f z * weight x R z) / (4 * π)

theorem average_integrable (loc : LocallyIntegrable f) (x : Space) (hr : 0 < R) :
    Integrable (fun z => f z * weight x R z) :=
  loc.integrable_smul_right_of_hasCompactSupport (weight_continuous x R) (weight_compact x hr)

theorem average_integrable_of_continuous (hr : 0 < R)
    (ct : ∀ z, dist x z ≤ R → ContinuousAt f z) :
    Integrable (fun z => f z * weight x R z) := by
  have h := Ratio.integrable_test_mul (f := f) (weight_compact x hr) (weight_continuous x R)
    fun z hz => ct z (by simpa only [mem_closedBall, dist_comm] using weight_support x hr hz)
  simpa only [mul_comm] using h

theorem average_nonneg (nn : ∀ z, 0 ≤ f z) (x : Space) (hr : 0 < R) :
    0 ≤ average f x R :=
  div_nonneg (integral_nonneg fun z => mul_nonneg (nn z) (weight_nonneg x hr z)) (by positivity)

theorem average_const (c : ℝ) (x : Space) (hr : 0 < R) :
    average (fun _ => c) x R = c := by
  rw [average, integral_const_mul, weight_mass x hr, mul_div_cancel_right₀ _ (by positivity)]

theorem average_le_of_integrable (hr : 0 < R)
    (int : Integrable (fun z => f z * weight x R z))
    (bound : ∀ z, dist x z ≤ R → f z ≤ B) : average f x R ≤ B := by
  have h : average f x R ≤ average (fun _ => B) x R := by
    apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ 4*π)
    apply integral_mono int ((weight_integrable x hr).const_mul B)
    intro z
    by_cases near : dist x z ≤ R
    · exact mul_le_mul_of_nonneg_right (bound z near) (weight_nonneg x hr z)
    simp [weight_eq_zero x hr z (le_of_not_ge near)]
  rwa [average_const B x hr] at h

theorem average_le (h : Flux.Law p m M f g) (hr : 0 < R)
    (bound : ∀ z, dist x z ≤ R → f z ≤ B) : average f x R ≤ B :=
  average_le_of_integrable hr (average_integrable h.locallyIntegrable x hr) bound

theorem tendsto_average (hr : 0 < R) (ct : ∀ z, dist x z ≤ R → ContinuousAt f z) :
    Tendsto (average f x) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,near⟩ := Metric.continuousAt_iff.mp (ct x (by simpa using hr.le)) (ε/2)
    (by positivity)
  refine ⟨min R δ, lt_min hr hδ, ?_⟩
  intro r hp small
  have pos : 0 < r := hp
  rw [Real.dist_eq, sub_zero, abs_of_pos pos] at small
  obtain ⟨rr,rd⟩ := lt_min_iff.mp small
  have int := average_integrable_of_continuous (f := f) (x := x) pos
    (fun z hz => ct z (hz.trans rr.le))
  have close (z : Space) (hz : dist x z ≤ r) : |f z - f x| ≤ ε/2 := by
    have h := near (x := z) (by rw [dist_comm]; exact hz.trans_lt rd)
    simpa only [Real.dist_eq] using h.le
  have up := average_le_of_integrable (B := f x + ε/2) pos int
    (fun z hz => by linarith [(abs_le.mp (close z hz)).2])
  have lo : f x - ε/2 ≤ average f x r := by
    have h : average (fun _ => f x - ε/2) x r ≤ average f x r := by
      apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ 4*π)
      apply integral_mono ((weight_integrable x pos).const_mul _) int
      intro z
      by_cases hz : dist x z ≤ r
      · exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (close z hz)).1])
          (weight_nonneg x pos z)
      simp [weight_eq_zero x pos z (le_of_not_ge hz)]
    rwa [average_const _ x pos] at h
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end
end Max.Hypotheses.PolyMax.Energy.Mean
