import Max.Hypotheses.PolyMax.Energy.Mean.Average

/-! # Reproduction of harmonic functions by the compact averaging weight -/

namespace Max.Hypotheses.PolyMax.Energy.Mean

open Electrostatics MeasureTheory Filter Metric Topology Laplacian
open scoped Real RealInnerProductSpace

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q m : Fin n → ℝ} {M : ℝ}
  {x y z : Space} {R s B : ℝ} {f g : Space → ℝ}

private theorem support_difference (x : Space) (hs : 0 < s) (le : s ≤ R) :
    tsupport (kernel x s - kernel x R) ⊆ closedBall x R := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  rw [mem_closedBall, dist_comm]
  by_contra! out
  apply hz
  rw [Pi.sub_apply, outside x hs _ (le.trans out.le),
    outside x (hs.trans_le le) _ out.le, sub_self]

private theorem harmonic_equal (hs : 0 < s) (le : s ≤ R)
    (smoothF : ∀ z, dist x z ≤ R → ContDiffAt ℝ 2 f z)
    (zero : ∀ z, dist x z ≤ R → (Δ f) z = 0) :
    average f x s = average f x R := by
  have hr := hs.trans_le le
  have in_ball (z : Space) (hz : z ∈ tsupport (kernel x s - kernel x R)) :
      dist x z ≤ R := by
    rw [dist_comm]
    exact mem_closedBall.mp (support_difference x hs le hz)
  have green := Ratio.integral_test (φ := kernel x s - kernel x R)
    ((smooth x hs).sub (smooth x hr))
    ((isCompact_closedBall x R).of_isClosed_subset (isClosed_tsupport _)
      (support_difference x hs le))
    (fun z hz => smoothF z (in_ball z hz))
  have lhs (z : Space) : (kernel x s - kernel x R) z * (Δ f) z = 0 := by
    by_cases hz : z ∈ tsupport (kernel x s - kernel x R)
    · rw [zero z (in_ball z hz), mul_zero]
    rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have rhs (z : Space) : f z * (Δ (kernel x s - kernel x R)) z =
      f z * weight x R z - f z * weight x s z := by
    rw [((smooth x hs).contDiffAt.laplacian_sub (smooth x hr).contDiffAt),
      laplacian_kernel x hs, laplacian_kernel x hr]
    ring
  have ct (z : Space) (hz : dist x z ≤ R) := (smoothF z hz).continuousAt
  simp_rw [lhs, rhs] at green
  rw [integral_zero, integral_sub (average_integrable_of_continuous hr ct)
    (average_integrable_of_continuous hs fun z hz => ct z (hz.trans le))] at green
  rw [average, average, sub_eq_zero.mp green.symm]

/-- Harmonicity is required only on the closed averaging ball. -/
theorem average_harmonic (hr : 0 < R)
    (smoothF : ∀ z, dist x z ≤ R → ContDiffAt ℝ 2 f z)
    (zero : ∀ z, dist x z ≤ R → (Δ f) z = 0) :
    average f x R = f x := by
  have t := tendsto_average hr fun z hz => (smoothF z hz).continuousAt
  have eq : average f x =ᶠ[𝓝[>] (0:ℝ)] fun _ => average f x R := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)]
      with s hs le
    exact harmonic_equal hs (le_of_lt le) smoothF zero
  exact tendsto_nhds_unique tendsto_const_nhds (t.congr' eq)

end
end Max.Hypotheses.PolyMax.Energy.Mean
