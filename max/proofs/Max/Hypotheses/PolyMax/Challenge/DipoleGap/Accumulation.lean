import Max.Hypotheses.PolyMax.Challenge.DipoleGap.Arc

/-! # Nonisolated exceptional roots at every prescribed radius

Compactness suffices. Take roots on slightly larger circles and retain
a convergent subsequence. The limiting point is still on the testing
plane, so it cannot be a site.
-/

namespace Max.Hypotheses.PolyMax.Challenge.DipoleGap

open Electrostatics Set Filter Topology

set_option autoImplicit false
noncomputable section

variable {R t : ℝ}

theorem nonisolated (ht : 2 ≤ t) (le : t < R) (large : 128*R^3 ≤ t^4) :
    ∃ x : Space, x 0 = 0 ∧ ‖x-poles R 0‖ = t ∧ Exceptional (poles R) signs x ∧
      x ∉ isolatedLocus (poles R) signs ∧ ¬ Nondegenerate (poles R) signs x := by
  have pos : 0 < R := by linarith
  obtain ⟨s,_,gt,lim⟩ := exists_seq_strictAnti_tendsto t
  let r (k : ℕ) := min (s k) R
  have lo (k) : t < r k := lt_min (gt k) le
  have hi (k) : r k ≤ R := min_le_right _ _
  have tend : Tendsto r atTop (𝓝 t) := by
    simpa only [min_eq_left le.le] using lim.min (tendsto_const_nhds (x := R))
  choose y plane rad zero using fun k => on_arc (ht.trans (lo k).le) (hi k)
    (large.trans (pow_le_pow_left₀ (by linarith) (lo k).le 4))
  have bounded (k) : y k ∈ Metric.closedBall (poles R 0) R := by
    rw [Metric.mem_closedBall,dist_eq_norm,rad]; exact hi k
  obtain ⟨x,_,φ,inc,conv⟩ := (isCompact_closedBall _ _).tendsto_subseq bounded
  have hx : x 0 = 0 := by
    have eval : Continuous (fun v : Space => v 0) := by fun_prop
    exact tendsto_nhds_unique_of_eventuallyEq ((eval.tendsto x).comp conv) tendsto_const_nhds
      (Eventually.of_forall fun k => plane (φ k))
  have dist : ‖x-poles R 0‖ = t := tendsto_nhds_unique_of_eventuallyEq
    (conv.sub tendsto_const_nhds).norm (tend.comp inc.tendsto_atTop)
    (Eventually.of_forall fun k => rad (φ k))
  have root := exceptional pos hx (tendsto_nhds_unique_of_eventuallyEq
    ((score_continuous pos hx).tendsto.comp conv) tendsto_const_nhds
    (Eventually.of_forall fun k => zero (φ k)))
  have acc : x ∉ isolatedLocus (poles R) signs := by
    intro iso
    obtain ⟨k,hk⟩ := (conv.eventually iso.2).exists
    have same : y (φ k) = x := hk (exceptional pos (plane _) (zero _)).1
    have eq := rad (φ k)
    rw [same,dist] at eq
    exact (lo (φ k)).ne eq
  exact ⟨x,hx,dist,root,acc,fun reg => acc ⟨reg.1,reg.isolated.mono fun _ h e => h e.2⟩⟩

end
end Max.Hypotheses.PolyMax.Challenge.DipoleGap
