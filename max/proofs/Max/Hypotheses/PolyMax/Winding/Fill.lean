import Max.Hypotheses.PolyMax.Winding.Log
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Filling a finite number of punctures

When a logarithm exists on a punctured disk, multiply it by a cutoff
vanishing near the center and exponentiate. This removes the puncture
without changing the map outside the disk.
-/

namespace Max.Hypotheses.PolyMax.Winding

open Filter Topology Metric

set_option autoImplicit false
noncomputable section

private theorem fill_one {f : ℂ → ℂ} {x : ℂ} (branch : HasLog (𝓝[≠] x) f)
    {s : Set ℂ} (closed : IsClosed s) (hx : x ∉ s) :
    ∃ g : ℂ → ℂ, g =ᶠ[cocompact ℂ] f ∧ (∀ y ∈ s, g =ᶠ[𝓝 y] f) ∧
      ∀ y, (ContinuousAt g y ∧ g y ≠ 0) ∨ (y ≠ x ∧ g =ᶠ[𝓝 y] f) := by
  obtain ⟨h, hh⟩ := branch
  obtain ⟨r, hr, good⟩ := Metric.eventually_nhds_iff.mp
    ((eventually_nhdsWithin_iff.mp hh).and (closed.isOpen_compl.eventually_mem hx))
  let b : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  let v (z : ℂ) := Complex.exp ((1 - (b z : ℂ)) * h z)
  let g (z : ℂ) := if dist z x < r then v z else f z
  have far {z : ℂ} (hz : r/2 < dist z x) : g z = f z := by
    unfold g
    split
    · next lt =>
      have ne : z ≠ x := dist_pos.mp ((by positivity : 0 < r/2).trans hz)
      simp [v, b.zero_of_le_dist hz.le, ((good lt).1 ne).2]
    · rfl
  have near {z : ℂ} (hz : r/2 < dist z x) : g =ᶠ[𝓝 z] f :=
    ((continuousAt_id.dist continuousAt_const).eventually (lt_mem_nhds hz)).mono
      (fun _ h => far h)
  refine ⟨g, ?_, ?_, ?_⟩
  · filter_upwards [(isCompact_closedBall x (r/2)).compl_mem_cocompact] with z hz
    exact far (lt_of_not_ge (mt mem_closedBall.mpr hz))
  · intro y hy
    have le : r ≤ dist y x := le_of_not_gt fun lt => (good lt).2 hy
    exact near (by linarith)
  · intro y
    by_cases lt : dist y x < r
    · left
      have same : g =ᶠ[𝓝 y] v := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr lt)] with z hz
        exact if_pos (mem_ball.mp hz)
      refine ⟨?_, same.eq_of_nhds.symm ▸ Complex.exp_ne_zero _⟩
      apply ContinuousAt.congr (f := v) _ same.symm
      by_cases ne : y = x
      · subst y
        apply (continuousAt_const (y := (1:ℂ))).congr
        filter_upwards [b.eventuallyEq_one_of_mem_ball (mem_ball_self b.rIn_pos)] with z hz
        change b z = 1 at hz
        simp [v,hz]
      · exact ((continuousAt_const.sub
          (Complex.continuous_ofReal.continuousAt.comp b.continuous.continuousAt)).mul
          ((good lt).1 ne).1).cexp
    · right
      have pos : 0 < dist y x := hr.trans_le (le_of_not_gt lt)
      exact ⟨dist_pos.mp pos, near (by linarith)⟩

/-- A map with a branch around every finite puncture has a branch
outside some compact set. -/
theorem hasLog_exterior {f : ℂ → ℂ} (s : Finset ℂ)
    (good : ∀ z ∉ s, ContinuousAt f z ∧ f z ≠ 0)
    (branch : ∀ z ∈ s, HasLog (𝓝[≠] z) f) : HasLog (cocompact ℂ) f := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have cont : Continuous f := continuous_iff_continuousAt.mpr fun z =>
      (good z (Finset.notMem_empty z)).1
    have sc : IsSimplyConnected (Set.univ : Set ℂ) := by
      letI : ContractibleSpace (Set.univ : Set ℂ) := (convex_univ : Convex ℝ (Set.univ : Set ℂ)
        ).contractibleSpace Set.univ_nonempty
      unfold IsSimplyConnected
      infer_instance
    obtain ⟨h,hc,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp sc isOpen_univ
      cont.continuousOn (by rintro ⟨z,_,hz⟩; exact (good z (Finset.notMem_empty z)).2 hz)
    exact ⟨h, Eventually.of_forall fun z =>
      ⟨(continuousOn_univ.mp hc).continuousAt, he (Set.mem_univ z)⟩⟩
  | @insert x s hx ih =>
    obtain ⟨g, exterior, atS, inner⟩ := fill_one (branch x (Finset.mem_insert_self _ _))
      s.finite_toSet.isClosed hx
    refine HasLog.congr (ih (f := g) ?_ ?_) exterior
    · intro z hz
      rcases inner z with h | ⟨ne,eq⟩
      · exact h
      obtain ⟨c,nz⟩ := good z (by simp [ne,hz])
      exact ⟨c.congr eq.symm, eq.eq_of_nhds.symm ▸ nz⟩
    · intro z hz
      exact (branch z (Finset.mem_insert_of_mem hz)).congr
        ((atS z hz).symm.filter_mono nhdsWithin_le_nhds)

end
end Max.Hypotheses.PolyMax.Winding
