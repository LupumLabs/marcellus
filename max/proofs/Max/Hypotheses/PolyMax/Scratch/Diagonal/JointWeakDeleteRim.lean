import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteTurn

/-! # One isolating ball on both sides of the singular time

Shrink the ball inside the fold chart and away from every source.
Its frontier is free of equilibria at the central time. Compactness
gives a strict field barrier between any two sufficiently close
times, simultaneously. Only the two end slices of that smaller
homotopy need to be regular in the ball.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteRim

open Electrostatics Challenge SignSpread Set Filter Metric Topology
open JointWeakDeleteRoute JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeleteSpine
open JointWeakDeleteGeneric JointWeakDeleteArrival JointWeakDeleteDirection
open JointWeakDeleteRegion JointWeakDeleteBarrier

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q Q : Fin n → ℝ} {i j : Fin n} {y : Space}
  {t : unitInterval} {U V : Set Space}

theorem uniform (op : IsOpen U) (cp : IsCompact (closure U)) (off : Away p U)
    (wall : ∀ z ∈ frontier U, field p (w q Q t) z ≠ 0) :
    ∃ T ∈ 𝓝 t, ∀ s ∈ T, ∀ l ∈ T, Barrier p (w q Q s) p (w q Q l) U := by
  have compact := cp.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have pay : ∀ᶠ a : unitInterval × unitInterval in 𝓝 (t,t),
      Strict p (w q Q a.1) p (w q Q a.2) U := by
    apply StableCompact.uniform (test := fun a : (unitInterval × unitInterval) × Space =>
      ‖field p (w q Q a.1.2) a.2 - field p (w q Q a.1.1) a.2‖ <
        ‖field p (w q Q a.1.1) a.2‖ + ‖field p (w q Q a.1.2) a.2‖) compact
    intro x hx
    let A := (unitInterval × unitInterval) × Space
    have live := off x (frontier_subset_closure hx)
    have c (f : A → unitInterval) (fc : Continuous f) :
        ContinuousAt (fun a : A => field p (w q Q (f a)) a.2) ((t,t),x) := by
      have joint : Continuous (fun a : A => (w q Q (f a),a.2)) :=
        ((JointWeakDeleteRoute.cont q Q).comp fc).prodMk continuous_snd
      exact (Transport.smooth (w q Q (f ((t,t),x))) live).continuousAt.comp
        (f := fun a => (w q Q (f a),a.2)) (joint.continuousAt (x := ((t,t),x)))
    have a := c (fun z => z.1.1) continuous_fst.fst
    have b := c (fun z => z.1.2) continuous_fst.snd
    have pos := norm_pos_iff.mpr (wall x hx)
    exact (b.sub a).norm.eventually_lt (a.norm.add b.norm)
      (by simp only [sub_self,norm_zero]; exact add_pos pos pos)
  obtain ⟨A,ha,B,hb,box⟩ := mem_nhds_prod_iff.mp pay
  exact ⟨A ∩ B,inter_mem ha hb,fun s hs l hl =>
    ⟨op,cp,off,off,box (a := (s,l)) ⟨hs.1,hl.2⟩⟩⟩

theorem window (r : Ready p q) (d : Directed q i j) (e : Event p q i j t y)
    (hv : V ∈ 𝓝 y) :
    ∃ U ∈ 𝓝 y, U ⊆ V ∧ ∃ T ∈ 𝓝 t, ∀ s ∈ T, ∀ l ∈ T,
      Barrier p (w q (merge q i j) s) p (w q (merge q i j) l) U := by
  obtain ⟨v,hv'⟩ := critical e
  have sm : ContDiff ℝ 1 (path p q i j) :=
    contDiff_const.add (JointWeakDeleteDirection.smooth i j)
  obtain ⟨W,hw,only,_⟩ := (r.smooth i j d t ⟨t.2.1,e.1.2⟩).fiber sm hv'
  rw [JointWeakDeleteDirection.segment] at only
  have away : ∀ᶠ x in 𝓝 y, ∀ k, x ≠ p k :=
    eventually_all.mpr fun k => eventually_ne_nhds (e.2.1.1 k)
  obtain ⟨a,pos,small⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hv (inter_mem hw away))
  have off : Away p (ball y a) :=
    fun _ hz => (small (closure_ball_subset_closedBall hz)).2.2
  refine ⟨ball y a,ball_mem_nhds y pos,
    fun _ h => (small (ball_subset_closedBall h)).1,?_⟩
  apply uniform isOpen_ball ((isCompact_closedBall ..).of_isClosed_subset
    isClosed_closure closure_ball_subset_closedBall) off
  intro z edge zero
  have hz := frontier_subset_closure edge
  have eq := only z (small (closure_ball_subset_closedBall hz)).2.1 ⟨off z hz,zero⟩
  apply edge.2
  rw [isOpen_ball.interior_eq,eq]
  exact mem_ball_self pos

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointWeakDeleteRim
