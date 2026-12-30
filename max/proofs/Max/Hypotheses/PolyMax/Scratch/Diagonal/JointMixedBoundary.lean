import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedReturn
import Max.Hypotheses.PolyMax.Conditioned.Network

/-! # Hitting a force level inside a specified initial region

On a connected set S of off-site points suppose every point at
or below a given force level belongs to the original near set.
Leaving the initial region then requires hitting the level while
still inside that region. No arc or first-exit time is needed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedBoundary

open Electrostatics Conditioned Resolution.SplitScale Set Topology Filter
open JointMixedTolerance JointMixedRegularTest JointMixedStationary

set_option autoImplicit false
noncomputable section

variable {n L : ℕ} [NeZero n] {p : Fin n → Space} {q : Fin n → ℝ}
  {x y : Space} {τ : ℝ} {S : Set Space}

omit [NeZero n] in
private theorem slope_cont (off : ∀ i, x ≠ p i) (q : Fin n → ℝ) :
    ContinuousAt (slope p q) x := by
  unfold Conditioned.slope
  fun_prop (disch := exact pow_ne_zero _ (dist_ne_zero.mpr (off _)))

theorem opened (p : Fin n → Space) (q : Fin n → ℝ) (τ : ℝ) :
    IsOpen (near p q τ) := by
  have op : IsOpen (smallField p q τ) :=
    (isOpen_smallField n _).preimage ((continuous_const (y := (p,q))).prodMk continuous_id)
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have cd : ContinuousAt (fun z => (fderiv ℝ (field p q) z).det) x :=
    ContinuousLinearMap.continuous_det.continuousAt.comp (analyticAt_field hx.1.1 q).fderiv.continuousAt
  exact inter_mem (op.mem_nhds hx.1) (cd.abs.eventually_lt
    (continuousAt_const.mul ((slope_cont hx.1.1 q).pow 3)) hx.2)

theorem closed_here (hy : y ∈ closure (cell p q L x)) (hit : y ∈ near p q (tol L)) :
    y ∈ cell p q L x := by
  have op : IsOpen (cell p q L y) := (opened p q _).connectedComponentIn
  obtain ⟨z,zy,zx⟩ := mem_closure_iff.mp hy _ op (mem_connectedComponentIn hit)
  have same : cell p q L x = cell p q L y :=
    (connectedComponentIn_eq zx).trans (connectedComponentIn_eq zy).symm
  rw [same]
  exact mem_connectedComponentIn hit

theorem hit (con : IsPreconnected S) (sx : x ∈ S) (sy : y ∈ S)
    (away : ∀ z ∈ S, ∀ i, z ≠ p i) (low : ‖field p q x‖ < τ * scale p q x)
    (small : ∀ z ∈ S, ‖field p q z‖ ≤ τ * scale p q z → z ∈ near p q (tol L))
    (apart : cell p q L y ≠ cell p q L x) :
    ∃ z ∈ S, z ∈ cell p q L x ∧ ‖field p q z‖ = τ * scale p q z := by
  let U := cell p q L x ∩ smallField p q τ
  have op : IsOpen U :=
    (show IsOpen (cell p q L x) from (opened p q _).connectedComponentIn).inter
      ((isOpen_smallField n _).preimage ((continuous_const (y := (p,q))).prodMk continuous_id))
  have ux : x ∈ U := ⟨mem_connectedComponentIn (small x sx low.le),away x sx,low⟩
  by_contra! fail
  apply apart
  suffices S ⊆ U from (connectedComponentIn_eq (this sy).1).symm
  apply con.subset_of_closure_inter_subset op ⟨x,sx,ux⟩
  rintro z ⟨hz,sz⟩
  have le : ‖field p q z‖ ≤ τ * scale p q z := by
    have cs : ContinuousAt (scale p q) z := by
      rw [show scale p q = fun w => gap p w * slope p q w from funext (scale_eq p q)]
      exact (RayLayers.gap_cont p).continuousAt.mul (slope_cont (away z sz) q)
    by_contra! lt
    have more := (continuousAt_const.mul cs).eventually_lt (analyticAt_field (away z sz) q).continuousAt.norm lt
    obtain ⟨a,ha,hu⟩ := mem_closure_iff_nhds.mp hz _ more
    exact ha.not_ge hu.2.2.le
  have inside := closed_here (closure_mono inter_subset_left hz) (small z sz le)
  exact ⟨inside,away z sz,le.lt_of_ne (fail z sz inside)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedBoundary
