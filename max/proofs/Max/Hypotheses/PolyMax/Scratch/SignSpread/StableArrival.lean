import Max.Hypotheses.PolyMax.Scratch.SignSpread.StableRegular
import Max.Hypotheses.PolyMax.Scratch.SignSpread.StableBarrier
import Max.Hypotheses.PolyMax.Scratch.SignSpread.ArcContact

/-! # Persistence of an incoming lift at an ordinary interior fold

The time and position may move. Every sufficiently small change of
all parameters and of the regular start still has a first singular
arrival in any specified neighborhood. The proof uses the empty
side of the real trace calculation, including its quantifier over
small radii. Existence applies even to arrays with coinciding sites.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.StableArrival

open Electrostatics Challenge Folds Prepared Filter Topology Set Metric EndMap StableChart

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)
open StableStop StableBarrier Transport

variable {n : ℕ} {A : P n} {i : Fin n} {t : unitInterval} {x z v : Space}
  {V : Set Node}

theorem walls (crit : Critical (line A.1 A.2 i (time A.2 i t)) z v)
    (fold : Fold (line A.1 A.2 i) (time A.2 i t) z v) :
    ∀ᶠ R in 𝓝[>] (0:ℝ), (∀ y ∈ closedBall z R, ∀ j, y ≠ A.1 j) ∧
      ∀ y ∈ sphere z R, ¬ Equilibrium A.1 (move A.2 i t) y := by
  have zero := ArcContact.isolated crit fold
  simp only [Folds.force,Prepared.path] at zero
  have root := crit.root
  rw [Prepared.path] at root
  have near : ∀ᶠ y in 𝓝 z, ∀ j, y ≠ A.1 j :=
    eventually_all.mpr fun j => continuousAt_id.eventually_ne (root.1 j)
  obtain ⟨r,rp,sub⟩ := nhds_basis_closedBall.mem_iff.mp (near.and zero)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds rp)]
    with R pos small
  have inc := closedBall_subset_closedBall (x := z) small.le
  refine ⟨fun y hy => (sub (inc hy)).1,?_⟩
  intro y hy eq
  have same := (sub (inc (sphere_subset_closedBall hy))).2 eq.2
  exact (show 0 < R from pos).ne (by simpa [same] using mem_sphere.mp hy)

theorem nearby (live : A.2 i ≠ 0) (lt : t < 1) (hit : Ends A.1 A.2 i x t z)
    (crit : Critical (line A.1 A.2 i (time A.2 i t)) z v)
    (fold : Fold (line A.1 A.2 i) (time A.2 i t) z v)
    (mem : V ∈ 𝓝 (t,z)) :
    ∀ᶠ w : P n × Space in 𝓝 (A,x), Nondegenerate w.1.1 w.1.2 w.2 →
      ∃ u ∈ V, Ends w.1.1 w.1.2 i w.2 u.1 u.2 := by
  obtain ⟨S,st,T,tz,sub⟩ := mem_nhds_prod_iff.mp mem
  obtain ⟨r,rp,inside⟩ := nhds_basis_closedBall.mem_iff.mp tz
  have trace := TraceReversal.death live hit crit fold
  have rad : ∀ᶠ R in 𝓝[>] (0:ℝ), 0 < R ∧ R < r :=
    Filter.Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds rp))
  obtain ⟨R,⟨pos,small⟩,⟨off,clear⟩,model⟩ :=
    (rad.and ((walls (A := A) crit fold).and trace)).exists
  obtain ⟨a,b,times,contained,box⟩ := trap (A := A) lt st off clear model
  obtain ⟨h,cl⟩ := hit.2
  have start := StableRegular.enter (A := A) h cl
    (prod_mem_nhds times (closedBall_mem_nhds z pos))
  filter_upwards [continuousAt_fst.eventually box,start] with w ok enters reg
  obtain ⟨u,⟨a',b'⟩,endpt⟩ := StableStop.force ok reg (enters reg)
  exact ⟨u,sub ⟨contained a',inside (closedBall_subset_closedBall small.le b')⟩,endpt⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.StableArrival
