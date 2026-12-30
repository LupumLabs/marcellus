import Max.Hypotheses.PolyMax.Scratch.SignSpread.StableChart
import Max.Hypotheses.PolyMax.Scratch.SignSpread.Obstacle

/-! # A singular equilibrium reached inside a closed window

A point of the original component in the window suffices. If its walls
and last time are empty and the window avoids poles, maximizing time on
the intersection with the closure of this very component forces a
singular equilibrium there. We need no smoothness of the limiting
equilibrium or of any unrelated branch.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.StableStop

open Electrostatics Set Filter Topology Metric Component Graph Transport StableChart

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i : Fin n} {x z : Space}
  {a b : unitInterval} {R : ℝ}

structure Window (p : Fin n → Space) (q : Fin n → ℝ) (i : Fin n)
    (a b : unitInterval) (z : Space) (R : ℝ) : Prop where
  off : ∀ y ∈ closedBall z R, ∀ j, y ≠ p j
  wall : ∀ t ∈ Icc a b, ∀ y ∈ sphere z R, ¬ Equilibrium p (move q i t) y
  last : ∀ y ∈ closedBall z R, ¬ Equilibrium p (move q i b) y

theorem later (h : Nondegenerate p q x) {u : Node} (mem : u ∈ arc h i)
    (inside : u.2 ∈ ball z R) (lt : u.1 < b) :
    ∃ v ∈ arc h i, v.1 ∈ Ioc u.1 b ∧ v.2 ∈ ball z R := by
  obtain ⟨w,hw,rfl⟩ := mem
  have map := Graph.chart (p := p) (Transport.continuous q i)
  let D := connectedComponent (base h i) ∩
    ((fun y : solutions p (move q i) => y.val.2) ⁻¹' ball z R)
  have op : IsOpen D :=
    (Interval.components map _).inter (isOpen_ball.preimage continuous_subtype_val.snd)
  have hit : time '' D ∈ 𝓝 (time w) := (map.isOpenMap D op).mem_nhds ⟨w,⟨hw,inside⟩,rfl⟩
  haveI : (𝓝[>] time w).NeBot := nhdsGT_neBot_of_exists_gt ⟨b,lt⟩
  obtain ⟨_,⟨y,hy,rfl⟩,le⟩ :=
    (Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds hit) (Ioc_mem_nhdsGT lt)).exists
  exact ⟨y.val,⟨y,hy.1,rfl⟩,le,hy.2⟩

theorem force (w : Window p q i a b z R) (h : Nondegenerate p q x)
    (hit : ∃ v ∈ arc h i, v ∈ Icc a b ×ˢ closedBall z R) :
    ∃ v ∈ Icc a b ×ˢ closedBall z R, EndMap.Ends p q i x v.1 v.2 := by
  let K := (Icc a b ×ˢ closedBall z R) ∩ closure (arc h i)
  have compact : IsCompact K :=
    (isCompact_Icc.prod (isCompact_closedBall z R)).inter_right isClosed_closure
  obtain ⟨v,hv,inside⟩ := hit
  obtain ⟨u,⟨⟨tm,space⟩,cl⟩,maximal⟩ := compact.exists_isMaxOn
    ⟨v,inside,subset_closure hv⟩ continuous_fst.continuousOn
  have root := Obstacle.away h cl (w.off _ space)
  refine ⟨u,⟨tm,space⟩,⟨root,?_⟩,h,cl⟩
  intro reg
  have lt : u.1 < b := lt_of_le_of_ne tm.2 fun e => w.last _ space (e ▸ root)
  have small : u.2 ∈ ball z R := mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp space)
    (fun eq => w.wall _ tm _ (mem_sphere.mpr eq) root))
  obtain ⟨y,hy,ht,small'⟩ := later h (Obstacle.closed h cl reg) small lt
  exact ht.1.not_ge (maximal (show y ∈ K from
    ⟨⟨⟨tm.1.trans ht.1.le,ht.2⟩,ball_subset_closedBall small'⟩,subset_closure hy⟩))

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.StableStop
