import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedLocus
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedCoordinates
import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedPacking
import Max.Hypotheses.PolyMax.SignedBranch

/-! # A connected pair fills its entire moving component

On a Ready transfer two distinct starts leave no room for another
start or a point at time one, including the removed pole. The largest
time in this component is strictly interior and is a singular time.
No common first loss or absence of births is assumed.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedComponent

open Electrostatics SignSpread Graph Set Filter Topology
open JointWeakDeleteMerge JointWeakDeleteTips JointWeakDeleteSpine JointWeakDeleteGeneric
open JointWeakDeletePolynomialContact JointWeakDeletePairs JointMixedLocus
open JointMixedEnds

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {i j : Fin n} {x y z : Space}
  {K : Set (ℝ × Space)}

theorem zero (h : ((0:ℝ),y) ∈ component p q i j x) : Equilibrium p q y := by
  have v := connectedComponentIn_subset _ _ h
  have eq := v.2.resolve_right fun u => zero_ne_one u.1
  simpa [load] using eq

theorem link (r : Ready p q) (d : Directed q i j) :
    Link p q i j x y ↔ Equilibrium p q x ∧ 0 < jac p q x ∧ jac p q y < 0 ∧
      ((0:ℝ),y) ∈ component p q i j x := by
  constructor
  · rintro ⟨rx,_,px,ny,_,sub,_,cc,l,h⟩
    exact ⟨rx,px,ny,cc.2.subset_connectedComponentIn l sub h⟩
  rintro ⟨rx,px,ny,h⟩
  obtain ⟨cp,cc⟩ := complete r d rx
  exact ⟨rx,zero h,px,ny,component p q i j x,connectedComponentIn_subset ..,cp,cc,seated rx _ _,h⟩

theorem pair (r : Ready p q) (d : Directed q i j) (ne : x ≠ y)
    (sub : K ⊆ surface p q (merge q i j)) (cp : IsCompact K) (con : IsConnected K)
    (hx : ((0:ℝ),x) ∈ K) (hy : ((0:ℝ),y) ∈ K) :
    K = component p q i j x ∧
    (∀ z, ((0:ℝ),z) ∈ K → z = x ∨ z = y) ∧
    ∀ w ∈ K, w.1 < 1 ∧ Equilibrium p (load q (merge q i j) w.1) w.2 := by
  have start {u : Space} (h : ((0:ℝ),u) ∈ K) :
      Tip (surface p q (merge q i j)) (0,u) :=
    JointMixedCoordinates.initial r _ (zero (con.2.subset_connectedComponentIn hx sub h))
  obtain ⟨eq,only,_⟩ := JointMixedEnds.pair (JointMixedCoordinates.coords r d)
    (fun h => ne (congrArg Prod.snd h)) (start hx) (start hy) sub cp con hx hy
  refine ⟨eq,fun _ h => (only _ h (start h)).imp
    (congrArg Prod.snd) (congrArg Prod.snd),?_⟩
  rintro ⟨t,u⟩ h
  have lt : t < 1 := by
    refine lt_of_le_of_ne (sub h).1.2 fun e => ?_
    subst t
    have tip := JointMixedCoordinates.terminal r d (sub h)
    rcases only _ h tip with l|l <;> exact one_ne_zero (congrArg Prod.fst l)
  exact ⟨lt,(sub h).2.resolve_right fun bad => lt.ne bad.1⟩

theorem exhausted (r : Ready p q) (d : Directed q i j) (root : Equilibrium p q x)
    (ne : x ≠ y) (join : ((0:ℝ),y) ∈ component p q i j x) :
    (∀ z, ((0:ℝ),z) ∈ component p q i j x → z = x ∨ z = y) ∧
    ∀ w ∈ component p q i j x, w.1 < 1 ∧ Equilibrium p (load q (merge q i j) w.1) w.2 := by
  obtain ⟨cp,con⟩ := complete r d root
  exact (pair r d ne (connectedComponentIn_subset ..) cp con (seated root i j) join).2

theorem distinct (h : Link p q i j x y) : x ≠ y :=
  fun eq => h.2.2.2.1.not_ge (eq ▸ h.2.2.1.le)

theorem singleton (r : Ready p q) (d : Directed q i j) (h : Link p q i j x y)
    (hz : ((0:ℝ),z) ∈ component p q i j x) : z = x ∨ z = y :=
  (exhausted r d h.1 (distinct h) ((link r d).mp h).2.2.2).1 z hz

/-- At a regular point before time one, the component contains a
point at a strictly later time. This need not be a through branch. -/
theorem later {t : ℝ} (h : (t,z) ∈ component p q i j x) (lt : t < 1)
    (reg : Nondegenerate p (load q (merge q i j) t) z) :
    ∃ w ∈ component p q i j x, t < w.1 := by
  let Q := merge q i j
  let s : unitInterval := ⟨t,(connectedComponentIn_subset _ _ h).1⟩
  let a : solutions p (JointWeakDeleteRoute.w q Q) := ⟨(s,z),reg⟩
  let F (v : solutions p (JointWeakDeleteRoute.w q Q)) := ((time v : ℝ),v.val.2)
  have ct : Continuous F := (continuous_subtype_val.comp Graph.cont).prodMk continuous_subtype_val.snd
  have sub : F '' connectedComponent a ⊆ surface p q Q := by
    rintro _ ⟨v,_,rfl⟩
    exact ⟨(time v).property,Or.inl v.property.1⟩
  have cover := (isPreconnected_connectedComponent.image F ct.continuousOn).subset_connectedComponentIn
    (show (t,z) ∈ F '' connectedComponent a from ⟨a,mem_connectedComponent,rfl⟩) sub
  have ch := Graph.chart (p := p) (JointWeakDeleteRoute.cont q Q)
  have nb := (ch.isOpenMap _ (Interval.components ch a)).mem_nhds
    (show s ∈ time '' connectedComponent a from ⟨a,mem_connectedComponent,rfl⟩)
  haveI : NeBot (𝓝[>] s) := nhdsGT_neBot_of_exists_gt ⟨1,lt⟩
  obtain ⟨_,⟨b,hb,rfl⟩,hi⟩ := Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds nb)
    (self_mem_nhdsWithin : Ioi s ∈ 𝓝[>] s))
  exact ⟨F b,by rw [component,connectedComponentIn_eq h]; exact cover ⟨b,hb,rfl⟩,hi⟩

def singular (p : Fin n → Space) (q Q : Fin n → ℝ) :=
  {w : ℝ × Space | w.1 ∈ Ioo (0:ℝ) 1 ∧ Equilibrium p (load q Q w.1) w.2 ∧
    jac p (load q Q w.1) w.2 = 0}

theorem summit (r : Ready p q) (d : Directed q i j) (root : Equilibrium p q x)
    (ne : x ≠ y) (join : ((0:ℝ),y) ∈ component p q i j x) :
    ∃ w ∈ component p q i j x, w ∈ singular p q (merge q i j) ∧
      IsMaxOn Prod.fst (component p q i j x) w := by
  obtain ⟨cp,con⟩ := complete r d root
  obtain ⟨⟨t,u⟩,h,high⟩ := cp.exists_isMaxOn con.1 continuous_fst.continuousOn
  obtain ⟨lt,eq⟩ := (exhausted r d root ne join).2 _ h
  have bad : ¬ Nondegenerate p (load q (merge q i j) t) u := by
    intro reg
    obtain ⟨_,hw,up⟩ := later h lt reg
    exact up.not_ge (high hw)
  have pos : 0 < t := by
    refine lt_of_le_of_ne (connectedComponentIn_subset _ _ h).1.1 fun e => ?_
    subst t
    apply bad
    simpa [load] using r.prepared.initial u (zero h)
  exact ⟨_,h,⟨⟨pos,lt⟩,eq,by_contra fun nz => bad ⟨eq,(det_ne_iff_bijective _).mp nz⟩⟩,high⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointMixedComponent
