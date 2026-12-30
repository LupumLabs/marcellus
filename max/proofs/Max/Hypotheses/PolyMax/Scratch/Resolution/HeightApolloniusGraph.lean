import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Module.Convex

/-! # A real coordinate on each connected sheet

Assume one continuous scalar coordinate admits local inverse charts
on a subset of a Hausdorff space. Each connected subset is then a
single graph in that coordinate. The charts need no uniform radius,
properness, boundedness or extension to the endpoints. The proof
glues overlapping inverse intervals by uniqueness in both directions.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusGraph

open Set Filter Topology
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {E : Type*} [TopologicalSpace E] [T2Space E]
  {X K : Set E} {π : E → ℝ} {x y z : E} {I J : Set ℝ} {f g : ℝ → E}

def Local (X : Set E) (π : E → ℝ) :=
  ∀ x ∈ X, ∃ f : ℝ → E,
    (∀ᶠ t in 𝓝 (π x), ContinuousAt f t ∧ f t ∈ X ∧ π (f t) = t) ∧
    ∀ᶠ y in 𝓝 x, y ∈ X → f (π y) = y

structure Section (X : Set E) (π : E → ℝ) (I : Set ℝ) (f : ℝ → E) : Prop where
  op : IsOpen I
  con : IsPreconnected I
  cont : ∀ t ∈ I, ContinuousAt f t
  inside : ∀ t ∈ I, f t ∈ X
  right : ∀ t ∈ I, π (f t) = t

def Joined (X : Set E) (π : E → ℝ) (x y : E) :=
  ∃ I f, Section X π I f ∧ π x ∈ I ∧ f (π x) = x ∧ π y ∈ I ∧ f (π y) = y

omit [T2Space E] in
theorem chart (loc : Local X π) (hx : x ∈ X) :
    ∃ I f, Section X π I f ∧ π x ∈ I ∧ f (π x) = x ∧
      ∀ᶠ y in 𝓝 x, y ∈ X → f (π y) = y := by
  obtain ⟨f,good,left⟩ := loc x hx
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp good
  exact ⟨_,f,⟨Metric.isOpen_ball,(convex_ball (π x) r).isPreconnected,
    fun _ h => (sub h).1,fun _ h => (sub h).2.1,fun _ h => (sub h).2.2⟩,
    Metric.mem_ball_self hr,left.self_of_nhds hx,left⟩

theorem agree (loc : Local X π) (a : Section X π I f) (b : Section X π J g)
    {t : ℝ} (ht : t ∈ I ∩ J) (eq : f t = g t) : EqOn f g (I ∩ J) := by
  have con := (a.con.ordConnected.inter b.con.ordConnected).isPreconnected
  intro u hu
  refine ((con.induction₂ (fun s r => f s = g s ↔ f r = g r) ?_
    (fun _ _ _ _ _ _ h k => h.trans k) (fun _ _ _ _ h => h.symm) ht hu).mp eq)
  intro s hs
  by_cases same : f s = g s
  · obtain ⟨w,_,left⟩ := loc (f s) (a.inside _ hs.1)
    have right : ∀ᶠ y in 𝓝 (g s), y ∈ X → w (π y) = y := by rwa [← same]
    filter_upwards [self_mem_nhdsWithin,
      ((a.cont s hs.1).eventually left).filter_mono nhdsWithin_le_nhds,
      ((b.cont s hs.2).eventually right).filter_mono nhdsWithin_le_nhds] with r hr l k
    have l' := l (a.inside _ hr.1)
    have k' := k (b.inside _ hr.2)
    rw [a.right _ hr.1] at l'
    rw [b.right _ hr.2] at k'
    exact iff_of_true same (l'.symm.trans k')
  obtain ⟨U,V,op,oq,hsu,hsv,dis⟩ := t2_separation same
  filter_upwards [((a.cont s hs.1).eventually (op.eventually_mem hsu)).filter_mono
    nhdsWithin_le_nhds,((b.cont s hs.2).eventually (oq.eventually_mem hsv)).filter_mono
      nhdsWithin_le_nhds] with r l k
  exact iff_of_false same (fun h => disjoint_left.mp dis l (h.symm ▸ k))

theorem glue (loc : Local X π) (l : Joined X π x y) (r : Joined X π y z) :
    Joined X π x z := by
  obtain ⟨I,f,a,hx,fx,hy,fy⟩ := l
  obtain ⟨J,g,b,hy',gy,hz,gz⟩ := r
  let w (t : ℝ) := if t ∈ I then f t else g t
  have eq := agree loc a b (show π y ∈ I ∩ J from ⟨hy,hy'⟩) (fy.trans gy.symm)
  have li : EqOn w f I := fun t ht => if_pos ht
  have ri : EqOn w g J := by
    intro t ht
    by_cases h : t ∈ I
    · exact (li h).trans (eq ⟨h,ht⟩)
    exact if_neg h
  refine ⟨I ∪ J,w,⟨a.op.union b.op,a.con.union _ hy hy' b.con,?_,?_,?_⟩,
    Or.inl hx,(li hx).trans fx,Or.inr hz,(ri hz).trans gz⟩
  · rintro t (ht|ht)
    · exact (a.cont t ht).congr_of_eventuallyEq ((a.op.eventually_mem ht).mono fun _ h => li h)
    exact (b.cont t ht).congr_of_eventuallyEq ((b.op.eventually_mem ht).mono fun _ h => ri h)
  · rintro t (ht|ht)
    · rw [li ht]; exact a.inside _ ht
    rw [ri ht]; exact b.inside _ ht
  rintro t (ht|ht)
  · rw [li ht]; exact a.right _ ht
  rw [ri ht]; exact b.right _ ht

theorem unique (loc : Local X π) (c : Continuous π) (con : IsPreconnected K)
    (sub : K ⊆ X) : InjOn π K := by
  have joint (x) (hx : x ∈ K) : ∀ᶠ y in 𝓝[K] x, Joined X π x y := by
    obtain ⟨I,f,C,hx,fx,left⟩ := chart loc (sub hx)
    filter_upwards [self_mem_nhdsWithin,left.filter_mono nhdsWithin_le_nhds,
      (c.continuousAt.eventually (C.op.eventually_mem hx)).filter_mono nhdsWithin_le_nhds]
      with y hy h cy
    exact ⟨I,f,C,hx,fx,cy,h (sub hy)⟩
  intro x hx y hy eq
  obtain ⟨_,_,_,_,a,_,b⟩ := con.induction₂ (Joined X π) joint
    (fun _ _ _ _ _ _ => glue loc) (fun _ _ _ _ ⟨I,f,C,hx,ax,hy,ay⟩ =>
      ⟨I,f,C,hy,ay,hx,ax⟩) hx hy
  rwa [← eq,a] at b

omit [T2Space E] in
theorem inside (C : Section X π I f) (h : π y ∈ I) (e : f (π y) = y)
    (hy : y ∈ connectedComponentIn X x) : f '' I ⊆ connectedComponentIn X x := by
  rw [connectedComponentIn_eq hy]
  exact (C.con.image f (fun _ ht => (C.cont _ ht).continuousWithinAt)).subset_connectedComponentIn
    ⟨_,h,e⟩ (by rintro _ ⟨t,ht,rfl⟩; exact C.inside t ht)

omit [T2Space E] in
theorem neighborhood (loc : Local X π) (c : Continuous π)
    (hy : y ∈ connectedComponentIn X x) :
    ∀ᶠ z in 𝓝 y, z ∈ X → z ∈ connectedComponentIn X x := by
  obtain ⟨I,f,C,h,e,left⟩ := chart loc (connectedComponentIn_subset _ _ hy)
  filter_upwards [left,c.continuousAt.eventually (C.op.eventually_mem h)] with z hz ht
  exact fun mem => inside C h e hy ⟨_,ht,hz mem⟩

theorem graph [Nonempty E] (loc : Local X π) (c : Continuous π) (x : E) :
    ∃ g, Section (connectedComponentIn X x) π (π '' connectedComponentIn X x) g ∧
      ∀ y ∈ connectedComponentIn X x, g (π y) = y := by
  let K := connectedComponentIn X x
  let g := Function.invFunOn π K
  have sub : K ⊆ X := connectedComponentIn_subset _ _
  have con : IsPreconnected K := isPreconnected_connectedComponentIn
  have eq : LeftInvOn g π K := (unique loc c con sub).leftInvOn_invFunOn
  have aux (t) (ht : t ∈ π '' K) :
      (π '' K) ∈ 𝓝 t ∧ ContinuousAt g t ∧ g t ∈ K ∧ π (g t) = t := by
    obtain ⟨y,hy,rfl⟩ := ht
    obtain ⟨I,f,C,h,e,_⟩ := chart loc (sub hy)
    have mem (s) (hs : s ∈ I) : f s ∈ K := inside C h e hy ⟨s,hs,rfl⟩
    refine ⟨Filter.mem_of_superset (C.op.mem_nhds h) (fun s hs =>
      ⟨_,mem s hs,C.right s hs⟩),(C.cont _ h).congr_of_eventuallyEq ?_,
      by rwa [eq hy],by rw [eq hy]⟩
    filter_upwards [C.op.eventually_mem h] with s hs
    exact (congrArg g (C.right s hs).symm).trans (eq (mem s hs))
  exact ⟨g,⟨isOpen_iff_mem_nhds.mpr fun t h => (aux t h).1,
    con.image π c.continuousOn,fun t h => (aux t h).2.1,
    fun t h => (aux t h).2.2.1,fun t h => (aux t h).2.2.2⟩,fun _ h => eq h⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusGraph
