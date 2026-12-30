import Max.Hypotheses.PolyMax.Challenge.Mountain.Basic
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-! # Components above a level

A strict upper component contains a peak. Two points in that component
are still together at some strictly higher level.
-/

namespace Max.Hypotheses.PolyMax.Challenge.Mountain

open Set Filter Topology

set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X] {f : X → ℝ} {t : ℝ} {x y : X}
  {P : Finset X}

structure Peaks (f : X → ℝ) (P : Finset X) : Prop where
  ct : Continuous f
  peak : ∀ x ∈ P, ∀ᶠ y in 𝓝 x, f y ≤ f x
  rise : ∀ x ∉ P, ∃ᶠ y in 𝓝 x, f x < f y

def branch (f : X → ℝ) (t : ℝ) (x : X) :=
  connectedComponentIn {y | t < f y} x

theorem mem_branch (h : t < f x) : x ∈ branch f t x := mem_connectedComponentIn h

theorem above (h : y ∈ branch f t x) : t < f y := connectedComponentIn_subset {z | t < f z} x h

theorem base_above (h : y ∈ branch f t x) : t < f x :=
  (connectedComponentIn_nonempty_iff (F := {z | t < f z}) (x := x)).mp ⟨y,h⟩

theorem coincide (h : y ∈ branch f t x) : branch f t x = branch f t y :=
  connectedComponentIn_eq h

theorem nested {r : ℝ} (h : r ≤ t) : branch f t x ⊆ branch f r x :=
  connectedComponentIn_mono _ fun _ hy => h.trans_lt hy

theorem at_least (ct : Continuous f) (h : y ∈ closure (branch f t x)) : t ≤ f y :=
  closure_minimal (fun _ a => (above a).le) (isClosed_le continuous_const ct) h

variable [LocallyConnectedSpace X]

theorem open_branch (ct : Continuous f) (t : ℝ) (x : X) : IsOpen (branch f t x) :=
  (isOpen_lt continuous_const ct).connectedComponentIn

theorem reenter (ct : Continuous f) (h : y ∈ closure (branch f t x)) (hy : t < f y) :
    y ∈ branch f t x := by
  obtain ⟨z,hz,inside⟩ := mem_closure_iff.mp h _ (open_branch ct t y) (mem_branch hy)
  rw [coincide inside,← coincide hz]
  exact mem_branch hy

/-- No local path connectivity is needed. The union of the higher
components through x is relatively closed in the component at t. -/
theorem higher (ct : Continuous f) (h : y ∈ branch f t x) :
    ∃ r > t, y ∈ branch f r x := by
  let U := {z | ∃ r > t, z ∈ branch f r x}
  have op : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨r,hr,hz⟩
    exact mem_of_superset ((open_branch ct r x).mem_nhds hz) fun w hw => ⟨r,hr,hw⟩
  obtain ⟨a,ha,ax⟩ := exists_between (base_above h)
  have meet : (branch f t x ∩ U).Nonempty :=
    ⟨x,mem_branch (base_above h),a,ha,mem_branch ax⟩
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset op meet ?_ h
  rintro z ⟨hz,mem⟩
  obtain ⟨b,hb,bz⟩ := exists_between (above mem)
  obtain ⟨w,hw,r,hr,wr⟩ := mem_closure_iff.mp hz _ (open_branch ct b z) (mem_branch bz)
  have wx := nested (min_le_right b r) wr
  have wz := nested (min_le_left b r) hw
  refine ⟨min b r,lt_min hb hr,?_⟩
  rw [coincide wx,← coincide wz]
  exact mem_branch (lt_of_le_of_lt (min_le_left _ _) bz)

variable [CompactSpace X]

theorem Peaks.representative (H : Peaks f P) (hy : t < f y) :
    ∃ p : P, y ∈ branch f t p := by
  have compact : IsCompact (closure (branch f t y)) := isClosed_closure.isCompact
  obtain ⟨x,hx,maximal⟩ := compact.exists_isMaxOn ⟨y,subset_closure (mem_branch hy)⟩
    H.ct.continuousOn
  have ax := hy.trans_le (maximal (subset_closure (mem_branch hy)))
  have inside := reenter H.ct hx ax
  have peak : x ∈ P := by
    by_contra miss
    obtain ⟨z,hz,hb⟩ := ((H.rise _ miss).and_eventually
      ((open_branch H.ct t y).eventually_mem inside)).exists
    exact hz.not_ge (maximal (subset_closure hb))
  refine ⟨⟨x,peak⟩,?_⟩
  change y ∈ branch f t x
  rw [← coincide inside]
  exact mem_branch hy

theorem Peaks.exists [Nonempty X] (H : Peaks f P) : P.Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨p,_⟩ := H.representative (sub_one_lt (f x))
  exact ⟨p,p.property⟩

end Max.Hypotheses.PolyMax.Challenge.Mountain
