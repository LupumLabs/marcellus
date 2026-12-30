import Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayReach

/-! # Two different starts reach one actual event

All sufficiently small positive increases of the moving charge above
one work. In particular we may take 1 + 1/(N+1) for every sufficiently
large N. The claims use the physical continuation components, not the
number of formal roots of the one-dimensional equation.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayPair

open Set Filter Topology ReplaySites ReplayAxis ReplaySign ReplayReach EndMap

set_option autoImplicit false
noncomputable section

variable {r u : ℝ}

theorem left (h : Range r) (big : 1 < u) (le : u ≤ demand (-r)) :
    ∃ a < 0, Ends p (q u) 0 (point a) (time u 0) (point 0) := by
  have sub : Icc (-r) 0 ⊆ Icc (-r) r := Icc_subset_Icc le_rfl h.pos.le
  have start := intermediate_value_Icc' (neg_nonpos.mpr h.pos.le) (h.cont.mono sub)
  obtain ⟨a,ha,eq⟩ := start (show u ∈ Icc (demand 0) (demand (-r)) from
    ⟨center.1.le.trans big.le,le⟩)
  have neg : a < 0 := ha.2.lt_of_ne (by rintro rfl; linarith [center.1])
  have inc : Ico a 0 ⊆ Icc (-r) 0 := fun _ hb => ⟨ha.1.trans hb.1,hb.2.le⟩
  refine ⟨a,neg,reaches big eq (show a ∈ Ico a 0 from ⟨le_rfl,neg⟩) ?_
    isPreconnected_Ico (h.cont.mono (inc.trans sub)) ?_ ?_⟩
  · rw [closure_Ico neg.ne]
    exact ⟨neg.le,le_rfl⟩
  · exact fun x hx => h.good x (sub (inc hx)) hx.2.ne
  intro x hx
  have mem : (0:ℝ) ∈ Icc (-r) 0 := ⟨neg_nonpos.mpr h.pos.le,le_rfl⟩
  exact ⟨center.1.ge.trans (h.left.antitoneOn (inc hx) mem hx.2.le),
    (h.left.antitoneOn ha (inc hx) hx.1).trans eq.le⟩

theorem right (h : Range r) (big : 1 < u) (le : u ≤ demand r) :
    ∃ b > 0, Ends p (q u) 0 (point b) (time u 0) (point 0) := by
  have sub : Icc 0 r ⊆ Icc (-r) r := Icc_subset_Icc (neg_nonpos.mpr h.pos.le) le_rfl
  have start := intermediate_value_Icc h.pos.le (h.cont.mono sub)
  obtain ⟨b,hb,eq⟩ := start (show u ∈ Icc (demand 0) (demand r) from
    ⟨center.1.le.trans big.le,le⟩)
  have pos : 0 < b := hb.1.lt_of_ne (by rintro rfl; linarith [center.1])
  have inc : Ioc 0 b ⊆ Icc 0 r := fun _ ha => ⟨ha.1.le,ha.2.trans hb.2⟩
  refine ⟨b,pos,reaches big eq (show b ∈ Ioc 0 b from ⟨pos,le_rfl⟩) ?_
    isPreconnected_Ioc (h.cont.mono (inc.trans sub)) ?_ ?_⟩
  · rw [closure_Ioc pos.ne]
    exact ⟨le_rfl,pos.le⟩
  · exact fun x hx => h.good x (sub (inc hx)) hx.1.ne'
  intro x hx
  have mem : (0:ℝ) ∈ Icc 0 r := ⟨le_rfl,h.pos.le⟩
  exact ⟨center.1.ge.trans (h.right.monotoneOn mem (inc hx) hx.1.le),
    (h.right.monotoneOn (inc hx) hb hx.2).trans eq.le⟩

def Incoming (u : ℝ) := ∃ x y, x ≠ y ∧ Ends p (q u) 0 x (time u 0) (point 0) ∧
    Ends p (q u) 0 y (time u 0) (point 0)

theorem incoming : ∀ᶠ u in 𝓝[>] (1:ℝ), Incoming u := by
  obtain ⟨r,h⟩ := interval
  have ln : -r < 0 := neg_neg_of_pos h.pos
  have a : 1 < demand (-r) := center.1 ▸
    h.left (left_mem_Icc.mpr ln.le) (right_mem_Icc.mpr ln.le) ln
  have b : 1 < demand r := center.1 ▸
    h.right (left_mem_Icc.mpr h.pos.le) (right_mem_Icc.mpr h.pos.le) h.pos
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds a),
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds b)] with u hu ha hb
  obtain ⟨x,hx,e⟩ := left h hu ha
  obtain ⟨y,hy,f⟩ := right h hu hb
  exact ⟨_,_,fun eq => (hx.trans hy).ne (congrArg (fun z : Space => z 0) eq),e,f⟩

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.ReplayPair
