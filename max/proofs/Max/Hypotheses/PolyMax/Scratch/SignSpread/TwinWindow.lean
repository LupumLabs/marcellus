import Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinBox

/-! # A fixed interval for both perturbed starts and every arrival

First choose a small positive increase of the anchor charge. At
vanishing geometric scale this lifts each central time above zero
while keeping both ends negative. Then choose the geometric scale
so that the whole lower graph stays below the other peak whenever
the limiting heights are ordered.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinWindow

open TwinJet TwinShape TwinLayout TwinModel ReplaySites Filter Topology Set TwinHill TwinBox

set_option autoImplicit false
noncomputable section

variable {m k : ℕ} {r ε δ : ℝ} {g h : Fin m} {j : Fin k}

def graph (g : Fin m) (j : Fin k) := slice (turn g j)

theorem middle (hr : 0 < r) : (0:ℝ) ∈ Icc (-r) r := ⟨by linarith,hr.le⟩

theorem small (hr : 0 < r) : |(0:ℝ)| ≤ r := by simpa using hr.le

theorem origin (p : Uniform m k r) (hr : 0 < r) (he : |ε| ≤ r) (g : Fin m) (j : Fin k) :
    Peak (graph g j 0 ε) r 0 :=
  ⟨chart p (small hr) he g j,middle hr,tangent g j ε⟩

theorem ends (p : Uniform m k r) (hr : 0 < r) (g : Fin m) (j : Fin k) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Breaks (graph g j 0 ε) r := by
  have t := origin p hr (small hr) g j
  have e : graph g j 0 0 0 = 0 := by
    change turn g j (0,0,0) = 0
    rw [at_zero]
    norm_num [level]
  have zero : -r < 0 := by linarith
  have a := (t.rising ⟨le_rfl,zero.le⟩ ⟨zero.le,le_rfl⟩ zero).trans_eq e
  have b := (t.falling ⟨le_rfl,hr.le⟩ ⟨hr.le,le_rfl⟩ hr).trans_eq e
  have c (x : ℝ) : ContinuousAt (fun y => graph g j 0 y x) 0 := by
    simp only [graph,TwinModel.limit,level]
    fun_prop
  filter_upwards [self_mem_nhdsWithin,((c (-r)).eventually (gt_mem_nhds a)).filter_mono
    nhdsWithin_le_nhds,((c r).eventually (gt_mem_nhds b)).filter_mono nhdsWithin_le_nhds]
      with ε he ha hb
  exact ⟨ha,(level_pos g j he).trans_eq (at_zero g j ε).symm,hb⟩

theorem keep (p : Uniform m k r) (hr : 0 < r) (he : |ε| ≤ r)
    (signs : Breaks (graph g j 0 ε) r) :
    ∀ᶠ δ in 𝓝 (0:ℝ), Breaks (graph g j δ ε) r := by
  have c (x : ℝ) (hx : x ∈ Icc (-r) r) : ContinuousAt (fun y => graph g j y ε x) 0 := by
    have l : ContinuousAt (fun y => (y,ε,x)) (0:ℝ) := by fun_prop
    exact (p g j 0 ε x (small hr) he hx).smooth.continuousAt.comp
      (f := fun y => (y,ε,x)) l
  have l := (neg_le_self hr.le)
  filter_upwards [(c (-r) ⟨le_rfl,l⟩).eventually (gt_mem_nhds signs.neg),
    (c 0 (middle hr)).eventually (lt_mem_nhds signs.pos),
    (c r ⟨l,le_rfl⟩).eventually (gt_mem_nhds signs.endNeg)] with δ a b d
  exact ⟨a,b,d⟩

theorem tube {P : ℝ → ℝ → Prop}
    (h : ∀ u ∈ Icc (-r) r, ∀ᶠ x : ℝ × ℝ in 𝓝 (0,u), P x.1 x.2) :
    ∀ᶠ δ in 𝓝 (0:ℝ), ∀ u ∈ Icc (-r) r, P δ u := by
  let S := {x : ℝ × ℝ | P x.1 x.2}
  have sub : ({0} : Set ℝ) ×ˢ Icc (-r) r ⊆ interior S := by
    rintro ⟨x,u⟩ ⟨hx,hu⟩
    obtain rfl : x = 0 := hx
    exact mem_interior_iff_mem_nhds.mpr (h u hu)
  obtain ⟨U,V,op,_,a,b,d⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior sub
  filter_upwards [op.mem_nhds (a (mem_singleton (0:ℝ)))] with δ hd
  exact fun u hu => interior_subset (s := S) (d (show (δ,u) ∈ U ×ˢ V from ⟨hd,b hu⟩))

theorem ordered (p : Uniform m k r) (hr : 0 < r) (he : |ε| ≤ r)
    (lt : level g j ε < level h j ε) :
    ∀ᶠ δ in 𝓝 (0:ℝ), ∀ u ∈ Icc (-r) r, graph g j δ ε u < graph h j δ ε 0 := by
  refine tube fun u hu => ?_
  have a : ContinuousAt (fun x : ℝ × ℝ => graph g j x.1 ε x.2) (0,u) :=
    (p g j 0 ε u (small hr) he hu).smooth.continuousAt.comp
      (f := fun x : ℝ × ℝ => (x.1,ε,x.2))
      (show ContinuousAt (fun x : ℝ × ℝ => (x.1,ε,x.2)) (0,u) by fun_prop)
  have b : ContinuousAt (fun x : ℝ × ℝ => graph h j x.1 ε 0) (0,u) :=
    (p h j 0 ε 0 (small hr) he (middle hr)).smooth.continuousAt.comp
      (f := fun x : ℝ × ℝ => (x.1,ε,(0:ℝ)))
      (show ContinuousAt (fun x : ℝ × ℝ => (x.1,ε,(0:ℝ))) (0,u) by fun_prop)
  exact a.eventually_lt b (((origin p hr he g j).top hu).trans_lt
    ((at_zero g j ε).trans_lt (lt.trans_eq (at_zero h j ε).symm)))

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.TwinWindow
