import Max.Hypotheses.PolyMax.Scratch.SignSpread.StableLink

/-! # Every finite part of a regular lift persists

Starting anywhere on the same component, two sufficiently close
perturbed regular points remain connected. This includes lifts
through the disappearance time if their roots stay regular and
off every site. A singular limit only supplies entry into an
arbitrarily small open window.
-/
namespace Max.Hypotheses.PolyMax.Scratch.SignSpread.StableRegular

open Electrostatics Challenge.Path StableChart StableLink Set Filter Topology Component

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {A : P n} {i : Fin n} {u v : Node} {x : Space}

theorem near (h : v ∈ regular i A) : ∀ᶠ w in 𝓝 v, Link i A v w := by
  have c : Continuous (fun w : Node => (A,v,w)) := by fun_prop
  exact c.continuousAt.eventually (eventually_eventually_nhds.mpr (Link.refl h))

theorem same (u : Node) (v : regular i A) :
    ∀ᶠ w : regular i A in 𝓝 v, Link i A u v.val ↔ Link i A u w.val := by
  filter_upwards [continuous_subtype_val.continuousAt.eventually (near v.property)] with w hw
  exact ⟨fun h => h.trans hw v.property,fun h => h.trans hw.symm w.property⟩

theorem clopen (i : Fin n) (A : P n) (u : Node) :
    IsClopen {v : regular i A | Link i A u v.val} := by
  constructor
  · rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro v hv
    filter_upwards [same u v] with w hw using fun h => hv (hw.mpr h)
  rw [isOpen_iff_mem_nhds]
  intro v hv
  filter_upwards [same u v] with w hw using hw.mp hv

theorem along (h : Nondegenerate A.1 A.2 x) (hv : v ∈ arc h i) :
    Link i A (0,x) v := by
  obtain ⟨y,hy,rfl⟩ := hv
  exact (clopen i A (0,x)).connectedComponent_subset
    (show Link i A (0,x) (base h i).val from Link.refl (base h i).property) hy

theorem reach (h : Nondegenerate A.1 A.2 x) (hv : v ∈ arc h i)
    {V : Set Node} (mem : V ∈ 𝓝 v) :
    ∀ᶠ w : P n × Space in 𝓝 (A,x), ∀ reg : Nondegenerate w.1.1 w.1.2 w.2,
      ∃ z ∈ arc reg i, z ∈ V := by
  obtain ⟨f,e,c,ok⟩ := follow (A := A) (i := i) (member h i hv)
  have a : ContinuousAt (fun w : P n × Space => f w.1) (A,x) := c.comp continuousAt_fst
  have b : Tendsto (fun w : P n × Space => (w.1,(0,w.2),f w.1))
      (𝓝 (A,x)) (𝓝 (A,((0:unitInterval),x),v)) := by
    rw [← e]
    exact continuousAt_fst.prodMk_nhds
      ((continuousAt_const.prodMk continuousAt_snd).prodMk_nhds a)
  have vnear : ∀ᶠ w : P n × Space in 𝓝 (A,x), f w.1 ∈ V := by
    apply a.eventually
    change V ∈ 𝓝 (f A)
    rwa [e]
  filter_upwards [b.eventually (along h hv),continuousAt_fst.eventually ok,vnear]
    with w eq good inV reg
  refine ⟨f w.1,?_,inV⟩
  have s := eq (base reg i).property good
  have start : ((0:unitInterval),w.2) ∈ regular i w.1 := (base reg i).property
  rw [connectedComponentIn_eq_image start] at s
  have hit := mem_connectedComponentIn good
  rw [← s] at hit
  exact hit

theorem enter (h : Nondegenerate A.1 A.2 x) (hv : v ∈ closure (arc h i))
    {V : Set Node} (mem : V ∈ 𝓝 v) :
    ∀ᶠ w : P n × Space in 𝓝 (A,x), ∀ reg : Nondegenerate w.1.1 w.1.2 w.2,
      ∃ z ∈ arc reg i, z ∈ V := by
  obtain ⟨u,hu,op⟩ := ((mem_closure_iff_frequently.mp hv).and_eventually
    (eventually_eventually_nhds.mpr mem)).exists
  exact reach h hu op

end
end Max.Hypotheses.PolyMax.Scratch.SignSpread.StableRegular
