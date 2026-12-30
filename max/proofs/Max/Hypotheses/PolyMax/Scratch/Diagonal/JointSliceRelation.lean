import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Separation.Regular

/-! # Collapsing the connected components of each time slice

A continuous open time projection is enough if, near each point, two
observations at the same time are connected within that slice. Openness
propagates this local fact along a whole connected component of a fiber.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceRelation

open Set Topology Filter

set_option autoImplicit false
noncomputable section

variable {X T : Type*} [TopologicalSpace X] {f : X → T} {x y z : X}

def Together (f : X → T) (x y : X) :=
  y ∈ connectedComponentIn (f ⁻¹' {f x}) x

def Local (f : X → T) :=
  ∀ x, ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, f y = f z → Together f y z

theorem refl (f : X → T) (x : X) : Together f x x := mem_connectedComponentIn rfl

theorem Together.time (h : Together f x y) : f x = f y :=
  (show f y = f x from connectedComponentIn_subset (f ⁻¹' {f x}) x h).symm

theorem Together.symm (h : Together f x y) : Together f y x := by
  rw [Together,← h.time,← connectedComponentIn_eq h]
  exact refl f x

theorem Together.trans (h : Together f x y) (g : Together f y z) : Together f x z := by
  rw [Together,connectedComponentIn_eq h,h.time]
  exact g

def parts (f : X → T) : Setoid X :=
  ⟨Together f,refl f,fun h => h.symm,fun h g => h.trans g⟩

def name (f : X → T) : X → Quotient (parts f) := Quotient.mk _

theorem names : name f x = name f y ↔ Together f x y :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

theorem onto (f : X → T) : Function.Surjective (name f) :=
  fun a => Quotient.exists_rep a

theorem continuous_name (f : X → T) : Continuous (name f) :=
  continuous_quot_mk

variable [TopologicalSpace T]

theorem open_name (ct : Continuous f) (op : IsOpenMap f) (loc : Local f) : IsOpenMap (name f) := by
  intro U u
  let A := name f ⁻¹' (name f '' U)
  have step (x y : X) (eq : f x = f y)
      (touch : x ∈ closure (interior A ∩ f ⁻¹' {f y})) : x ∈ interior A := by
    obtain ⟨W,hw,g⟩ := loc x
    obtain ⟨z,wz,hz,t⟩ := mem_closure_iff_nhds.mp touch (interior W) (interior_mem_nhds.mpr hw)
    have near : f '' (W ∩ interior A) ∈ 𝓝 (f x) := by
      rw [eq,← show f z = f y from t]
      exact op.image_mem_nhds (inter_mem (mem_interior_iff_mem_nhds.mp wz)
        (isOpen_interior.mem_nhds hz))
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hw,show f ⁻¹' (f '' (W ∩ interior A)) ∈ 𝓝 x from
      (ct.continuousAt (x := x)).preimage_mem_nhds near] with b hb hit
    obtain ⟨c,⟨hc,ha⟩,same⟩ := hit
    obtain ⟨d,hd,dc⟩ := show name f c ∈ name f '' U from (show c ∈ A from interior_subset ha)
    exact ⟨d,hd,dc.trans (names.mpr (g c hc b hb same))⟩
  apply isOpen_coinduced.mpr
  change IsOpen A
  rw [← interior_eq_iff_isOpen]
  refine Subset.antisymm interior_subset ?_
  rintro x ⟨y,hy,e⟩
  have h : Together f y x := names.mp e
  have ymem : y ∈ interior A :=
    mem_interior_iff_mem_nhds.mpr (mem_of_superset (u.mem_nhds hy)
      fun _ a => mem_image_of_mem _ a)
  let C := connectedComponentIn (f ⁻¹' {f y}) y
  let B := closure (interior A ∩ f ⁻¹' {f y})
  have cover : C ⊆ B ∪ (interior A)ᶜ := by
    intro z hz
    by_cases hz' : z ∈ interior A
    · exact .inl (subset_closure ⟨hz',connectedComponentIn_subset _ _ hz⟩)
    exact .inr hz'
  have dis : C ∩ (B ∩ (interior A)ᶜ) = ∅ := by
    ext z
    exact iff_of_false (fun a => a.2.2 (step z y (connectedComponentIn_subset (f ⁻¹' {f y}) y a.1)
      a.2.1)) (notMem_empty _)
  have part := (isPreconnected_iff_subset_of_disjoint_closed.mp
    (show IsPreconnected C from isPreconnected_connectedComponentIn)) B (interior A)ᶜ
    isClosed_closure isOpen_interior.isClosed_compl cover dis
  exact step x y h.time.symm ((part.resolve_right fun d => d (refl f y) ymem) h)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceRelation
