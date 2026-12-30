import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyMean
import Max.Hypotheses.PolyMax.SignSpread.JourneyRate

/-! # A common bias-ray condition on the named reversal rows

The original starts themselves are supplied to the compact direction
cover. Once the array is chosen the property passes to every subsample,
including a selection made from the reversal observations afterwards.
No extra population has to be removed to align the two samples.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointShelter

open Electrostatics Challenge SignSpread Level Set Filter Topology RayCopyReady RayCopyArea

set_option autoImplicit false
noncomputable section

open Challenge.Path (P)

variable {n m r : ℕ} {p : Fin (n+1) → Space} {q : Fin (n+1) → ℝ} {d : Space}
  {z : Fin m → Space} {w : Fin r → Space} {L : ℕ}

theorem restrict (h : cleared ((p,q),z) L d) (sub : range w ⊆ range z) :
    cleared ((p,q),w) L d := by
  obtain ⟨t,pos,K,cp,h,miss⟩ := h
  refine ⟨t,pos,K,cp,⟨h.far,?_,h.last⟩,miss⟩
  intro j
  obtain ⟨i,hi⟩ := sub (mem_range_self j)
  simpa only [hi] using h.safe i

variable {R E : Type*} {A : P n} {x : R → Space} {y : E → StableTip.Tip}

def Guard (L : ℕ) (C : P (n+1)) (u : R → Space) : Prop :=
  ∀ m : ℕ, ∀ w : Fin m → Space, range w ⊆ range u →
    ∀ d ∈ directions, cleared (C,w) L d

theorem of_sample {C : P (n+1)} {u : R → Space} (onto : range u ⊆ range z)
    (h : ∀ d ∈ directions, cleared (C,z) L d) : Guard L C u :=
  fun _ _ sub _ hd => restrict (h _ hd) (sub.trans onto)

theorem near [Finite R] (data : Prepared.Data A.1 A.2)
    (inj : Function.Injective x) (reg : ∀ j, Nondegenerate A.1 A.2 (x j))
    (y : E → StableTip.Tip) [Finite E] (j : Fin n) (L : ℕ) :
    ∀ᶠ t in atTop, ∀ᶠ a : P (n+1) × (R → Space) × (E → StableTip.Tip)
      in 𝓝 (CancelSplit.add A j t,x,y), Guard L a.1 a.2.1 := by
  classical
  letI : Fintype R := Fintype.ofFinite R
  let e := (Fintype.equivFin R).symm
  have s : Sample A.1 A.2 0 (x ∘ e) :=
    ⟨inj.comp e.injective,fun i => zero_iff.mpr (reg (e i))⟩
  filter_upwards [RayCopyCover.simultaneous data.inj data.active s
    RayCopyArea.compact RayCopyArea.live j L] with t ht
  have ct : Continuous (fun a : P (n+1) × (R → Space) × (E → StableTip.Tip) =>
      (a.1,a.2.1 ∘ e)) :=
    continuous_fst.prodMk (continuous_pi fun i => (continuous_apply (e i)).comp continuous_snd.fst)
  filter_upwards [(ct.tendsto (CancelSplit.add A j t,x,y)).eventually ht]
    with a pass
  refine of_sample ?_ pass
  rintro _ ⟨k,rfl⟩
  obtain ⟨l,hl⟩ := e.surjective k
  exact ⟨l,congrArg a.2.1 hl⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointShelter
