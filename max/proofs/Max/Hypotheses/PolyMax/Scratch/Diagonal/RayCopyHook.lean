import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyArea
import Max.Hypotheses.PolyMax.Challenge.Record.Exhaustive
import Max.Hypotheses.PolyMax.SignSpread.DeleteStart
import Max.Hypotheses.PolyMax.SignSpread.CancelSplit

/-! # Intersection with independent tests at the coincident split

At every sufficiently large split strength this conclusion holds on
a whole neighborhood, before any choice of a separated or generic
realization. In particular it can be intersected with other tests
that are only frequently satisfied at that same reference.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyHook

open Electrostatics Challenge Record SignSpread Level LevelPeak Set Filter Topology
open RayCopyCover RayCopyArea
set_option autoImplicit false
noncomputable section

variable {n m : ℕ} {p : Fin n → Space} {q : Fin n → ℝ} {z : Fin m → Space}

theorem exact_of_all (inj : Function.Injective z) (reg : ∀ j, Nondegenerate p q (z j))
    (all : range z = {x | Equilibrium p q x}) : Exact p q 0 z :=
  ⟨⟨inj,fun j => zero_iff.mpr (reg j)⟩,fun x off root =>
    all.ge (show x ∈ {x | Equilibrium p q x} from ⟨off,root⟩)⟩

theorem of_inventory [NeZero n] {δ τ : ℝ} {i j : Fin n}
    (w : Exhaustive δ τ p q i j z) : Exact p q 0 z :=
  exact_of_all w.injective w.roots w.all

theorem sample (data : Prepared.Data p q) (full : DeleteStart.Full p q) :
    ∃ z : Fin (maxCount n) → Space, Exact p q 0 z := by
  let S := isolatedLocus p q
  letI := (isolated_equilibria_finite p q).1.fintype
  let e := (Fintype.equivFinOfCardEq ((fintypeCard_eq_ncard S).trans full)).symm
  refine ⟨Subtype.val ∘ e,⟨Subtype.val_injective.comp e.injective,
    fun j => zero_iff.mpr (data.initial _ (e j).property.1)⟩,?_⟩
  intro x off root
  have h : x ∈ S := le_isolated _ (fun _ hx =>
    mem_nondegenerate_iff.mpr (data.initial _ hx)) (show Equilibrium p q x from ⟨off,root⟩)
  obtain ⟨j,eq⟩ := e.surjective ⟨x,h⟩
  exact ⟨j,congrArg Subtype.val eq⟩

theorem maximum (data : Prepared.Data p q) (full : DeleteStart.Full p q) (j : Fin n) (L : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ᶠ C in 𝓝 (CancelSplit.add (p,q) j t),
      Loaded (maxCount n) L C.1 C.2 directions := by
  obtain ⟨z,e⟩ := sample data full
  exact nearby data.inj data.active e.toSample RayCopyArea.compact RayCopyArea.live j L

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayCopyHook
