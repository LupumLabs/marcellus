import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinaryRowZone

/-! # Arbitrarily expensive tolerance at the optimal exception count

For each reference count k>0 and each prescribed degree and price
there is an open physical family with m+1 regular equilibria and
k+m+1 positive sources. On every retained subset of at least
width r observations, twice the spatial polynomial dimension
minus one is exactly the minimum bill for Strong. Even there the
finite precision price exceeds L. The assertion about subsets
requires m+1 ≥ width r to supply an instance. Generic prepared
arrays are frequent throughout the family when there are ≥4 sites.

This obstruction uses linearly many observations. It does not
assert maximality or exponentially many equilibria.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinarySharp

open Electrostatics Challenge HeightApolloniusBinaryRepeat HeightApolloniusBinarySigned
open HeightApolloniusBinaryNecessary HeightApolloniusBinaryStrong HeightApolloniusBinaryFloor
open HeightApolloniusBinaryRowZone HeightApolloniusBinaryRefusal Topology Filter
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {k r m L : ℕ}

theorem sample (kp : 0 < k) {A} (a : A ∈ patch k r m (tol L)) :
    ∃ T : Finset Space, T.card = m+1 ∧ (∀ y ∈ T, Nondegenerate A.1 A.2 y) ∧
      ∀ Y ⊆ T, width r ≤ Y.card →
        Rich r Y ∧ (∀ b, Strong A.1 Y r b (code k 0 m) ↔ width r ≤ b+1) ∧
        ¬AtMost A.1 Y r (width r - 1) (code k 0 m) L := by
  obtain ⟨_,_,x,⟨sep,_,fit⟩,rank,reg⟩ := a
  refine ⟨Finset.univ.image x,by rw [Finset.card_image_of_injective _ sep]; simp,?_,?_⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact reg _
  intro Y sub large
  have inside : ↑Y ⊆ Set.range x := by simpa using Finset.coe_subset.mpr sub
  obtain ⟨rich,iff⟩ := HeightApolloniusBinaryRowExact.sharp kp rank inside large
  have := positive r
  exact ⟨rich,iff,HeightApolloniusBinaryZone.price kp fit inside ((iff _).mpr (by omega))
    (by omega)⟩

theorem available (kp : 0 < k) (r m L : ℕ) :
    (patch k r m (tol L)).Nonempty ∧ IsOpen (patch k r m (tol L)) ∧
      ∀ A ∈ patch k r m (tol L), 4 ≤ count k 0 m →
        ∃ᶠ B in 𝓝 A, B ∈ patch k r m (tol L) ∧ SignSpread.Prepared.Data B.1 B.2 ∧
          GeneralPosition B.1 ∧ Chamber.AllGood (Height.parameters B.1 B.2) :=
  ⟨inhabit kp r m (by unfold tol; positivity),patch_open ..,fun _ h hn => prepared hn h⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusBinarySharp
