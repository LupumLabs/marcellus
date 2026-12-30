import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusOrientation
import Max.Hypotheses.PolyMax.Annulus.Patterns

/-! # All positive-sheet patterns cost only a cubic factor

A different sign may occur at each source and each regular root.
On a fixed physical sample these are signs of n spatial polynomials,
each of degree at most 2d. The chamber estimate charges all resulting
choices by (4nd+6)³. On each choice only the b reference radii enter
the exponential factor in the rank.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusPattern

open Electrostatics HeightApolloniusOrientation HeightApolloniusSheetCount
open HeightApolloniusRestriction Finset

set_option autoImplicit false
noncomputable section

open scoped Classical

variable {n b d : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {F : Frame n b d} {S : Finset Space} {σ : Set (Fin n)}

def chambers (n d : ℕ) := (4*n*d+6)^3

def budget (n b d : ℕ) := chambers n d * price n b (d+b)

theorem signs (low : ∀ y ∈ S, ∀ i, read y (selector F i) ≠ 0) :
    (S.image (label F)).card ≤ chambers n d := by
  let e := (Fintype.equivFin S).symm
  let x (j) := (e j).val
  let s (i) := {j | i ∈ label F (x j)}
  have eq : Set.range (fun j => {i | j ∈ s i}) = (S.image (label F) : Set (Set (Fin n))) := by
    ext σ
    constructor
    · rintro ⟨j,rfl⟩
      exact mem_image.mpr ⟨x j,(e j).property,rfl⟩
    intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨j,hj⟩ := e.surjective ⟨y,hy⟩
    have : x j = y := congrArg Subtype.val hj
    exact ⟨j,show label F (x j) = label F y from congrArg _ this⟩
  have cap := Annulus.sign_patterns (fun j k => x j k) s (selector F) (degree F)
    (fun j i => low _ (e j).property i) (fun _ _ => Iff.rfl)
  rw [Annulus.Matching.patterns,eq,Set.ncard_coe_finset] at cap
  exact cap.trans_eq (by unfold chambers; ring)

theorem single (live : ∀ y ∈ S, Live F y) (law : ∀ y ∈ S, Law F p y)
    (root : ∀ y ∈ S, Nondegenerate p q y) (constant : ∀ y ∈ S, label F y = σ) :
    S.card ≤ price n b (d+b) := by
  let x (y : S) := y.val
  have pay := paid (x := x) (σ := σ) (fun z => constant _ z.property)
    (fun z => live _ z.property) (fun z => law _ z.property)
    (fun z => (root _ z.property).1.1)
  have count := sample pay (fun i z => live _ z.property i) Subtype.val_injective
    (fun z => root _ z.property)
  simpa using count

theorem all (live : ∀ y ∈ S, Live F y) (law : ∀ y ∈ S, Law F p y)
    (root : ∀ y ∈ S, Nondegenerate p q y) : S.card ≤ budget n b d := by
  have cap := signs (F := F) (S := S)
    (fun y hy i => (positive (law y hy) (live y hy) (root y hy).1.1 i).1)
  let U := S.image (label F)
  have cell (σ) : (S.filter fun y => label F y = σ).card ≤ price n b (d+b) :=
    single (σ := σ) (fun y h => live y (mem_filter.mp h).1)
      (fun y h => law y (mem_filter.mp h).1) (fun y h => root y (mem_filter.mp h).1)
      (fun _ h => (mem_filter.mp h).2)
  calc
    _ = ∑ σ ∈ U, (S.filter fun y => label F y = σ).card := card_eq_sum_card_image _ _
    _ ≤ ∑ _σ ∈ U, price n b (d+b) := sum_le_sum (fun σ _ => cell σ)
    _ ≤ _ := by simpa [budget,U] using Nat.mul_le_mul_right (price n b (d+b)) cap

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusPattern
