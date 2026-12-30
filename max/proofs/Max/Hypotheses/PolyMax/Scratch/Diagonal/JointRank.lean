import Max.Hypotheses.PolyMax.Scratch.Diagonal.JointHits

/-! # The restriction rank pays for all hit directions

Points already measured can be debited at their actual evaluation
rank. Collinear or otherwise dependent previous observations do not
consume the same budget twice. If they have saturated the restriction
space then every new direction misses the locus.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRank

open Electrostatics Set Module JointCurve JointNull JointSpan JointCharge JointHits

set_option autoImplicit false
noncomputable section

open scoped Classical

variable {κ : Type} {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {I J : Finset κ} {V U B S : Finset Space} {g : κ → Space → Space} {F : ℕ → Tests}

variable {Z : Set Space} {d : ℕ}

def sample (E : Tests) (Z : Set Space) : E →ₗ[ℝ] (Z → ℝ) where
  toFun f x := f.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rank (E : Tests) (Z : Set Space) := finrank ℝ (LinearMap.range (sample E Z))

theorem dim (E : Tests) [FiniteDimensional ℝ E] (S : Finset Space) :
    rank E S + JointSpan.room E S = finrank ℝ E := by
  have eq : LinearMap.ker (sample E S) = free E S := by
    ext f
    change (sample E S) f = 0 ↔ ∀ y ∈ S, f.val y = 0
    exact ⟨fun h y hy => congrFun h ⟨y,hy⟩,fun h => funext fun x => h _ x.property⟩
  have k := (sample E S).finrank_range_add_finrank_ker
  rwa [eq] at k

theorem bound (h : Charged p q F B I U g) (cut : Cut (F d) Z)
    (thin : Absent p q Z) (old : S ⊆ B) (inside : (S : Set Space) ⊆ Z)
    (fd : FiniteDimensional ℝ (F d)) :
    (hits U g I Z).card + rank (F d) S ≤ rank (F d) Z := by
  let J := hits U g I Z
  have each (j) (hj : j ∈ J) : ∃ z ∈ U.image (g j), z ∈ Z := by
    obtain ⟨_,x,hx,hit⟩ := Finset.mem_filter.mp hj
    exact ⟨_,Finset.mem_image_of_mem _ hx,hit⟩
  choose! z selected lie using each
  let T := S ∪ J.image z
  have all : (T : Set Space) ⊆ Z := by
    intro x hx
    rcases Finset.mem_union.mp hx with prior|new
    · exact inside prior
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp new
    exact lie _ hj
  have inc : LinearMap.ker (sample (F d) Z) ≤ free (F d) T := by
    intro f hf y hy
    exact congrFun (LinearMap.mem_ker.mp hf) ⟨y,all hy⟩
  have le := h d S old J (Finset.filter_subset ..) z selected
    (JointCurve.mono thin (JointHits.subset cut all))
  have cmp := Submodule.finrank_mono inc
  have e := (sample (F d) Z).finrank_range_add_finrank_ker
  have b := dim (F d) S
  change J.card + JointSpan.room (F d) T ≤ JointSpan.room (F d) S at le
  change _ ≤ JointSpan.room (F d) T at cmp
  change rank (F d) Z + _ = _ at e
  change J.card + _ ≤ _
  omega

theorem saturated (h : Charged p q F B I U g) (cut : Cut (F d) Z)
    (thin : Absent p q Z) (old : S ⊆ B) (inside : (S : Set Space) ⊆ Z)
    (fd : FiniteDimensional ℝ (F d)) (full : rank (F d) Z ≤ rank (F d) S) :
    ∀ j ∈ I, ∀ x ∈ U, g j x ∉ Z := by
  intro j hj x hx hit
  have big : 0 < (hits U g I Z).card :=
    Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,x,hx,hit⟩⟩
  have small := bound h cut thin old inside fd
  omega

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointRank
