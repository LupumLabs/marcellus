import Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusAlternatives
import Max.Hypotheses.PolyMax.SignSpread.ArcRate

/-! # Marking the occupied positions of the actual reversal table

Each column is observed at the start or at its reached fold. A menu
may be imposed just on one column. If each menu instead covers the
whole occupied population then the very same set of markers works
across every column. The deletion is counted in original rows and
uniform in all subsequent menus. No algebraic relation between a
start and its moving endpoint is assumed.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusPanel

open SignSpread SignSpread.ArcColumn SignSpread.DeleteWitness
open HeightApolloniusThin HeightApolloniusBlocks Set

set_option autoImplicit false
noncomputable section

variable {n d b N : ℕ} {A : Table n} {j : Option (Fin n)}

def layer (A : Table n) (j : Option (Fin n)) := read A j '' (A.T : Set Space)

def occupied (A : Table n) := {y | ∃ j ∈ cols A, y ∈ layer A j}

def Panel (A : Table n) (D : Option (Fin n) → Set Space) (b : ℕ) (V : Finset Space) :=
  ∀ j ∈ cols A, ∃ R : Finset Space, (R : Set Space) ⊆ D j ∧ R.card ≤ max 1 b ∧
    ∀ x ∈ V, ∃ z ∈ R, United (D j) b (read A j x) z

theorem member (h : j ∈ cols A) : layer A j ⊆ occupied A :=
  fun _ a => ⟨j,h,a⟩

variable [NeZero n]

theorem population (h : Hard A d) : Population A.p A.q A.L (occupied A) := by
  rintro _ ⟨j,hj,x,hx,rfl⟩
  cases j with
  | none =>
    have root := (h.2.2.2.2.2.2.2 x hx).1
    exact Or.inl ⟨root.1,root.isolated.mono fun _ r e => r e.2⟩
  | some i => exact Or.inr ⟨i,selected.mp hj,event h hx (selected.mp hj)⟩

theorem retain (h : Hard A d) (U : Option (Fin n) → Set Space)
    (cost : ∀ j ∈ cols A, (layer A j \ U j).encard ≤ N) :
    ∃ V ⊆ A.T, (A.T \ V).card ≤ (n+1)*N ∧
      ∀ j ∈ cols A, ∀ x ∈ V, read A j x ∈ U j := by
  classical
  let B := fun j => A.T.filter fun x => read A j x ∉ U j
  have bound (j) (hj : j ∈ cols A) : (B j).card ≤ N := by
    have sub : (B j : Set Space) ⊆ A.T := Finset.filter_subset _ _
    have inc : ((B j).image (read A j) : Set Space) ⊆ layer A j \ U j := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact ⟨⟨x,sub hx,rfl⟩,(Finset.mem_filter.mp hx).2⟩
    have num := (encard_mono inc).trans (cost j hj)
    rw [encard_coe_eq_coe_finsetCard,
      Finset.card_image_of_injOn ((injective h hj).mono sub)] at num
    exact_mod_cast num
  let E := (cols A).biUnion B
  refine ⟨A.T \ E,Finset.sdiff_subset,?_,?_⟩
  · have sub : A.T \ (A.T \ E) ⊆ E := by
      intro x hx
      obtain ⟨inT,notV⟩ := Finset.mem_sdiff.mp hx
      exact by_contra fun e => notV (Finset.mem_sdiff.mpr ⟨inT,e⟩)
    calc
      _ ≤ E.card := Finset.card_le_card sub
      _ ≤ ∑ j ∈ cols A, (B j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ cols A, N := Finset.sum_le_sum bound
      _ ≤ _ := by simpa using Nat.mul_le_mul_right N (size A)
  intro j hj x hx
  obtain ⟨inT,out⟩ := Finset.mem_sdiff.mp hx
  exact by_contra fun e => out (Finset.mem_biUnion.mpr
    ⟨j,hj,Finset.mem_filter.mpr ⟨inT,e⟩⟩)

theorem columns (h : Hard A d) (b : ℕ) :
    ∃ V ⊆ A.T, (A.T \ V).card ≤ (n+1)*loss b n A.L.card ∧ Panel A (layer A) b V := by
  classical
  have block (j) (hj : j ∈ cols A) :=
    HeightApolloniusBlocks.select (p := A.p) (q := A.q) (L := A.L) (S := layer A j)
      (fun y hy => population h y (member hj hy)) b
  choose! U sub cost R inc cap rep using block
  obtain ⟨V,sv,cv,hit⟩ := retain h U cost
  refine ⟨V,sv,cv,?_⟩
  intro j hj
  exact ⟨R j,(inc j hj).trans (sub j hj),cap j hj,fun x hx => rep j hj _ (hit j hj x hx)⟩

theorem joint (h : Hard A d) (b : ℕ) :
    ∃ V ⊆ A.T, (A.T \ V).card ≤ (n+1)*loss b n A.L.card ∧
      ∃ R : Finset Space, (R : Set Space) ⊆ occupied A ∧ R.card ≤ max 1 b ∧
        ∀ j ∈ cols A, ∀ x ∈ V, ∃ z ∈ R, United (occupied A) b (read A j x) z := by
  obtain ⟨U,sub,cost,R,inc,cap,rep⟩ := HeightApolloniusBlocks.select (population h) b
  obtain ⟨V,sv,cv,hit⟩ := retain h (fun _ => U)
    (fun _ hj => (encard_mono (sdiff_subset_sdiff (member hj) (Subset.refl _))).trans cost)
  exact ⟨V,sv,cv,R,inc.trans sub,cap,fun j hj x hx => rep _ (hit j hj x hx)⟩

end
end Max.Hypotheses.PolyMax.Scratch.Resolution.HeightApolloniusPanel
