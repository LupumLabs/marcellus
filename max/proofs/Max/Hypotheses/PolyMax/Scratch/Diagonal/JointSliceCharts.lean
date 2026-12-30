import Max.Hypotheses.PolyMax.Conditioned.Patches

/-! # A linear-size family of valid patches covering a bounded set -/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceCharts

open Conditioned Packing.Charts
open scoped Classical
set_option autoImplicit false
noncomputable section

abbrev Label := Chart Space × Patch

variable {n : ℕ} {p : Fin n → Space}

def Good (p : Fin n → Space) (a : Label) :=
  (∃ i, p i = a.1.center) ∧ ∀ x ∈ a.2.region a.1, Domain p a.1 x ∧
    ∀ i, dist x a.1.center ≤ 2 * dist x (p i)

theorem charts :
    ∃ M : ℕ, ∀ {n : ℕ} [NeZero n] (p : Fin n → Space) (S : Set Space),
      Bornology.IsBounded S → (∀ x ∈ S, ∀ i, x ≠ p i) →
      ∃ A : Finset Label, A.card ≤ M*n ∧ (∀ a ∈ A, Good p a) ∧
        ∀ x ∈ S, ∃ a ∈ A, x ∈ a.2.region a.1 := by
  obtain ⟨m,patch⟩ := bounded_patches
  refine ⟨31*m,?_⟩
  intro n _ p S bd away
  let P := Finset.univ.image p
  have ne : P.Nonempty := ⟨_,Finset.mem_image_of_mem p (Finset.mem_univ 0)⟩
  obtain ⟨A,size,all⟩ := Packing.Charts.cover P ne
  have site : P.card ≤ n := Finset.card_image_le.trans (by simp)
  have small : A.card ≤ 31*n := by omega
  let T (c : Chart Space) := {x ∈ S | ∃ r, Fits P c x r}
  choose B sz sub good using fun c => patch p c (T c)
    (bd.subset (fun _ h => h.1)) (fun _ h => h.2)
  let L (c) := (B c).image (Prod.mk c)
  refine ⟨(A.biUnion L).filter (Good p),?_,fun _ h => (Finset.mem_filter.mp h).2,?_⟩
  · calc
      _ ≤ ∑ c ∈ A, (L c).card := (Finset.card_filter_le ..).trans Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ A, m := Finset.sum_le_sum fun c _ => Finset.card_image_le.trans (sz c)
      _ = A.card * m := by rw [Finset.sum_const,smul_eq_mul]
      _ ≤ (31*n)*m := Nat.mul_le_mul_right _ small
      _ = _ := by ring
  intro x hx
  obtain ⟨y,hy,minimal⟩ := P.exists_min_image (dist x) ne
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hy
  have pos : 0 < dist x y := dist_pos.mpr fun e => away x hx i (e.trans hi.symm)
  obtain ⟨c,hc,g⟩ := all x _ pos ⟨y,hy,rfl⟩ minimal
  obtain ⟨j,_,ctr⟩ := Finset.mem_image.mp g.center
  obtain ⟨u,hu,hit⟩ := sub c x ⟨hx,_,g⟩
  exact ⟨(c,u),Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
    ⟨c,hc,Finset.mem_image_of_mem _ hu⟩,⟨j,ctr⟩,good c u hu⟩,hit⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.JointSliceCharts
