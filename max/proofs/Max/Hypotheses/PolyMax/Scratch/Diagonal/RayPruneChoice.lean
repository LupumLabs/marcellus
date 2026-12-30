import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPrunePlan

/-! # Select one common set of inexpensive columns

First sum the normalized prices down each column. Among all sets
of the required size choose one of least total cost. A single swap
bounds its average by the average across all proposed columns.
Then discard rows whose combined cost is at least one.
-/
namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneChoice

open Finset
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {ι κ : Type*} {r : ℕ} {D : Finset ι} {S : Finset κ}

theorem choose (offer : r ≤ D.card) (W : ι → ℝ) :
    ∃ U ⊆ D, U.card = r ∧ D.card * ∑ i ∈ U, W i ≤ r * ∑ i ∈ D, W i := by
  obtain ⟨U,mem,best⟩ := exists_min_image (powersetCard r D) (fun A => ∑ i ∈ A, W i)
    (powersetCard_nonempty.mpr offer)
  obtain ⟨sub,len⟩ := mem_powersetCard.mp mem
  refine ⟨U,sub,len,?_⟩
  have order (i) (hi : i ∈ U) (j) (hj : j ∈ D \ U) : W i ≤ W j := by
    obtain ⟨ok,out⟩ := mem_sdiff.mp hj
    have absent : j ∉ U.erase i := fun h => out (mem_of_mem_erase h)
    have size := card_pos.mpr (show U.Nonempty from ⟨i,hi⟩)
    have hit : insert j (U.erase i) ∈ powersetCard r D := by
      refine mem_powersetCard.mpr ⟨insert_subset ok ((erase_subset _ _).trans sub),?_⟩
      rw [card_insert_of_notMem absent,card_erase_of_mem hi]
      omega
    have swap := best _ hit
    rw [sum_insert absent,← add_sum_erase U W hi] at swap
    exact le_of_add_le_add_right swap
  have price : ∑ i ∈ U, ∑ _j ∈ D \ U, W i ≤ ∑ _i ∈ U, ∑ j ∈ D \ U, W j :=
    sum_le_sum fun i hi => sum_le_sum (order i hi)
  simp only [sum_const,nsmul_eq_mul,← mul_sum,card_sdiff_of_subset sub,len,
    Nat.cast_sub offer] at price
  rw [← sum_sdiff sub (f := W)]
  linarith only [price]

def kept (S : Finset κ) (U : Finset ι) (w : ι → κ → ℝ) :=
  S.filter fun x => (∑ i ∈ U, w i x) < 1

theorem loss (S : Finset κ) (U : Finset ι) {w : ι → κ → ℝ}
    (nn : ∀ i x, 0 ≤ w i x) :
    (S.card : ℝ) ≤ (kept S U w).card + ∑ i ∈ U, ∑ x ∈ S, w i x := by
  let A := kept S U w
  have sub : A ⊆ S := filter_subset ..
  have charge (x) (h : x ∈ S \ A) : (1:ℝ) ≤ ∑ i ∈ U, w i x := by
    obtain ⟨ins,out⟩ := mem_sdiff.mp h
    exact le_of_not_gt fun small => out (mem_filter.mpr ⟨ins,small⟩)
  have count : ((S \ A).card:ℝ) ≤ ∑ x ∈ S, ∑ i ∈ U, w i x := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      (sum_le_sum charge).trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
        (fun x _ _ => sum_nonneg fun i _ => nn i x))
  rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),sum_comm] at count
  exact sub_le_iff_le_add'.mp count

theorem common (offer : r ≤ D.card) (S : Finset κ) (w : ι → κ → ℝ)
    (nn : ∀ i x, 0 ≤ w i x) :
    ∃ U ⊆ D, U.card = r ∧
      (D.card:ℝ) * S.card ≤ D.card * (kept S U w).card +
        r * ∑ i ∈ D, ∑ x ∈ S, w i x := by
  obtain ⟨U,sub,len,pay⟩ := choose offer (fun i => ∑ x ∈ S, w i x)
  refine ⟨U,sub,len,?_⟩
  have h := mul_le_mul_of_nonneg_left (loss S U nn) (Nat.cast_nonneg (α := ℝ) D.card)
  rw [mul_add] at h
  exact h.trans (add_le_add le_rfl pay)

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPruneChoice
