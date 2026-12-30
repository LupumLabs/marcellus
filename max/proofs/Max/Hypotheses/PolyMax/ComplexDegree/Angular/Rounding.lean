import Max.Hypotheses.PolyMax.ComplexDegree.Angular.Threshold

/-! # Selecting one comparison on every edge -/

namespace Max.Hypotheses.PolyMax.ComplexDegree.Angular

open Filter Topology
open Annulus ComplexRoots

set_option autoImplicit false
noncomputable section

open Finset

variable {ι α β : Type*} [Fintype ι] [Nonempty β]

/-- If every edge can be rounded for every nonnegative system of weights,
the choices can be made simultaneously for products. A negative multiplier
selects a lower value instead of an upper one. -/
theorem select_product (s : Finset α) (c : ℝ) (F : α → ι → ℝ) (G : α → β → ι → ℝ)
    (hf : ∀ i j, 0 ≤ F i j) (hg : ∀ i b j, 0 ≤ G i b j)
    (step : ∀ i (w : ι → ℝ), (∀ j, 0 ≤ w j) →
      ∃ b, c * (∑ j, w j * F i j) ≤ c * ∑ j, w j * G i b j) :
    ∃ t : α → β, c * (∑ j, ∏ i ∈ s, F i j) ≤ c * ∑ j, ∏ i ∈ s, G i (t i) j := by
  classical
  have aux (u : Finset α) (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) :
      ∃ t : α → β, c * (∑ j, w j * ∏ i ∈ u, F i j) ≤
        c * ∑ j, w j * ∏ i ∈ u, G i (t i) j := by
    induction u using Finset.induction_on generalizing w with
    | empty => exact ⟨Classical.arbitrary _,by simp⟩
    | @insert i u hi ih =>
      obtain ⟨t,le⟩ := ih (fun j => w j * F i j) (fun j => mul_nonneg (hw j) (hf i j))
      obtain ⟨b,bd⟩ := step i (fun j => w j * ∏ a ∈ u, G a (t a) j)
        fun j => mul_nonneg (hw j) (prod_nonneg fun a _ => hg _ _ _)
      have same (j : ι) : (∏ a ∈ u, G a (Function.update t i b a) j) =
          ∏ a ∈ u, G a (t a) j := by
        refine prod_congr rfl fun a ha => ?_
        rw [Function.update_of_ne (ne_of_mem_of_not_mem ha hi)]
      refine ⟨Function.update t i b,?_⟩
      simp only [prod_insert hi,Function.update_self,same,← mul_assoc]
      simp_rw [mul_right_comm (w _) (∏ a ∈ u, G a (t a) _)] at bd
      exact le.trans bd
  simpa only [one_mul] using aux s (fun _ => 1) (fun _ => zero_le_one)

/-- Each rounded coordinate is tested on the same finite set of observations. -/
abbrev Threshold := Set.Ioc (0:ℝ) 1

instance : Nonempty Threshold := ⟨⟨1,zero_lt_one,le_rfl⟩⟩

end
end Max.Hypotheses.PolyMax.ComplexDegree.Angular
