import Max.Hypotheses.PolyMax.Sheet.Reference.Detector
import Max.Hypotheses.PolyMax.Sheet.Orthant.Discrepancy

/-! # Recovering the parity of the sheet

For each tested label use its reference sign in the parity product.
Strict acceptance ensures these replacements preserve every sign.
The anchor, whose sign is positive, is omitted throughout.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Reference

open Finset Packing Monic
open Orthant (strict strict_mul)

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {E : Finset (Fin n)} {p : Fin n → Space} {j : Fin n}
    {a : Fin n → ℝ} {h : Fin n → Fin n} {t : ℝ} {x : Space} {s : Signs n}

def source (E : Finset (Fin n)) (h : Fin n → Fin n) (i : Fin n) :=
  if i ∈ E then h i else i

def correction (p : Fin n → Space) (j : Fin n) (E : Finset (Fin n)) (h : Fin n → Fin n)
    (t : ℝ) (z : Point j E) :=
  ∏ i : Relative.Ratio j, w p j E t z (source E h i.val)

theorem correction_mem : correction p j E h t ∈ block j E (n,0) := by
  have size : (univ : Finset (Relative.Ratio j)).card ≤ n := by
    simp [Relative.Ratio]
  unfold correction
  simpa only [one_mul] using product_mem univ
    (f := fun (i : Relative.Ratio j) z => w p j E t z (source E h i.val))
    (fun i => w_mem _) size

private theorem strict_product {ι : Type} (T : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, f i ≠ 0) :
    (∏ i ∈ T, f i) ≠ 0 ∧ strict (∏ i ∈ T, f i) = ∏ i ∈ T, strict (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [strict]
  | @insert i T hi ih =>
    rw [prod_insert hi,prod_insert hi,strict_mul (hf i) ih.1,ih.2]
    exact ⟨mul_ne_zero (hf i) ih.1,rfl⟩

theorem correction_lift (ht : 0 < t) (hs : s j = true) (ref : ∀ i ∈ E, h i ∉ E) :
    let P := correction p j E h t (lift p j E t s x)
    P ≠ 0 ∧ strict P = ∏ i : Relative.Ratio j, polarity (s (source E h i.val)) := by
  let f (i : Relative.Ratio j) := w p j E t (lift p j E t s x) (source E h i.val)
  have atRef (i : Fin n) : source E h i ∉ E := by
    by_cases he : i ∈ E
    · simpa only [source,if_pos he] using ref i he
    simpa only [source,if_neg he] using he
  have hp (u) : 0 < d p t x u := d_pos ht u
  have eq (i : Relative.Ratio j) : f i = polarity (s (source E h i.val)) *
      d p t x j * d p t x (source E h i.val) := w_formula ht hs (atRef _)
  have nz (i) : f i ≠ 0 := by
    rw [eq]
    exact mul_ne_zero (mul_ne_zero (polarity_ne _) (hp j).ne') (hp _).ne'
  obtain ⟨ne,e⟩ := strict_product univ f nz
  refine ⟨ne,e.trans (prod_congr rfl fun i _ => ?_)⟩
  rw [eq,mul_assoc,strict_mul (polarity_ne _) (mul_pos (hp _) (hp _)).ne',
    show strict (d p t x j * d p t x (source E h i.val)) = 1 from if_pos (mul_pos (hp _) (hp _)),
    mul_one]
  cases s (source E h i.val) <;> norm_num [strict,polarity]

theorem parity (ht : 0 < t) (hs : s j = true) (hj : j ∉ E)
    (ref : ∀ i ∈ E, h i ∉ E) (pos : 0 < detector p j E a h t (lift p j E t s x)) :
    (∏ i : Relative.Ratio j, polarity (s i.val)) *
      strict (correction p j E h t (lift p j E t s x)) = 1 := by
  have agree := agreement ht ((detector_lift ht hs hj ref).mp pos)
  rw [(correction_lift ht hs ref).2,← prod_mul_distrib]
  refine prod_eq_one fun i _ => ?_
  have same : s (source E h i.val) = s i.val := by
    unfold source
    split
    · exact agree _ ‹_›
    rfl
  rw [same]
  cases s i.val <;> norm_num [polarity]

end
end Max.Hypotheses.PolyMax.Sheet.Reference
