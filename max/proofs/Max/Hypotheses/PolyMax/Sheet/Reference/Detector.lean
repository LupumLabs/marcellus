import Max.Hypotheses.PolyMax.Sheet.Reference.Pair

/-! # A polynomial detector on the monic lift

The extra common product over the reference labels supplies one sixth
power of each square. A row uses only the factor at its own reference
site. Many rows may have the same reference site.
-/

namespace Max.Hypotheses.PolyMax.Sheet.Reference

open Finset Packing Monic
open Bidegree (constant)

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {E : Finset (Fin n)} {p : Fin n → Space} {j : Fin n}
    {a : Fin n → ℝ} {h : Fin n → Fin n} {t : ℝ} {x : Space} {s : Signs n}

def filler (p : Fin n → Space) (j : Fin n) (E : Finset (Fin n)) (t : ℝ)
    (T : Finset (Fin n)) (z : Point j E) :=
  ∏ u ∈ T, D p j E t z u ^ 6

def detector (p : Fin n → Space) (j : Fin n) (E : Finset (Fin n)) (a : Fin n → ℝ)
    (h : Fin n → Fin n) (t : ℝ) (z : Point j E) :=
  (∑ l ∈ Eᶜ, cleared p j E a t l z) * (filler p j E t Eᶜ z * D p j E t z j ^ 12) -
    ∑ i ∈ E, ∑ l ∈ Eᶜ, cleared p j E a t l z *
      (filler p j E t (Eᶜ.erase (h i)) z * pair p j E h t i l z)

theorem filler_mem (T : Finset (Fin n)) : filler p j E t T ∈ block j E (6*n,0) := by
  exact product_mem T (f := fun u z => D p j E t z u ^ 6)
    (fun u => pow_mem (square_row u) 6 (by decide)) (by simpa using card_le_univ T)

theorem detector_mem : detector p j E a h t ∈ block j E (16*n+20,12) := by
  have le : ((2 + 10*n,0) : Bidegree.Degree) + (6*n+18,12) ≤ (16*n+20,12) := by
    refine ⟨?_,le_rfl⟩
    simp only [Prod.fst_add]
    omega
  have hd : (fun z => D p j E t z j ^ 12) ∈ block j E (12,0) :=
    pow_mem (square_row j) 12 (by decide)
  have bm : (fun z => filler p j E t Eᶜ z * D p j E t z j ^ 12) ∈ block j E (6*n+18,12) := by
    exact mul_mem (filler_mem _) hd (by refine ⟨?_,?_⟩ <;> simp)
  have row (i l) : (fun z => filler p j E t (Eᶜ.erase (h i)) z * pair p j E h t i l z)
      ∈ block j E (6*n+18,12) :=
    mul_mem (filler_mem _) (pair_mem i l) le_rfl
  exact (block j E (16*n+20,12)).sub_mem
    (mul_mem (sum_mem Eᶜ (f := cleared p j E a t) cleared_mem) bm le)
    (sum_mem E fun i => sum_mem Eᶜ fun l => mul_mem (cleared_mem l) (row i l) le)

theorem detector_lift (ht : 0 < t) (hs : s j = true) (hj : j ∉ E)
    (ref : ∀ i ∈ E, h i ∉ E) :
    0 < detector p j E a h t (lift p j E t s x) ↔
      cost p j E a h t x s < mass p j E a t x := by
  let z := lift p j E t s x
  let W := ∏ u ∈ Eᶜ, den p j E a t u z
  let H := filler p j E t Eᶜ z
  let scale := W * (H * D p j E t z j ^ 12)
  have dp (u) : 0 < D p j E t z u := by
    unfold z
    rw [D_lift]
    exact Soft.square_pos p ht.ne' x u
  have wp : 0 < W := prod_pos fun u _ => den_pos ht u
  have hp : 0 < H := prod_pos fun u _ => pow_pos (dp u) 6
  have sp : 0 < scale := mul_pos wp (mul_pos hp (pow_pos (dp j) _))
  have lm : (∑ l ∈ Eᶜ, cleared p j E a t l z) * (H * D p j E t z j ^ 12) =
      mass p j E a t x * scale := by
    unfold mass scale
    rw [sum_mul,sum_mul]
    refine sum_congr rfl fun l hl => ?_
    rw [show cleared p j E a t l z = weight p j a t x l * W from cleared_lift ht hl,mul_assoc]
  have lc : (∑ i ∈ E, ∑ l ∈ Eᶜ, cleared p j E a t l z *
      (filler p j E t (Eᶜ.erase (h i)) z * pair p j E h t i l z)) =
      cost p j E a h t x s * scale := by
    unfold cost
    simp only [sum_mul]
    refine sum_congr rfl fun i hi => sum_congr rfl fun l hl => ?_
    have eq : H = D p j E t z (h i) ^ 6 * filler p j E t (Eᶜ.erase (h i)) z :=
      (mul_prod_erase Eᶜ (fun u => D p j E t z u ^ 6) (mem_compl.mpr (ref i hi))).symm
    have pairEq : pair p j E h t i l z =
        D p j E t z j ^ 12 * D p j E t z (h i) ^ 6 * factor p h t x s i l :=
      pair_lift ht hs hj hi (ref i hi) l
    unfold scale
    rw [eq,pairEq,show cleared p j E a t l z = weight p j a t x l * W from cleared_lift ht hl]
    ac_rfl
  change 0 < detector p j E a h t z ↔ _
  rw [detector,lm,lc,sub_pos,mul_lt_mul_iff_left₀ sp]

end
end Max.Hypotheses.PolyMax.Sheet.Reference
