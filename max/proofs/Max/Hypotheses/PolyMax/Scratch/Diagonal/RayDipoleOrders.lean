import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayPowers
import Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleBounds

/-! # Four orders in a physical cluster

The orders are −3 for the translated residual, −2 for the net charge,
zero for the exterior field at the centre and one for its increment.
The six pairwise transitions suffice even if any mode is identically zero.
-/

namespace Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleOrders

open Electrostatics RayCrossover RaySplit RayDipoleInside RayDipoleBounds
open RayPowers
set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}
  {s : Finset (Fin n)} {x c : Space} {e M : ℝ}

def order : Fin 4 → ℕ := ![0,1,3,4]

def envelope (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (s : Finset (Fin n)) :=
  ![8 * moment p q c s, |net q s|, ‖bias p q c s‖, grade p q c s]

def terms (p : Fin n → Space) (q : Fin n → ℝ) (x c : Space) (s : Finset (Fin n)) :=
  ![rest p q x c s,mono q x c s,bias p q c s,outside p q x c s]

theorem sum (p : Fin n → Space) (q : Fin n → ℝ) (x c : Space) (s : Finset (Fin n)) :
    field p q x = ∑ j, terms p q x c s j := by
  rw [field_sum p q x c s,Fin.sum_univ_four]
  simp [terms,rest]
  abel

theorem radial (p : Fin n → Space) (q : Fin n → ℝ) (x c : Space) (s : Finset (Fin n)) :
    RayPowers.radial order 3 (terms p q x c s) =
      (-2:ℝ) • mono q x c s + (-3:ℝ) • rest p q x c s + outside p q x c s := by
  rw [RayPowers.radial,Fin.sum_univ_four]
  rw [show order 0 = 0 by decide,show order 1 = 1 by decide,show order 2 = 3 by decide,
    show order 3 = 4 by decide,show terms p q x c s 0 = rest p q x c s from rfl,
    show terms p q x c s 1 = mono q x c s from rfl,
    show terms p q x c s 2 = bias p q c s from rfl,
    show terms p q x c s 3 = outside p q x c s from rfl]
  push_cast
  module

theorem nonneg (p : Fin n → Space) (q : Fin n → ℝ) (c : Space) (s : Finset (Fin n))
    (j : Fin 4) : 0 ≤ envelope p q c s j := by
  fin_cases j
  · exact mul_nonneg (by norm_num) (RayDipoleInside.nonneg ..)
  · exact abs_nonneg _
  · exact norm_nonneg _
  exact grade_nonneg ..

theorem sizes (rp : 0 < dist x c) (p : Fin n → Space) (q : Fin n → ℝ)
    (s : Finset (Fin n)) :
    RayPowers.amount order (envelope p q c s) 3 (dist x c) =
      ![8 * moment p q c s / dist x c ^ 3, |net q s| / dist x c ^ 2,
        ‖bias p q c s‖, dist x c * grade p q c s] := by
  funext j
  fin_cases j <;> simp [RayPowers.amount,order,envelope] <;> field_simp

theorem value (h : Layout p x c s) (q : Fin n → ℝ) (j : Fin 4) :
    ‖terms p q x c s j‖ ≤ RayPowers.amount order (envelope p q c s) 3 (dist x c) j := by
  rw [sizes h.pos]
  fin_cases j
  · exact RayDipoleInside.value h q
  · exact (RayDipoleInside.amount h.pos q s).le
  · exact le_rfl
  exact (RaySplit.outer h q).1

theorem cap (h : Layout p x c s) (b : Budget p q x c s M) (hf : ‖field p q x‖ ≤ M)
    (j : Fin 4) : RayPowers.amount order (envelope p q c s) 3 (dist x c) j ≤ 16 * M := by
  rw [sizes h.pos]
  have mp := (norm_nonneg _).trans hf
  fin_cases j
  · change 8 * _ / _ ≤ _
    rw [mul_div_assoc]
    linarith only [b.first,mp]
  · exact b.total.trans (by linarith only [mp])
  · exact (constant h b hf).trans (by linarith only [mp])
  exact b.exterior.trans (by linarith only [mp])

theorem pay (h : Layout p x c s) (b : Budget p q x c s M) (hf : ‖field p q x‖ ≤ M)
    (ep : 0 ≤ e) (all : ∀ j, tail (dist x c) (dist c (p j)) ≤ e)
    (cuts : ∀ i j, order i < order j →
      tail (dist x c) (cross order (envelope p q c s) i j) ≤ e) :
    ∃ k : ℝ, ‖fderiv ℝ (field p q) x (x-c) - k • field p q x‖ ≤ 524288 * e * M := by
  have mp := (norm_nonneg _).trans hf
  have em := mul_nonneg ep mp
  have low : ‖fderiv ℝ (field p q) x (x-c) - RayPowers.radial order 3 (terms p q x c s)‖ ≤
      1024 * (e * (16 * M)) := by
    rw [radial]
    linarith only [RayDipoleBounds.radial h b ep all,em]
  obtain ⟨k,hk⟩ := residual (nonneg p q c s) h.pos ep cuts
    (show ∀ j, order j ≤ 4 by intro j; fin_cases j <;> decide)
    (value h q) (cap h b hf) (sum p q x c s) low
  norm_num only [Fintype.card_fin,Nat.cast_ofNat] at hk
  exact ⟨k,by linarith only [hk,em]⟩

end
end Max.Hypotheses.PolyMax.Scratch.Diagonal.RayDipoleOrders
