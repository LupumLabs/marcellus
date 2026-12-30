import Max.Hypotheses.PolyMax.Projective.Arc

/-! # Real row zeros in the gaps between consecutive nodes -/

namespace Max.Hypotheses.PolyMax.Projective.Endpoint

open Finset
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {d c : Fin (n+1) → ℝ}

def gaps (c : Fin (n+1) → ℝ) := univ.filter fun i : Fin n => ¬ c i.castSucc * c i.succ < 0

def middle (d : Fin (n+1) → ℝ) (i : Fin n) : ℝ := -2 / (d i.castSucc + d i.succ)

def gap (d : Fin (n+1) → ℝ) (i : Fin n) := (middle d i : ℂ)

def test (d : Fin (n+1) → ℝ) (i : Fin n) (j : Fin (n+1)) : ℝ :=
  1 + d j * middle d i

theorem nonneg (hd : StrictMono d) (zero : d 0 = 0) (j) : 0 ≤ d j :=
  zero ▸ hd.monotone (Fin.zero_le j)

private theorem mid_pos (hd : StrictMono d) (zero : d 0 = 0) (i : Fin n) :
    0 < d i.castSucc + d i.succ :=
  add_pos_of_nonneg_of_pos (nonneg hd zero _) ((nonneg hd zero _).trans_lt
    (hd Fin.castSucc_lt_succ))

theorem gap_neg (hd : StrictMono d) (zero : d 0 = 0) (i : Fin n) :
    (gap d i).re < 0 := by
  simp only [gap,Complex.ofReal_re,middle]
  exact div_neg_of_neg_of_pos (by norm_num) (mid_pos hd zero i)

private theorem left (hd : StrictMono d) (zero : d 0 = 0) (i : Fin n)
    {j : Fin (n+1)} (before : j ≤ i.castSucc) : 0 < test d i j := by
  have p := mid_pos hd zero i
  unfold test middle
  field_simp
  linarith [hd.monotone before,hd (Fin.castSucc_lt_succ : i.castSucc < i.succ)]

private theorem right (hd : StrictMono d) (zero : d 0 = 0) (i : Fin n)
    {j : Fin (n+1)} (after : i.succ ≤ j) : test d i j < 0 := by
  have p := mid_pos hd zero i
  unfold test middle
  field_simp
  linarith [hd.monotone after,hd (Fin.castSucc_lt_succ : i.castSucc < i.succ)]

theorem form_gap (d : Fin (n+1) → ℝ) (i : Fin n) (j : Fin (n+1)) :
    form (d j) (gap d i) = (test d i j : ℂ) := by simp [form,gap,test]

private theorem arc_ne (hd : StrictMono d) (zero : d 0 = 0) {i k : Fin n} (lt : i < k) :
    arc d (gap d i) ≠ arc d (gap d k) := by
  have e : i.succ ∈ arc d (gap d i) := by
    simpa [arc,form_gap] using right hd zero i le_rfl
  intro eq
  rw [eq] at e
  have le : i.succ ≤ k.castSucc := Nat.succ_le_of_lt (show i.val < k.val from lt)
  exact (left hd zero k le).not_gt (by simpa [arc,form_gap] using e)

theorem arc_inj (hd : StrictMono d) (zero : d 0 = 0) :
    Function.Injective (fun i => arc d (gap d i)) := by
  intro i k eq
  exact le_antisymm (le_of_not_gt fun h => arc_ne hd zero h eq.symm)
    (le_of_not_gt fun h => arc_ne hd zero h eq)

theorem gap_inj (hd : StrictMono d) (zero : d 0 = 0) : Function.Injective (gap d) :=
  fun _ _ eq => arc_inj hd zero (congrArg (arc d) eq)

theorem arc_one (hd : StrictMono d) (zero : d 0 = 0) (i : Fin n) :
    arc d (gap d i) ≠ arc d 1 := by
  have e : i.succ ∈ arc d (gap d i) := by
    simpa [arc,form_gap] using right hd zero i le_rfl
  intro eq
  rw [eq] at e
  have ne : ¬ 1 + d i.succ < 0 := by linarith [nonneg hd zero i.succ]
  exact ne (by simpa [arc,form] using e)

private theorem other_pos (hd : StrictMono d) (zero : d 0 = 0) {i k : Fin n} (ne : k ≠ i) :
    0 < test d k i.castSucc * test d k i.succ := by
  rcases ne.lt_or_gt with lt|lt
  · have le : k.succ ≤ i.castSucc := Nat.succ_le_of_lt (show k.val < i.val from lt)
    exact mul_pos_of_neg_of_neg (right hd zero k le)
      (right hd zero k (le.trans (Fin.castSucc_lt_succ.le)))
  have le : i.succ ≤ k.castSucc := Nat.succ_le_of_lt (show i.val < k.val from lt)
  exact mul_pos (left hd zero k (Fin.castSucc_lt_succ.le.trans le)) (left hd zero k le)

theorem alternating (hd : StrictMono d) (zero : d 0 = 0) (hc : ∀ j, c j ≠ 0) (i : Fin n) :
    c i.castSucc * c i.succ *
      ((∏ k ∈ gaps c, test d k i.castSucc) * (∏ k ∈ gaps c, test d k i.succ)) < 0 := by
  rw [← prod_mul_distrib]
  by_cases hi : i ∈ gaps c
  · rw [← mul_prod_erase _ _ hi]
    have pos : 0 < c i.castSucc * c i.succ :=
      lt_of_le_of_ne (not_lt.mp (mem_filter.mp hi).2) (mul_ne_zero (hc _) (hc _)).symm
    exact mul_neg_of_pos_of_neg pos (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (left hd zero i le_rfl) (right hd zero i le_rfl))
      (prod_pos fun k hk => other_pos hd zero (mem_erase.mp hk).1))
  have neg : c i.castSucc * c i.succ < 0 := by simpa [gaps] using hi
  exact mul_neg_of_neg_of_pos neg
    (prod_pos fun k hk => other_pos hd zero (by rintro rfl; exact hi hk))

end
end Max.Hypotheses.PolyMax.Projective.Endpoint
