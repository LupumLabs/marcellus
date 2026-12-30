import Max.Hypotheses.PolyMax.Packing.Net.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! # Charging nearby net points to deletions

At scale T, two net points within 3T cannot both survive to scale 8T.
Each deleted point can be near at most one survivor. The five-scale
windows used to count deletions telescope over any finite index set.
-/

namespace Max.Hypotheses.PolyMax.Packing

open Finset

set_option autoImplicit false
noncomputable section

variable {X : Type*} [MetricSpace X] {P : Finset X} {S : ℤ → Finset X}

open scoped Classical in
def paired (S : ℤ → Finset X) (l : ℤ) : Finset X :=
  (S (l-2)).filter fun x => ∃ y ∈ S (l-2), x ≠ y ∧ dist x y < 3 * scale l

open scoped Classical in
theorem mem_paired {l : ℤ} {x : X} : x ∈ paired S l ↔
    x ∈ S (l-2) ∧ ∃ y ∈ S (l-2), x ≠ y ∧ dist x y < 3 * scale l :=
  by simp only [paired, mem_filter]

theorem Net.paired_le (h : Net P S) (l : ℤ) :
    ((paired S l).card : ℝ) ≤ 2 * (((S (l-2)).card : ℝ) - (S (l+3)).card) := by
  classical
  let R := paired S l
  let U := S (l+3)
  let D := S (l-2) \ U
  have high (x) (hx : x ∈ U) (y) (hy : y ∈ U) (ne : x ≠ y) :
      8 * scale l < dist x y := by
    have sep := h.separated (l+3) x hx y hy ne
    rw [show l+3 = l+1+1+1 by omega, scale_succ, scale_succ, scale_succ] at sep
    linarith
  have close (x) (hx : x ∈ R ∩ U) : ∃ y ∈ D, dist x y < 3 * scale l := by
    obtain ⟨hp, hs⟩ := mem_inter.mp hx
    obtain ⟨y, hy, ne, d⟩ := (mem_paired.mp hp).2
    refine ⟨y, mem_sdiff.mpr ⟨hy, fun hu => ?_⟩, d⟩
    linarith [high x hs y hu ne, scale_pos l]
  let f (x : X) := if e : x ∈ R ∩ U then (close x e).choose else x
  have hf (x) (hx : x ∈ R ∩ U) : f x ∈ D ∧ dist x (f x) < 3 * scale l := by
    rw [show f x = _ from dif_pos hx]
    exact (close x hx).choose_spec
  have live : (R ∩ U).card ≤ D.card := by
    apply card_le_card_of_injOn f (fun x hx => (hf x hx).1)
    intro x hx y hy e
    by_contra ne
    have d := high x (mem_inter.mp hx).2 y (mem_inter.mp hy).2 ne
    have b := (hf y hy).2
    rw [← e, dist_comm] at b
    linarith [(hf x hx).2, dist_triangle x (f x) y, scale_pos l]
  have lost : (R \ U).card ≤ D.card := card_le_card
    (sdiff_subset_sdiff (fun _ hx => (mem_paired.mp hx).1) (Subset.refl _))
  have total : D.card + U.card = (S (l-2)).card :=
    card_sdiff_add_card_eq_card (h.nested (by omega))
  have sum := card_sdiff_add_card_inter R U
  change (R.card : ℝ) ≤ 2 * (((S (l-2)).card : ℝ) - U.card)
  have le : R.card + 2 * U.card ≤ 2 * (S (l-2)).card := by omega
  have le' : (R.card : ℝ) + 2 * U.card ≤ 2 * (S (l-2)).card := by exact_mod_cast le
  linarith

private def window (S : ℤ → Finset X) (l : ℤ) : ℝ :=
  ((S (l-2)).card : ℝ) + (S (l-1)).card + (S l).card + (S (l+1)).card + (S (l+2)).card

omit [MetricSpace X] in
private theorem window_sub (S : ℤ → Finset X) (l : ℤ) :
    window S l - window S (l+1) = ((S (l-2)).card : ℝ) - (S (l+3)).card := by
  unfold window
  rw [show l+1-2 = l-1 by omega, show l+1-1 = l by omega,
    show l+1+1 = l+2 by omega, show l+1+2 = l+3 by omega]
  ring

private theorem window_sum (h : Net P S) (ne : P.Nonempty) (I : Finset ℤ) (m : ℤ)
    (lo : ∀ i ∈ I, m ≤ i) :
    (∑ i ∈ I, (window S i - window S (i+1))) ≤ window S m - 5 := by
  have mono : Antitone (window S) := by
    intro a b le
    unfold window
    have ant {j k : ℤ} (jk : j ≤ k) : ((S k).card : ℝ) ≤ (S j).card := by
      exact_mod_cast card_le_card (h.nested jk)
    exact add_le_add (add_le_add (add_le_add (add_le_add (ant (by omega)) (ant (by omega)))
      (ant le)) (ant (by omega))) (ant (by omega))
  induction I using Finset.induction_on_min generalizing m with
  | empty =>
    have lb (l : ℤ) : (1:ℝ) ≤ (S l).card := by
      exact_mod_cast card_pos.mpr (h.nonempty ne l)
    rw [sum_empty]
    unfold window
    linarith [lb (m-2), lb (m-1), lb m, lb (m+1), lb (m+2)]
  | insert l I small ih =>
    rw [sum_insert (fun e => (small l e).false)]
    have a := ih (l+1) (fun i hi => by have := small i hi; omega)
    have b := mono (lo l (mem_insert_self _ _))
    linarith

theorem Net.sum_paired_le (h : Net P S) (ne : P.Nonempty) (I : Finset ℤ) :
    (∑ l ∈ I, ((paired S l).card : ℝ)) ≤ 10 * ((P.card : ℝ) - 1) := by
  let m := (insert 0 I).min' (insert_nonempty _ _)
  have lo (i) (hi : i ∈ I) : m ≤ i := min'_le _ _ (mem_insert_of_mem hi)
  have ub (l) : ((S l).card : ℝ) ≤ P.card := by exact_mod_cast card_le_card (h.sub l)
  refine (sum_le_sum fun l _ => h.paired_le l).trans ?_
  simp_rw [← window_sub, ← mul_sum]
  have a := window_sum h ne I m lo
  have b : window S m ≤ 5 * P.card := by
    unfold window
    linarith [ub (m-2), ub (m-1), ub m, ub (m+1), ub (m+2)]
  linarith

end
end Max.Hypotheses.PolyMax.Packing
