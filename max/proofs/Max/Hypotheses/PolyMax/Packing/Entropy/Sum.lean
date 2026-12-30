import Max.Hypotheses.PolyMax.Packing.Entropy.Local
import Max.Hypotheses.PolyMax.Packing.Net.Basic

/-! # Finite telescoping of local count ratios

For each site sum over the occupied scales only. Each scale occurs
at most B times at that site, and the logarithm of its ball count
increases from zero to at most the logarithm of the site count.
-/

namespace Max.Hypotheses.PolyMax.Packing.Entropy

open Finset

set_option autoImplicit false
noncomputable section

private theorem single (I : Finset ℤ) (f : ℤ → ℝ) (mono : Monotone f)
    (nn : ∀ k, 0 ≤ f k) (m : ℤ) (le : ∀ i ∈ I, i ≤ m) :
    ∑ i ∈ I, (f i - f (i-1)) ≤ f m := by
  induction I using Finset.induction_on_max generalizing m with
  | empty => simpa using nn m
  | insert a I lt ih =>
    rw [sum_insert (fun h => (lt a h).false)]
    have step := ih (a-1) (fun i hi => by have := lt i hi; omega)
    exact le_trans (by linarith only [step] : _ ≤ f a) (mono (le a (mem_insert_self _ _)))

private theorem telescope (I : Finset ℤ) (f : ℤ → ℝ) (mono : Monotone f)
    {L : ℝ} (nn : ∀ k, 0 ≤ f k) (bound : ∀ k, f k ≤ L) (J : ℕ) :
    ∑ i ∈ I, (f i - f (i-J)) ≤ J * L := by
  induction J with
  | zero => simp
  | succ J ih =>
    obtain ⟨m, le⟩ := I.finite_toSet.bddAbove
    have step := single I (fun i => f (i-J)) (fun _ _ h => mono (by omega))
      (fun _ => nn _) m (fun i hi => le hi)
    refine le_trans ?_ (le_trans (add_le_add ih (step.trans (bound _))) ?_)
    · rw [← sum_add_distrib]
      refine sum_le_sum fun i _ => le_of_eq ?_
      rw [show i - ↑(J+1) = i - ↑J - 1 by omega]
      rw [show i - 1 - (J:ℤ) = i - (J:ℤ) - 1 by omega, sub_add_sub_cancel]
    rw [Nat.cast_succ, add_mul, one_mul]

variable {X : Type*} [MetricSpace X] {P : Finset X} {H h B : ℝ} {J : ℕ}

private theorem per_site (I : Finset ℤ) {u : X} (hu : u ∈ P)
    (hh : 0 < h) (le : h ≤ H) (gap : 8*H ≤ h * 2^J) :
    ∑ k ∈ I, (Real.log (count P u (4 * (H * scale k))) -
      Real.log (count P u (h * scale k / 2))) ≤ J * Real.log P.card := by
  let f (k : ℤ) := Real.log (count P u (4 * (H * scale k)))
  have hp := hh.trans_le le
  have pos (k : ℤ) : 0 < (count P u (4 * (H * scale k)):ℝ) :=
    count_pos hu (by have := scale_pos k; positivity)
  have mono : Monotone f := by
    intro i j hij
    refine Real.log_le_log (pos _) (Nat.cast_le.mpr (count_mono _ _ ?_))
    gcongr
    exact scale_mono.monotone hij
  have bound (k) : f k ≤ Real.log P.card :=
    Real.log_le_log (pos k) (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
  refine le_trans ?_ (telescope I f mono (fun _ => Real.log_natCast_nonneg _) bound J)
  refine sum_le_sum fun k _ => sub_le_sub (le_refl _)
    (Real.log_le_log (pos _) (Nat.cast_le.mpr (count_mono _ _ ?_)))
  have e : scale k = 2^J * scale (k-J) := by
    rw [← zpow_natCast, scale, scale, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    simp
  rw [e]
  linarith only [mul_le_mul_of_nonneg_right gap (scale_pos (k-J)).le]

/-- The marks within distance 2Hs of a site, restricted to scale s = 2^k. -/
def marks (A : Finset (ℤ × X)) (H : ℝ) (u : X) (k : ℤ) : Finset (ℤ × X) :=
  (A.filter fun a => dist a.2 u < 2 * (H * scale a.1)).filter fun a => a.1 = k

/-- Entropy bound in any metric space, given a per-scale overlap bound B.
No restriction on the number or span of occupied scales is needed. -/
theorem total (P : Finset X) (A : Finset (ℤ × X))
    (hh : 0 < h) (le : h ≤ H) (gap : 8*H ≤ h * 2^J) (hb : 0 ≤ B)
    (overlap : ∀ u ∈ P, ∀ k, ((marks A H u k).card : ℝ) ≤ B) :
    ∑ a ∈ A, (retained (region P a.2 (H * scale a.1)) (h * scale a.1) : ℝ) ≤
      3 * B * J * P.card * Real.log P.card := by
  let δ (u : X) (k : ℤ) :=
    Real.log (count P u (4 * (H * scale k))) - Real.log (count P u (h * scale k / 2))
  have nn (u) (hu : u ∈ P) (k) : 0 ≤ δ u k := by
    have s := scale_pos k
    refine sub_nonneg.mpr (Real.log_le_log (count_pos hu (by positivity))
      (Nat.cast_le.mpr (count_mono P u ?_)))
    nlinarith
  have column (u) (hu : u ∈ P) :
      ∑ a ∈ A with dist a.2 u < 2 * (H * scale a.1), δ u a.1 ≤
        B * (J * Real.log P.card) := by
    let W := A.filter fun a => dist a.2 u < 2 * (H * scale a.1)
    let I := W.image Prod.fst
    rw [← sum_fiberwise_of_maps_to (g := Prod.fst) (t := I)
      (fun _ ha => mem_image_of_mem _ ha)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (per_site I hu hh le gap) hb)
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    change (∑ a ∈ marks A H u k, δ u a.1) ≤ B * δ u k
    calc
      _ = ∑ _a ∈ marks A H u k, δ u k :=
        sum_congr rfl fun _ ha => congrArg (δ u) (mem_filter.mp ha).2
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (overlap u hu k) (nn u hu k)
  calc
    _ ≤ ∑ a ∈ A, 3 * ∑ u ∈ region P a.2 (2 * (H * scale a.1)), δ u a.1 :=
      sum_le_sum fun a _ => local_count P a.2 (mul_pos hh (scale_pos _))
        (mul_le_mul_of_nonneg_right le (scale_pos _).le)
    _ = 3 * ∑ u ∈ P, ∑ a ∈ A with dist a.2 u < 2 * (H * scale a.1), δ u a.1 := by
      simp only [region, sum_filter, ← mul_sum]
      rw [sum_comm]
    _ ≤ 3 * ∑ _u ∈ P, B * (J * Real.log P.card) :=
      mul_le_mul_of_nonneg_left (sum_le_sum column) (by norm_num)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ac_rfl

end
end Max.Hypotheses.PolyMax.Packing.Entropy
