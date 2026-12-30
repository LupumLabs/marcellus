import Max.Hypotheses.PolyMax.Index.Signed

/-! # The smaller class of determinant signs

At a regular finite zero set the total count is twice the smaller class
plus the absolute imbalance. The signed index gives the imbalance from
the charges alone, and its sharp universal bound is the site count minus one.
-/

namespace Max.Hypotheses.PolyMax.Index

open Electrostatics Finset

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

private theorem orientation_neg (t : ℝ) : orientation (-t) = -orientation t := by
  simp [orientation]

private theorem sign_sum_le (hn : 0 < n) (hq : ∀ i, q i ≠ 0) :
    (∑ i, orientation (q i)) - orientation (∑ i, q i) ≤ ((n - 1 : ℕ) : ℝ) := by
  by_cases pos : ∀ i, 0 < q i
  · letI : NeZero n := ⟨hn.ne'⟩
    have h := sum_pos (fun i _ => pos i) univ_nonempty
    have eq (i) : orientation (q i) = 1 := by simp [orientation, pos i, (pos i).not_gt]
    have mass : orientation (∑ i, q i) = 1 := by simp [orientation, h, h.not_gt]
    simp [eq, mass, Nat.cast_sub hn]
  push Not at pos
  obtain ⟨i, hi⟩ := pos
  have neg := lt_of_le_of_ne hi (hq i)
  have eq : orientation (q i) = -1 := by simp [orientation, neg, neg.not_gt]
  have lo : -1 ≤ orientation (∑ i, q i) := by
    unfold orientation
    split_ifs <;> norm_num
  have le : (∑ j ∈ univ.erase i, orientation (q j)) ≤ ((n - 1 : ℕ) : ℝ) := by
    have h := (univ.erase i).sum_le_card_nsmul (fun j => orientation (q j)) 1
      (by intro j _; unfold orientation; split_ifs <;> norm_num)
    simpa [card_erase_of_mem (mem_univ i)] using h
  rw [← univ.add_sum_erase (fun j => orientation (q j)) (mem_univ i), eq]
  linarith

/-- For a mixed sign pattern one term can be removed before applying
the triangle bound. In the one-sign case equality holds. -/
theorem charge_imbalance (hn : 0 < n) (hq : ∀ i, q i ≠ 0) :
    |orientation (∑ i, q i) - ∑ i, orientation (q i)| ≤ ((n - 1 : ℕ) : ℝ) := by
  refine abs_sub_le_iff.mpr ⟨?_, sign_sum_le hn hq⟩
  have le := sign_sum_le (q := fun i => -q i) hn fun i => neg_ne_zero.mpr (hq i)
  simp only [orientation_neg, sum_neg_distrib] at le
  linarith

/-- An exact count on a finite set of regular equilibria. The set may
be a proper subset of the zero locus. -/
theorem card_eq_minority_add_imbalance (s : Finset Space) (reg : ∀ x ∈ s, Nondegenerate p q x) :
    (s.card : ℝ) = 2 * (minorityCount p q s : ℝ) +
      |∑ x ∈ s, orientation (fderiv ℝ (field p q) x).det| := by
  let d (x : Space) := (fderiv ℝ (field p q) x).det
  let a := s.filter fun x => 0 < d x
  let b := s.filter fun x => d x < 0
  have total : a.card + b.card = s.card := card_partition s reg
  have delta : (∑ x ∈ s, orientation (d x)) = (a.card : ℝ) - (b.card : ℝ) := by
    simp only [orientation, sum_sub_distrib, sum_boole, a, b]
  change (s.card : ℝ) = 2 * (min a.card b.card : ℕ) + |∑ x ∈ s, orientation (d x)|
  rw [delta, ← total, Nat.cast_add, Nat.cast_min]
  rcases le_total (a.card : ℝ) b.card with le | le
  · rw [min_eq_left le, abs_of_nonpos (sub_nonpos.mpr le)]
    ring
  · rw [min_eq_right le, abs_of_nonneg (sub_nonneg.mpr le)]
    ring

/-- On a full regular enumeration the charge-sign correction is exact
whenever the total charge or dipole is nonzero. -/
theorem signed_card (hp : Function.Injective p) (hq : ∀ i, q i ≠ 0)
    (far : (∑ i, q i) ≠ 0 ∨ (∑ i, q i • p i) ≠ 0)
    (s : Finset Space) (zeros : ∀ x, x ∈ s ↔ Equilibrium p q x)
    (reg : ∀ x ∈ s, Nondegenerate p q x) :
    (s.card : ℝ) = 2 * (minorityCount p q s : ℝ) +
      |orientation (∑ i, q i) - ∑ i, orientation (q i)| := by
  rw [card_eq_minority_add_imbalance s reg,
    eq_sub_of_add_eq (signed_balance_on hp hq far s zeros reg)]

theorem card_le_two_mul_minority (hn : 0 < n) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (far : (∑ i, q i) ≠ 0 ∨ (∑ i, q i • p i) ≠ 0)
    (s : Finset Space) (zeros : ∀ x, x ∈ s ↔ Equilibrium p q x)
    (reg : ∀ x ∈ s, Nondegenerate p q x) :
    s.card ≤ 2 * minorityCount p q s + (n - 1) := by
  have le := (signed_card hp hq far s zeros reg).trans_le
    (add_le_add_right (charge_imbalance hn hq) _)
  exact_mod_cast le

end
end Max.Hypotheses.PolyMax.Index
