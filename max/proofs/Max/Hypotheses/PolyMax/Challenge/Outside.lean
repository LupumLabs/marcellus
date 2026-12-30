import Max.Hypotheses.PolyMax.Balance
import Max.Hypotheses.PolyMax.Challenge.Differential

/-! # The balanced off-span branch of Polynomial Maxwell

Both balance equations in R1.H2 are automatic. Once two points are
allowed in the bound, it suffices to consider arrays with at least
two charges of each sign.
-/

namespace Max.Hypotheses.PolyMax.Challenge

open Electrostatics Set
open scoped Gradient

set_option autoImplicit false
noncomputable section

variable {n : ℕ} {p : Fin n → Space} {q : Fin n → ℝ}

def outside (q : Fin n → ℝ) (p : Fin n → Space) : Set Space :=
  {x ∈ equilibria q p | x ∉ affineSpan ℝ (range p) ∧
    (∑ i, q i / ‖x - p i‖^3) = 0 ∧ (∑ i, (q i / ‖x - p i‖^3) • p i) = 0}

theorem outside_eq (q : Fin n → ℝ) (p : Fin n → Space) :
    outside q p = {x | Equilibrium p q x ∧ x ∉ affineSpan ℝ (range p)} := by
  ext x
  refine ⟨fun h => ⟨mem_iff.mp h.1,h.2.1⟩,?_⟩
  rintro ⟨hx,off⟩
  have rel := ((exceptional_iff p q x).mp (Balance.exceptional_of_off_span hx off)).2
  exact ⟨mem_iff.mpr hx,off,by simpa only [Relation,weight,dist_eq_norm] using rel⟩

theorem outside_one_opposite (hp : Function.Injective p) {j : Fin n}
    (opp : ∀ i, i ≠ j → q i * q j < 0) (nc : ¬ Collinear ℝ (range p)) :
    (outside q p).encard ≤ 2 := by
  rw [outside_eq]
  exact Balance.off_span_le_two hp opp nc

private theorem signs (hn : 0 < n) (nz : ∀ i, q i ≠ 0) (ne : (outside q p).Nonempty) :
    (∃ i, 0 < q i) ∧ ∃ i, q i < 0 := by
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨x,hx⟩ := ne
  have off := (mem_iff.mp hx.1).1
  have pos (i) := pow_pos (norm_sub_pos_iff.mpr (off i)) 3
  constructor
  · by_contra! neg
    exact (Finset.sum_neg (fun i _ => div_neg_of_neg_of_pos
      (lt_of_le_of_ne (neg i) (nz i)) (pos i)) Finset.univ_nonempty).ne hx.2.2.1
  · by_contra! nonneg
    exact (Finset.sum_pos (fun i _ => div_pos
      (lt_of_le_of_ne' (nonneg i) (nz i)) (pos i)) Finset.univ_nonempty).ne' hx.2.2.1

def BothPairs (q : Fin n → ℝ) : Prop :=
  (∃ i j, i ≠ j ∧ 0 < q i ∧ 0 < q j) ∧ (∃ i j, i ≠ j ∧ q i < 0 ∧ q j < 0)

/-- A third point requires a pair of each sign, even with degenerate roots. -/
theorem both_pairs_of_three (hn : 0 < n) (hp : Function.Injective p) (nz : ∀ i, q i ≠ 0)
    (nc : ¬ Collinear ℝ (range p)) (many : 2 < (outside q p).encard) : BothPairs q := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := signs hn nz (encard_pos.mp (by exact lt_trans (by decide) many))
  constructor
  · by_contra! no
    apply many.not_ge (outside_one_opposite hp (j := i) _ nc)
    exact fun k ne => mul_neg_of_neg_of_pos
      (lt_of_le_of_ne (no i k ne.symm hi) (nz k)) hi
  · by_contra! no
    apply many.not_ge (outside_one_opposite hp (j := j) _ nc)
    exact fun k ne => mul_neg_of_pos_of_neg
      (lt_of_le_of_ne' (no j k ne.symm hj) (nz k)) hj

/-- The power is preserved when R1.H2 is restricted to both sign pairs. -/
theorem outside_power_iff (d : ℕ) :
    (∃ C : ℕ, ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (p : Fin n → Space),
      Function.Injective p → (∀ i, q i ≠ 0) →
      (∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x) →
      ¬ Collinear ℝ (range p) → affineSpan ℝ (range p) ≠ ⊤ →
      (outside q p).encard ≤ (C*n^d : ℕ)) ↔
    (∃ C : ℕ, ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (p : Fin n → Space),
      Function.Injective p → (∀ i, q i ≠ 0) →
      (∀ x ∈ equilibria q p, HasNondegenerateHessianAt (potential q p) x) →
      ¬ Collinear ℝ (range p) → affineSpan ℝ (range p) ≠ ⊤ → BothPairs q →
      (outside q p).encard ≤ (C*n^d : ℕ)) := by
  constructor
  · rintro ⟨C,h⟩
    exact ⟨C,fun n hn q p hp nz reg nc low _ => h n hn q p hp nz reg nc low⟩
  · rintro ⟨C,h⟩
    refine ⟨C+2,fun n hn q p hp nz reg nc low => ?_⟩
    rcases le_or_gt (outside q p).encard 2 with small|large
    · exact small.trans (by exact_mod_cast (show 2 ≤ (C+2)*n^d from
        (Nat.le_add_left _ C).trans (Nat.le_mul_of_pos_right _ (pow_pos hn d))))
    exact (h n hn q p hp nz reg nc low (both_pairs_of_three hn hp nz nc large)).trans
      (by exact_mod_cast Nat.mul_le_mul_right (n^d) (Nat.le_add_right C 2))

end
end Max.Hypotheses.PolyMax.Challenge
