import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Support cost of a vanishing second moment -/

namespace Max.Hypotheses.Electrostatics.AffineLayer

set_option autoImplicit false

variable {ι V : Type*} [NormedAddCommGroup V] {p : ι → V} {q : ι → ℝ} {s : Finset ι}

/-- With just one positive charge, the second moment about it is strictly negative. -/
theorem two_positive (ne : s.Nonempty) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (mass : ∑ i ∈ s, q i = 0)
    (moment : ∀ x, ∑ i ∈ s, q i * dist (p i) x ^ 2 = 0) :
    1 < (s.filter fun i => 0 < q i).card := by
  classical
  have pos : ∃ i ∈ s, 0 < q i := by
    by_contra! all
    exact (Finset.sum_neg (fun i hi => (all i hi).lt_of_ne (hq i)) ne).ne mass
  obtain ⟨i, hi, qi⟩ := pos
  have neg : ∃ j ∈ s, q j < 0 := by
    by_contra! all
    exact (Finset.sum_pos' all ⟨i, hi, qi⟩).ne' mass
  obtain ⟨j, hj, qj⟩ := neg
  have dj := dist_pos.mpr (hp.ne (ne_of_apply_ne q (qj.trans qi).ne))
  apply Finset.one_lt_card.mpr
  refine ⟨i, Finset.mem_filter.mpr ⟨hi, qi⟩, ?_⟩
  by_contra! alone
  have nonpos (k) (hk : k ∈ s) : q k * dist (p k) (p i) ^ 2 ≤ 0 := by
    by_cases qk : 0 < q k
    · rw [alone k (Finset.mem_filter.mpr ⟨hk, qk⟩), dist_self]
      simp
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt qk) (sq_nonneg _)
  exact (Finset.sum_neg' nonpos ⟨j, hj, mul_neg_of_neg_of_pos qj (pow_pos dj 2)⟩).ne
    (moment (p i))

theorem four_le (ne : s.Nonempty) (hp : Function.Injective p)
    (hq : ∀ i, q i ≠ 0) (mass : ∑ i ∈ s, q i = 0)
    (moment : ∀ x, ∑ i ∈ s, q i * dist (p i) x ^ 2 = 0) :
    4 ≤ s.card := by
  have neg := two_positive ne hp (q := -q) (fun i => neg_ne_zero.mpr (hq i))
    (by simp [mass]) (by intro x; simp [neg_mul, moment])
  have pos := two_positive ne hp hq mass moment
  have hn (i) : 0 < (-q) i ↔ ¬0 < q i := by
    rw [Pi.neg_apply, neg_pos, not_lt]
    exact ⟨le_of_lt, fun h => h.lt_of_ne (hq i)⟩
  simp only [hn] at neg
  have count := Finset.card_filter_add_card_filter_not (s := s) (fun i => 0 < q i)
  omega

end Max.Hypotheses.Electrostatics.AffineLayer
