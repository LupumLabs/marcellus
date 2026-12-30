import Max.Hypotheses.PolyMax.Parabola.Sign
import Max.Hypotheses.PolyMax.Projective.Level.Position

/-! # All equilibria off the plane on one arm of the parabola

Take n+1 nonzero charges at strictly increasing parameters on the parabola with
exactly three sign changes and at least one pair of consecutive charges of the
same sign. By `Level.energy_above`, when the sum of all parameters is at least
the sum of the upper parameters of these pairs, the potential has the sign
opposite to the first charge at every equilibrium off the plane. This is
`potential_above`. By `Level.energy_below`, when the sum is at most the sum of
the lower parameters, the potential has the sign of the first charge. This is
`potential_below`.

Let ε times the charge be positive at every such pair. In the first case with
ε times the first charge positive, `above_bound` counts all equilibria off the
plane: at most 2 (1 + (n+1) n^2). In the second case with ε times the first
charge negative, `below_bound` gives the same count. Both follow from
`Level.above_bound` and `Level.below_bound` at top coefficient zero. No
nondegeneracy is assumed.

The first case holds when no parameter is negative, the second when none is
positive. `right_pattern` and `left_pattern` are the two counts for five or
more charges on one closed arm of the parabola, all of one sign except the
outermost one and one more that is neither next to it nor the innermost.

Nothing here counts the equilibria off the plane with ε times the potential
positive when the sum of all parameters lies strictly between the two sums.
-/

namespace Max.Hypotheses.PolyMax.Parabola

open Electrostatics Polynomial Set
open scoped Classical

set_option autoImplicit false
noncomputable section

open Challenge Projective Projective.Moments

variable {n : ℕ} {t c : Fin (n+1) → ℝ} {ε : ℝ} {x : Space}

/-- For nonzero charges at strictly increasing parameters with exactly three sign changes and at
least one like pair, let the sum of all parameters be at least the sum of the upper
parameters of the like pairs. Then at every equilibrium off the plane the potential has
the sign opposite to the first charge. -/
theorem potential_above (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (three : Level.changes c = 3)
    (some : (Level.like c).Nonempty) (far : ∑ k ∈ Level.like c, t k.succ ≤ ∑ j, t j)
    (h : x ∈ outside t c) : potential c (site ∘ t) x * c 0 < 0 := by
  have far' : ∑ k ∈ Level.like c, t k.succ ≤ (quartic x).coeff (2*1+1) + ∑ j, t j := by
    rw [show (quartic x).coeff (2*1+1) = 0 from cubic_zero x,zero_add]
    exact far
  rw [← energy_quartic]
  exact Level.energy_above ht nz three (quartic_mem_level h).1 some far'

/-- For nonzero charges at strictly increasing parameters with exactly three sign changes and at
least one like pair, let the sum of all parameters be at most the sum of the lower
parameters of the like pairs. Then at every equilibrium off the plane the potential has
the sign of the first charge. -/
theorem potential_below (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (three : Level.changes c = 3)
    (some : (Level.like c).Nonempty) (far : ∑ j, t j ≤ ∑ k ∈ Level.like c, t k.castSucc)
    (h : x ∈ outside t c) : 0 < potential c (site ∘ t) x * c 0 := by
  have far' : (quartic x).coeff (2*1+1) + ∑ j, t j ≤ ∑ k ∈ Level.like c, t k.castSucc := by
    rw [show (quartic x).coeff (2*1+1) = 0 from cubic_zero x,zero_add]
    exact far
  rw [← energy_quartic]
  exact Level.energy_below ht nz three (quartic_mem_level h).1 some far'

private theorem all_bound (bound : {Q ∈ Phase.rows t c (3/2) (1+1) (2*1+1) |
    Q.coeff (2*1+1) = 0}.encard ≤ ((1 + (n+1)*n^(1+1) : ℕ) : ℕ∞)) :
    (outside t c).encard ≤ 2 * ((1 + (n+1)*n^2 : ℕ) : ℕ∞) := by
  have sub : outside t c ⊆ {x ∈ outside t c | quartic x ∈
      {Q ∈ Phase.rows t c (3/2) (1+1) (2*1+1) | Q.coeff (2*1+1) = 0}} :=
    fun x h => ⟨h,(quartic_mem_level h).1,cubic_zero x⟩
  exact (Set.encard_le_encard sub).trans ((count t c _).le.trans (mul_le_mul_right
    ((Set.encard_le_encard Set.inter_subset_right).trans bound) _))

/-- All equilibria off the plane, first case. Take n+1 nonzero charges at strictly increasing
parameters with exactly three sign changes. Let ε times the charge be positive at every
like pair, with at least one like pair, and at the first charge. Let the sum of all
parameters be at least the sum of the upper parameters of the like pairs. Then the
equilibria off the plane number at most 2 (1 + (n+1) n^2). -/
theorem above_bound (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (three : Level.changes c = 3)
    (sign : ∀ k ∈ Level.like c, 0 < ε * c k.castSucc) (some : (Level.like c).Nonempty)
    (first : 0 < ε * c 0) (far : ∑ k ∈ Level.like c, t k.succ ≤ ∑ j, t j) :
    (outside t c).encard ≤ 2 * ((1 + (n+1)*n^2 : ℕ) : ℕ∞) :=
  all_bound (Level.above_bound ht nz three (by norm_num) sign some first
    (by rw [zero_add]; exact far))

/-- All equilibria off the plane, second case. Take n+1 nonzero charges at strictly increasing
parameters with exactly three sign changes. Let ε times the charge be positive at every
like pair, with at least one like pair, and negative at the first charge. Let the sum of
all parameters be at most the sum of the lower parameters of the like pairs. Then the
equilibria off the plane number at most 2 (1 + (n+1) n^2). -/
theorem below_bound (ht : StrictMono t) (nz : ∀ j, c j ≠ 0) (three : Level.changes c = 3)
    (sign : ∀ k ∈ Level.like c, 0 < ε * c k.castSucc) (some : (Level.like c).Nonempty)
    (first : ε * c 0 < 0) (far : ∑ j, t j ≤ ∑ k ∈ Level.like c, t k.castSucc) :
    (outside t c).encard ≤ 2 * ((1 + (n+1)*n^2 : ℕ) : ℕ∞) :=
  all_bound (Level.below_bound ht nz three (by norm_num) sign some first
    (by rw [zero_add]; exact far))

private theorem right_far (ht : StrictMono t) (arm : 0 ≤ t 0) (s : Finset (Fin n)) :
    ∑ k ∈ s, t k.succ ≤ ∑ j, t j := by
  have nonneg (k : Fin n) : 0 ≤ t k.succ := arm.trans (ht.monotone (Fin.zero_le _))
  rw [Fin.sum_univ_succ]
  linarith [Finset.sum_le_univ_sum_of_nonneg (s := s) nonneg]

private theorem left_far (ht : StrictMono t) (arm : t (Fin.last n) ≤ 0) (s : Finset (Fin n)) :
    ∑ j, t j ≤ ∑ k ∈ s, t k.castSucc := by
  have nonneg (k : Fin n) : 0 ≤ -t k.castSucc :=
    neg_nonneg.mpr ((ht.monotone (Fin.le_last _)).trans arm)
  have le := Finset.sum_le_univ_sum_of_nonneg (s := s) nonneg
  rw [Finset.sum_neg_distrib,Finset.sum_neg_distrib] at le
  rw [Fin.sum_univ_castSucc]
  linarith

/-- The right arm. Let n ≥ 4 and take n+1 charges at strictly increasing parameters, none
negative. Let ε times the charge be negative at two indices p and q with p + 1 < q, and
positive at all others. Let p not be the first index and q be the last. Then the
equilibria off the plane number at most 2 (1 + (n+1) n^2). -/
theorem right_pattern (ht : StrictMono t) (four : 4 ≤ n) {p q : Fin (n+1)}
    (gap : (p : ℕ) + 1 < q) (inner : p ≠ 0) (last : q = Fin.last n)
    (most : ∀ j, j ≠ p → j ≠ q → 0 < ε * c j) (hp : ε * c p < 0) (hq : ε * c q < 0)
    (arm : 0 ≤ t 0) : (outside t c).encard ≤ 2 * ((1 + (n+1)*n^2 : ℕ) : ℕ∞) := by
  obtain ⟨three,sign⟩ := sign_pattern gap
    ⟨fun zero => absurd zero inner,fun ne => absurd last ne⟩ most hp hq
  have nz (j : Fin (n+1)) : c j ≠ 0 := by
    by_cases jp : j = p
    · exact jp ▸ right_ne_zero_of_mul hp.ne
    by_cases jq : j = q
    · exact jq ▸ right_ne_zero_of_mul hq.ne
    · exact right_ne_zero_of_mul (most j jp jq).ne'
  have card := Level.like_card (c := c) nz
  have first : 0 < ε * c 0 := most 0 (Ne.symm inner) fun eq => by
    have val := congrArg Fin.val (eq.trans last)
    rw [Fin.val_zero,Fin.val_last] at val
    omega
  exact above_bound ht nz three sign (Finset.card_pos.mp (by omega)) first
    (right_far ht arm _)

/-- The left arm. Let n ≥ 4 and take n+1 charges at strictly increasing parameters, none
positive. Let ε times the charge be negative at the first index and at an index q that is
neither the second nor the last, and positive at all others. Then the equilibria off the
plane number at most 2 (1 + (n+1) n^2). -/
theorem left_pattern (ht : StrictMono t) (four : 4 ≤ n) {q : Fin (n+1)}
    (gap : 1 < (q : ℕ)) (inner : q ≠ Fin.last n)
    (most : ∀ j, j ≠ 0 → j ≠ q → 0 < ε * c j) (hp : ε * c 0 < 0) (hq : ε * c q < 0)
    (arm : t (Fin.last n) ≤ 0) : (outside t c).encard ≤ 2 * ((1 + (n+1)*n^2 : ℕ) : ℕ∞) := by
  obtain ⟨three,sign⟩ := sign_pattern (p := 0) (q := q) (by rw [Fin.val_zero]; omega)
    ⟨fun _ => inner,fun _ => rfl⟩ most hp hq
  have nz (j : Fin (n+1)) : c j ≠ 0 := by
    by_cases jp : j = 0
    · exact jp ▸ right_ne_zero_of_mul hp.ne
    by_cases jq : j = q
    · exact jq ▸ right_ne_zero_of_mul hq.ne
    · exact right_ne_zero_of_mul (most j jp jq).ne'
  have card := Level.like_card (c := c) nz
  exact below_bound ht nz three sign (Finset.card_pos.mp (by omega)) hp (left_far ht arm _)

end
end Max.Hypotheses.PolyMax.Parabola
